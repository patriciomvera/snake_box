import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32198 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 8707773031077955321912) (lf 90117)) (node (lf 3825541157) (lf 981870487116922908) (lf 3825541157) (lf 3825541157)) (node (lf 120410953375891) (lf 107758515421196) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798484) (lf 81370034634764) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 11544060000) (lf 972891882277961802) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 105564659515438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 107764957872164) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727731888189) (lf 891794094777729044) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 117108525670547) (lf 79171280027664) (lf 117108525670547) (lf 117108525670547)) (node (lf 139100905906333) (lf 113256140750894) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 118760075051058) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1098959680724238356) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 16912449560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 927843784262795322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057823917) (lf 1099000917913403462) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375425) (lf 972891879862042662) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7674728343549600366652) (lf 1335431)) (node (lf 130304812884139) (lf 94569275064360) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327672045589) (lf 6376095756) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 882798990016725004) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 12885450816) (lf 1098997070428012626) (lf 5301723143)) (node (lf 11511308769138242404392) (lf 16644407416) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725987057693) (lf 14496292900) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 7453250299084138692628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642899) (lf 9298086833846011674640) (lf 14429642899) (lf 14429642899)) (node (lf 4362575929) (lf 138550679928886) (lf 4362575929) (lf 4362575929)) (node (lf 6912794663) (lf 1099000916973879352) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 909828284765110308) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 131948912312344) (lf 1318945) (lf 1318945)) (node (lf 15839396036) (lf 963883576398102606) (lf 15839396036) (lf 15839396036)) (node (lf 16175194343) (lf 1099000918181838922) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 882798991627550762) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1613957) (lf 9664225296) (lf 8707809062073997606972) (lf 1613957)) (node (lf 4362412049) (lf 11275075624) (lf 4362412049) (lf 4362412049)) (node (lf 9002984002601856041108) (lf 882810540257738772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8658034745) (lf 882808885621522444) (lf 8658034745) (lf 8658034745))) (node (node (lf 14026940559) (lf 1080971125167358006) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665754) (lf 954876382243618894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 7305757411287486660628) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 92362064068632) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1004413780731969604) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 1062957271447273508) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 927836091707932700) (lf 319523) (lf 319523)) (node (lf 8781650092566125265038) (lf 9298276022413756923988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 122610043732050) (lf 141303419347153) (lf 141303419347153)) (node (lf 3277139) (lf 9002839868166017318962) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11342585991) (lf 954870333855924252) (lf 972892981386952772) (lf 11342585991)) (node (lf 1089973376620322978) (lf 9150449844055423057960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 122605479362580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 1098989367538040844) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 9663873040) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1117024660526923888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 860288695306485802) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 972886381095862292) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 376856) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173319) (lf 136354072559706) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 909835989198389318) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 118761349333028) (lf 3162419) (lf 3162419))) (node (node (lf 88859811120682653817520134) (lf 136349911810076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132505178595473) (lf 14966030399) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662547) (lf 129749620613212) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 7231970454783723536440) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 90119) (lf 3244397) (lf 936849883737489464) (lf 90119)) (node (lf 1400875) (lf 1080949679992864796) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 122608834625548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 101158828146700) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15944059559947) (lf 138551552737404) (lf 1098989367538188362) (lf 15944059559947)) (node (lf 9076653868811560468630) (lf 131952938975278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 108858027065380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366109) (lf 118757188206612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747794) (lf 113259361976336) (lf 116558702747794) (lf 116558702747794)) (node (lf 9298023808194401632412) (lf 136347495694382) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 1098976173398417458) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 909818389160312868) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 927847081589604376) (lf 1564833) (lf 1564833)) (node (lf 14698504331) (lf 963875879816708160) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1004418179181199434) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 9002956955159259398182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3391869) (lf 972886383780216892) (lf 1597579)) (node (lf 129754989961386) (lf 11274666024) (lf 129754989961386) (lf 129754989961386)) (node (lf 134704738771155) (lf 129757338238988) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130791) (lf 1098971775351734284) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 13826023502) (lf 13892722831) (lf 13892722831)) (node (lf 136901614297257) (lf 963870387358842934) (lf 136901614297257) (lf 136901614297257)) (node (lf 12839492374438441861148) (lf 14966030372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131196) (lf 9002812830075578630164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 1134986279256850448) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197728417) (lf 119859250413626) (lf 141300197728417) (lf 141300197728417)) (node (lf 16577781927) (lf 909830485197799484) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 101161244229668) (lf 3424537) (lf 3424537))) (node (node (lf 6509830173) (lf 774711505353768988) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929432590) (lf 1117005965339394126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796814) (lf 118761216008272) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3293515) (lf 7674755355251759988778) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764852231) (lf 286744) (lf 1062952873400959036) (lf 4764852231)) (node (lf 1369129474180055056) (lf 7084369471799921393704) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 12618104422856248672278) (lf 1004411578487455764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775325369) (lf 1062952873400696844) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 981901280086278228) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 116559776055380) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 936853736994242598) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 972880883537641492) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 92365419511832) (lf 12550627475) (lf 12550627475)) (node (lf 15369674949) (lf 136353267253326) (lf 15369674949) (lf 15369674949)) (node (lf 8255266891) (lf 945863680263340100) (lf 8255266891) (lf 8255266891)) (node (lf 3260709) (lf 945864778902454308) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 1080958479038808092) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 1080983764853325914) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837136) (lf 1098993765584724050) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3359063) (lf 9002893911361545863218) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11275387012) (lf 11544059950) (lf 1062968272469459012) (lf 11275387012)) (node (lf 1499191) (lf 8043735271623384268840) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 1098959680724262932) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599019) (lf 1062963868517138444) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 774711504548462608) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 12482723886) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 936853737262678058) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 9002920916466635718676) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 131948911902744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035941177349128326) (lf 16912449632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639371844329750628) (lf 1004417079401119814) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424567) (lf 129756868476964) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981128999074) (lf 8855256896282189807644) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 50033618231379) (lf 6375637004) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1099008064269221996) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 7305793459875714990136) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8707809059874974351416) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 9298275991627431346204) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 114355585286156) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 114354578292748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1206973497100812292) (lf 1597486) (lf 118761215197264) (lf 1206973497100812292)) (node (lf 66524816023607) (lf 12483657786) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 122609103093796) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 6789149498030877360148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 9664462864) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 105565330604086) (lf 532543) (lf 532543)) (node (lf 134156258156740) (lf 891817741928415288) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326211) (lf 1098969576328445988) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 1080969471201902616) (lf 1564827) (lf 1564827)) (node (lf 15906513099) (lf 1116998268757999680) (lf 15906513099) (lf 15906513099)) (node (lf 9298240007368016167084) (lf 111063492952138) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260741) (lf 7453313361573549899818) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 3383707) (lf 909830484996472892) (lf 1089541)) (node (lf 3154436111) (lf 92365419561000) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319253) (lf 105013292859412) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 882806686598234124) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 16107044899) (lf 1187857) (lf 1187857)) (node (lf 136351858475176) (lf 927847087897952320) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 134153237332004) (lf 778331) (lf 778331)) (node (lf 1153060609204256956) (lf 7453313349478921994260) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1261038683667218452) (lf 85764994203672) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1153027620231151776) (lf 138550948364346) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843817) (lf 1004418178241675324) (lf 843817) (lf 843817)) (node (lf 3326235) (lf 891816085010481188) (lf 3326235) (lf 3326235))) (node (node (lf 4362346513) (lf 7084306414808068325404) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967751) (lf 963886874932985940) (lf 131405666967751) (lf 131405666967751)) (node (lf 925807) (lf 122609505894480) (lf 925807) (lf 925807)) (node (lf 3457359) (lf 8707773023381373927466) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 107215269134360) (lf 9002902928456405270596) (lf 1237127)) (node (lf 11289668611578869858322) (lf 837761896110571560) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441748119) (lf 936830092729516052) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 118760409694220) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570224147) (lf 1135023667417153620) (lf 5570224147) (lf 5570224147)) (node (lf 138001394393243) (lf 117659287683158) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 118760074952742) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 7453367392674450538516) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 1409048) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 107764958068804) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 945866977925742628) (lf 3211559) (lf 3211559))) (node (node (lf 10773348921001831055364) (lf 102265050841116) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843434513) (lf 9298276025712291807322) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986913395) (lf 14967046236) (lf 7986913395) (lf 7986913395)) (node (lf 3391835) (lf 7748569357542543196210) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 105564660326464) (lf 909835982554611782) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 1080956277062631464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 105014769303588) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1098993765584617484) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496389) (lf 864785696119324688) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115557187741) (lf 14630469678) (lf 106115557187741) (lf 106115557187741)) (node (lf 1597603) (lf 122606955757610) (lf 1597603) (lf 1597603)) (node (lf 17249050873) (lf 8707800032884510294036) (lf 17249050873) (lf 17249050873))) (node (node (lf 87971467575444) (lf 12482723864) (lf 87971467575444) (lf 87971467575444)) (node (lf 663623) (lf 8855301946572114755638) (lf 663623) (lf 663623)) (node (lf 139104396091627) (lf 122610043633734) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277113) (lf 7453250308979743342630) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 8043708243428550230044) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 105014769303564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 801722100888010764) (lf 2007157) (lf 2007157)) (node (lf 3228003) (lf 882806688208945208) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1062950674377703480) (lf 1335429)) (node (lf 1053944578930204834) (lf 864785697729937448) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 46734814781461) (lf 122609640030220) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 129749620129804) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1140973575) (lf 13087719478) (lf 1098992666073071696) (lf 1140973575)) (node (lf 35737953443865) (lf 14362706006) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294557) (lf 115454224359460) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 9002758786880050085908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 864770299735310352) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 119858981978166) (lf 1581247) (lf 1581247)) (node (lf 843847) (lf 936849883938816056) (lf 843847) (lf 843847)) (node (lf 3293453) (lf 936846584397053988) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 1080980466318344216) (lf 1826967) (lf 1826967)) (node (lf 13960298692) (lf 9298276011418640646208) (lf 13960298692) (lf 13960298692)) (node (lf 7449960527) (lf 1062960569982378058) (lf 7449960527) (lf 7449960527)) (node (lf 3293511) (lf 7453331375972059414570) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 107212047581200) (lf 936852082760745020) (lf 2483200005)) (node (lf 7583686697) (lf 102265856147496) (lf 7583686697) (lf 7583686697)) (node (lf 134704470204565) (lf 1004393986301149204) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 118759604289548) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 16643981347) (lf 2214731789) (lf 2214731789)) (node (lf 33539064487979) (lf 105564659777600) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 860288695038050342) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 828743701471100948) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 85768349646872) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 119859653066816) (lf 614467) (lf 614467)) (node (lf 925737) (lf 891820484734795844) (lf 925737) (lf 925737)) (node (lf 3408159) (lf 936856480001851428) (lf 3408159) (lf 3408159))) (node (node (lf 12953329821) (lf 9150341751067296202780) (lf 12953329821) (lf 12953329821)) (node (lf 131405532684431) (lf 1080980466318442580) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194641) (lf 1098992666073096272) (lf 7584194641) (lf 7584194641)) (node (lf 3293521) (lf 8707800044979138199594) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355835527) (lf 136352529055768) (lf 972891881875308612) (lf 13355835527)) (node (lf 133603213631667) (lf 7822284270745919422504) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 118760074805268) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 108857825738764) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10134659219) (lf 1117024659922944112) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 1135026964408533082) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 1062972118746890278) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 882786896999645204) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237069837) (lf 11543511064) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1062957271447494724) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 118761215098916) (lf 3326251) (lf 3326251))) (node (node (lf 30239724216359) (lf 117658213859356) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192721) (lf 122607492390962) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896947) (lf 134154915668084) (lf 7986896947) (lf 7986896947)) (node (lf 3277149) (lf 9002956961756329164850) (lf 3277149) (lf 3277149)))) (node (node (node (lf 5033385995) (lf 116561320181844) (lf 118760544108614) (lf 5033385995)) (node (lf 135802102669491) (lf 9298239969427482083368) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961290) (lf 105015708942372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 765693303332306964) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046451145187346) (lf 1080958478233501712) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 139100906021021) (lf 16912449582) (lf 139100906021021) (lf 139100906021021)) (node (lf 958565) (lf 1004410480989077554) (lf 958565) (lf 958565)) (node (lf 17249018049) (lf 9002956945263654748180) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 14362001432) (lf 270363) (lf 270363)) (node (lf 12175328519692063694914) (lf 9298140897932261146678) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127639725) (lf 1062958376529264710) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506491) (lf 972878685722312742) (lf 3506491) (lf 3506491))) (node (node (lf 335911) (lf 8855392004271011168284) (lf 335911) (lf 335911)) (node (lf 120410953392339) (lf 101161445556236) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 909808493555515404) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3178857) (lf 891813887463702584) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 9002920936257845018680) (lf 155653)) (node (lf 466985) (lf 8855419025868775440412) (lf 466985) (lf 466985)) (node (lf 133605092909203) (lf 122608700391436) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250566740) (lf 1062930883167813644) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 13087637600) (lf 945866978596896842) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 113261241024558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 107758515421220) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 909808493555646484) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 117108525670533) (lf 100065222246416) (lf 117108525670533) (lf 117108525670533)) (node (lf 864795044787617948) (lf 1080977167783411758) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315693605) (lf 118759201955890) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 9003074038853966594068) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 864791188308672536) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 927847082797678656) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 936859785985917002) (lf 16980517101) (lf 16980517101)) (node (lf 3408193) (lf 936839988132839462) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3506553) (lf 972885284268572732) (lf 1597575)) (node (lf 12617883818) (lf 1080958479844114472) (lf 12617883818) (lf 12617883818)) (node (lf 64327135043605) (lf 14966030348) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 909820588183601164) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 13087801408) (lf 1098993765584699474) (lf 5301985295)) (node (lf 11511308769138242289688) (lf 16912842876) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725718556701) (lf 14967046180) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 7674611227969055965204) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159239) (lf 963849491537641488) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 105565599039546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 936849882931986468) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 138546787385368) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 981897974907617358) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 945870283775557712) (lf 16175194319) (lf 16175194319)) (node (lf 3195211) (lf 7453376411968333201450) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 118759873019964) (lf 13221666949)) (node (lf 7583834153) (lf 131952670539816) (lf 7583834153) (lf 7583834153)) (node (lf 1098995421161226388) (lf 882786897200971796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 936852081955274764) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14027071633) (lf 1116999922186387510) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550600218) (lf 113261241172046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 1004411579695415334) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 7453331363877431509012) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 11274616856) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 116562057658446) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 936856480001851455) (lf 8255283307) (lf 8255283307)) (node (lf 3178789) (lf 1098986069003108388) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 954857689472204828) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 981902372954128470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837136) (lf 115455097012306) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3293523) (lf 7674728338052042227762) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11342585989) (lf 107212853477404) (lf 945863680062013508) (lf 11342585989)) (node (lf 1089971177395601554) (lf 9298023796645367906344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 1062954525352886292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 945870276460675084) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 85771570872336) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 1135039059036438640) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 891794096254402580) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 105557411610648) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023044231) (lf 138553095848026) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930667) (lf 909835982755938374) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 115454895603748) (lf 3277107) (lf 3277107))) (node (node (lf 100616656707719) (lf 138548935098396) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948497) (lf 81370235961356) (lf 16174948497) (lf 16174948497)) (node (lf 16443662515) (lf 129757338239068) (lf 16443662515) (lf 16443662515)) (node (lf 3408225) (lf 7305757431078695960632) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3260781) (lf 8707800052675719594040) (lf 155655)) (node (lf 10994520702000933650442) (lf 1116978477548699676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206032956583854226) (lf 111063492804620) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 107756703219724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559941) (lf 376867) (lf 972892982192259152) (lf 15944059559941)) (node (lf 1515577) (lf 136350985551918) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 122608834625572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366077) (lf 81370034765844) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558232961156) (lf 116557896908816) (lf 116558232961156) (lf 116558232961156)) (node (lf 1135011022429847708) (lf 138546787385390) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443613413) (lf 1098976173398679602) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 936839987327189028) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 963875879145439256) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 981890278326222912) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127590573) (lf 118760813355082) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178821) (lf 1098997067475222566) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3416479) (lf 891816086486958140) (lf 1335443)) (node (lf 129754989961386) (lf 819747494782418984) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311307530389) (lf 134153237331980) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 936846584397053964) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 14362894422) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184553) (lf 100067101638710) (lf 136902151184553) (lf 136902151184553)) (node (lf 12839492372788973043740) (lf 129755190755364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606975676) (lf 6936804515414115024916) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31337759301653) (lf 9298275985030361579536) (lf 31337759301653) (lf 31337759301653)) (node (lf 869299194305118368) (lf 12483035194) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 1004413780195098684) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 1062950674377408548) (lf 3473689) (lf 3473689))) (node (node (lf 2214797329) (lf 756690502392545308) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300615) (lf 9150666037728258162766) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 122610043715664) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 7748542331546732412970) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764917767) (lf 548888) (lf 7674737355146901635140) (lf 4764917767)) (node (lf 1369155862459121680) (lf 819747497601056808) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 12618104422856248573974) (lf 909808494965243924) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283609) (lf 891820483057057804) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1812111379) (lf 116554675683363) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393267) (lf 1080980470345105492) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 1004417077253636134) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 846758099980615700) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 1080956277062172696) (lf 14698111123) (lf 14698111123)) (node (lf 14295801989) (lf 138552290541646) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 1004418178778546244) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 118760543928356) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 1135001674567352348) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 1117012562409160794) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 1099000918718709842) (lf 140753663541456) (lf 140753663541456)) (node (lf 3424599) (lf 7674737345251296985138) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11275468934) (lf 13087637550) (lf 1098997069488488516) (lf 11275468934)) (node (lf 31339772796967) (lf 9298113868637915480104) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221012) (lf 1099000914557960212) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599003) (lf 1098992666072973324) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 12885426222) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 118760074985514) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 7748569341049868779540) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386186389) (lf 136347495284760) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575395639430) (lf 136355548954736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868458) (lf 945864786217418822) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506487) (lf 134154915053604) (lf 3506487) (lf 3506487))) (node (node (lf 1035920284480454790) (lf 8043645193033766928412) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 63228026216531) (lf 14965571596) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 1099008059235991647) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 7453367412465659838520) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 118759604584504) (lf 1106053)) (node (lf 129205167038635) (lf 94569274654760) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 122609505796108) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513108) (lf 115454224138252) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1206980094371930122) (lf 12214255651) (lf 1062968273274765392) (lf 1206980094371930122)) (node (lf 31339772715033) (lf 12886310976) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 114362027737124) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 6936723450620822208532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910035) (lf 131951059927056) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 113261912113206) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1004411580903374904) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 909820588183601188) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 1116998268757737496) (lf 1826971) (lf 1826971)) (node (lf 15906463941) (lf 1135012667535917120) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 111057050501194) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 7674674290458467172394) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 8707773033276978577468) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 1116985074618056744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771141) (lf 81370236092436) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 909828284765110284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 16107462768) (lf 1140973581) (lf 1140973581)) (node (lf 1116998273120780456) (lf 954868685662224448) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 134148203995172) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 7674674278363839266836) (lf 1056887) (lf 1056887))) (node (node (lf 1261038684137005078) (lf 10469212184) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1153027620231119008) (lf 113262583201856) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 991333) (lf 118760075132988) (lf 991333) (lf 991333)) (node (lf 3391773) (lf 936852081955274788) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 8043537106642709839900) (lf 6509830161) (lf 6509830161)) (node (lf 114912858267791) (lf 981901273442500692) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194641) (lf 1062963874087403600) (lf 7584194641) (lf 7584194641)) (node (lf 3490127) (lf 9002920928561263624234) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1368199) (lf 131948911812632) (lf 972888583340376132) (lf 1368199)) (node (lf 11289920813158002606098) (lf 8855274917277769089064) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415303) (lf 1004417076045676564) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 107758314094604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3422773267) (lf 119857706958938) (lf 3422773267) (lf 3422773267)) (node (lf 102816351084699) (lf 119858310938714) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 122610043371558) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 7674728321559367811092) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 100067101294616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5839118407) (lf 138552693194836) (lf 5839118407) (lf 5839118407)) (node (lf 15906726091) (lf 107758515617860) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 118760812396580) (lf 3162411) (lf 3162411))) (node (node (lf 10773348921001831055364) (lf 105563585773596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096337) (lf 1117024657037197408) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 129756869156972) (lf 8255348851) (lf 8255348851)) (node (lf 3178845) (lf 936846585202606130) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1812045835) (lf 113261241720910) (lf 972891882009526342) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 1116985074618466344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 122606955348004) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 14496268300) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 954857688666898448) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472891) (lf 786478) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 1098971775352168490) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 9002947938064399990804) (lf 17249050865) (lf 17249050865))) (node (node (lf 103364831715482) (lf 12885426200) (lf 103364831715482) (lf 103364831715482)) (node (lf 663621) (lf 9150449851752004452406) (lf 663621) (lf 663621)) (node (lf 16175177963) (lf 108864469696582) (lf 16175177963) (lf 16175177963)) (node (lf 3309881) (lf 7674647266661679644710) (lf 3309881) (lf 3309881))) (node (node (lf 2751782949) (lf 927827291588378652) (lf 2751782949) (lf 2751782949)) (node (lf 102158438002440724053245970) (lf 93464864047116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 828743699054886924) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260771) (lf 9002893914660080746552) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 1098979471933538360) (lf 1597573)) (node (lf 1053936882281627786) (lf 927836092513239080) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 64327135158293) (lf 14497079308) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 134148203511820) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3154255887) (lf 13087752250) (lf 9003074071839315427408) (lf 3154255887)) (node (lf 66524816023593) (lf 14631141466) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 115455096930340) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 6789167512429386874900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838659603) (lf 927820694518611984) (lf 5838659603) (lf 5838659603)) (node (lf 1564859) (lf 12214599734) (lf 1564859) (lf 1564859)) (node (lf 843815) (lf 1004418177973239864) (lf 843815) (lf 843815)) (node (lf 3326221) (lf 1098976173398310948) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 119853210615832) (lf 1564815) (lf 1564815)) (node (lf 129756332376260) (lf 8043735292514105196622) (lf 129756332376260) (lf 129756332376260)) (node (lf 7449927727) (lf 1062972121162809418) (lf 7449927727) (lf 7449927727)) (node (lf 3424585) (lf 7453367404769078444074) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 94568939913232) (lf 8707800054874742849596) (lf 4630683653)) (node (lf 4362461201) (lf 105564391079976) (lf 4362461201) (lf 4362461201)) (node (lf 1098997070630109380) (lf 1004396185324437524) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440393785) (lf 101161244229644) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44532435656717) (lf 16643981379) (lf 44532435656717) (lf 44532435656717)) (node (lf 32439015923739) (lf 1080969475228827712) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 1004403883113906214) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 8707691946493453205524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 1080949679992307736) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 12885688384) (lf 680003) (lf 680003)) (node (lf 991273) (lf 1004411581708681284) (lf 991273) (lf 991273)) (node (lf 3440927) (lf 945863679390810148) (lf 3440927) (lf 3440927))) (node (node (lf 12953329809) (lf 94568469348380) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297862) (lf 1117009263874277460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1056881) (lf 1099000918584492112) (lf 1056881) (lf 1056881)) (node (lf 3162451) (lf 1098997067743658026) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 107213927710748) (lf 936856480807256132) (lf 11208417415)) (node (lf 133602945163411) (lf 7896071247040891846696) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 118757188689940) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410180837560) (lf 936859778536783884) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10403094675) (lf 1117024662070427760) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 131952938975328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 1098983323579875366) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 9002893894868871446548) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569883) (lf 131952938975256) (lf 51131384569883) (lf 51131384569883)) (node (lf 98531217821735768159698950) (lf 138552827412566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 1062972120760156228) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 114355383959588) (lf 3457327) (lf 3457327))) (node (node (lf 30239724199943) (lf 119857237147676) (lf 30239724199943) (lf 30239724199943)) (node (lf 12396716473473078771728) (lf 107764958093380) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 134154915053663) (lf 7718199347) (lf 7718199347)) (node (lf 3293533) (lf 1098997068280528946) (lf 3293533) (lf 3293533)))) (node (node (node (lf 5033517067) (lf 117659288232022) (lf 1062968272603676742) (lf 5033517067)) (node (lf 135802102669463) (lf 9298275998224501112872) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 122607894986788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 828743699055018004) (lf 2072701) (lf 2072701))) (node (node (lf 10182981044251920580612) (lf 1116987275252531216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115557073053) (lf 102261024309294) (lf 106115557073053) (lf 106115557073053)) (node (lf 827461) (lf 1004413779524010034) (lf 827461) (lf 827461)) (node (lf 17248952513) (lf 118757188665364) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 786456) (lf 270359) (lf 270359)) (node (lf 12175256455500754599946) (lf 1080963973644025910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 1062958370959122502) (lf 15906726061) (lf 15906726061)) (node (lf 3522875) (lf 7674728331454972461094) (lf 3522875) (lf 3522875))) (node (node (lf 3825541159) (lf 9150539909450900865052) (lf 3825541159) (lf 3825541159)) (node (lf 133605092925651) (lf 122607894986764) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 936830091722391564) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211625) (lf 7674755362948341383224) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 7748569360841078079544) (lf 286725)) (node (lf 12416524455) (lf 9150566931048665137180) (lf 12416524455) (lf 12416524455)) (node (lf 8929206034056162730178) (lf 108864469516300) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 1098959680723648524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 131952939393136) (lf 9002956974950468698186) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 116559775957038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 122608700391460) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558109) (lf 936830091722522644) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85771907383428) (lf 102264245534736) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135012671898730668) (lf 1080980466318344238) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564549) (lf 122610043469874) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 828753594659684388) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 1080963973643681816) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 8855365002464456196160) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091565) (lf 936859779543466058) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440961) (lf 8707800042780114944038) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3187075) (lf 882808887232200764) (lf 1204363)) (node (lf 129754989961386) (lf 1116987276863143976) (lf 129754989961386) (lf 129754989961386)) (node (lf 12544308438262509879316) (lf 129755190755340) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 936842186350477324) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 13825064995) (lf 129756868477020) (lf 9731956875)) (node (lf 106115288719529) (lf 864791195556511798) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861204) (lf 12818546724) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527037) (lf 9002776801278559600660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642887) (lf 981863890047156240) (lf 14429642887) (lf 14429642887)) (node (lf 106115557171361) (lf 113262180548666) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 882808887433527356) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 945857082320945188) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 1117024657037197336) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 9150566958536455831630) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 945870277333106768) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 7674737340853250474026) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 11544059928) (lf 1062968271932588092) (lf 1105927)) (node (lf 7583637521) (lf 136350717116456) (lf 7583637521) (lf 7583637521)) (node (lf 1098997070629994644) (lf 1004410478975811604) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136905775554777) (lf 118759872757772) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 114359947894926) (lf 1116999922857476160) (lf 114359947894926) (lf 114359947894926)) (node (lf 94905178124557991190806554) (lf 1135020367338766414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450596896) (lf 909818390569893926) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 7674692292762348781588) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 819747494782369816) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 13825212494) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 936856481008582724) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 909835981346619428) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 981879287236476956) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 1080981565830070358) (lf 1712209) (lf 1712209)) (node (lf 140753663541484) (lf 122609640112210) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342675) (lf 972885283597484082) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9664774276) (lf 94569275613224) (lf 9002956971651933814852) (lf 9664774276)) (node (lf 1089973376418857106) (lf 927833888658145320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136903762043093) (lf 1062930883168428052) (lf 136903762043093) (lf 136903762043093)) (node (lf 8255135803) (lf 118761215098892) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 702640713149677584) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 1135043457082949752) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1004410480452206634) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 9002902902068126203924) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 113254932529176) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 16107044960) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 1004413780866187334) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 1098993765584617508) (lf 3309875) (lf 3309875))) (node (node (lf 127005875314855) (lf 7084369465202851627036) (lf 127005875314855) (lf 127005875314855)) (node (lf 131955422773392) (lf 122605478772748) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 134148203995228) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 972880885953560632) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3309933) (lf 972892980581646392) (lf 155659)) (node (lf 10994736874783047434250) (lf 1134992876326617116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 111057050353676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 108856349065228) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887580933094851559428) (lf 1335342) (lf 945870277131780176) (lf 9887580933094851559428)) (node (lf 35737953558569) (lf 138550008840238) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126021967331803290) (lf 111063492804644) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329235005) (lf 1062930883167944724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 954848892909928580) (lf 117657408552976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1135012671898615964) (lf 1135039055815114798) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15906676933) (lf 882806688410271800) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 118758396182564) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 981890277923356696) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 9298140903429819285568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 118760812568650) (lf 15906676909) (lf 15906676909)) (node (lf 3195205) (lf 7453286339975785627690) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3506557) (lf 7674755365147364638780) (lf 1597587)) (node (lf 15839232173) (lf 864783491727212584) (lf 15839232173) (lf 15839232173)) (node (lf 134704470319301) (lf 134148203995148) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 1098976173398310924) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 14631329882) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897448) (lf 1080963977670688822) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826911) (lf 129749620613156) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910140) (lf 7231952420594004721684) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1261025489527685140) (lf 756690501989793816) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1153027620231151800) (lf 131953878499386) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 936853738470637628) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490073) (lf 1098979471933243428) (lf 3490073) (lf 3490073))) (node (node (lf 4362346521) (lf 92369446043676) (lf 4362346521) (lf 4362346521)) (node (lf 131405666967755) (lf 9298239990318203011150) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211053) (lf 114362027835472) (lf 7584211053) (lf 7584211053)) (node (lf 3359055) (lf 972888581595545642) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 1597464) (lf 972886384317087812) (lf 4765048839)) (node (lf 1369155863667081232) (lf 8855256902879259574312) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 119311441748167) (lf 1004413777510744084) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 909834881834975244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 116559172075604) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 1117009267364134996) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 945860936248999974) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 8707709960891962720276) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 1116985074618007576) (lf 12550627467) (lf 12550627467)) (node (lf 15369543813) (lf 119860995244116) (lf 15369543813) (lf 15369543813)) (node (lf 109412288176133265261412394) (lf 118760409915460) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326245) (lf 108857825738788) (lf 3326245) (lf 3326245))) (node (node (lf 1315073083908046852) (lf 10469359644) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 62128917192783) (lf 1135026961187078234) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663525072) (lf 14497079388) (lf 140753663525072) (lf 140753663525072)) (node (lf 3473751) (lf 9002902918560800620594) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11275468932) (lf 1409187) (lf 1098986069003305028) (lf 11275468932)) (node (lf 65424767508531) (lf 963862685677174824) (lf 65424767508531) (lf 65424767508531)) (node (lf 16644776150) (lf 105014500835364) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 118761349333004) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 94567664042000) (lf 1220629) (lf 1220629)) (node (lf 1423205656064114716) (lf 13825065006) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990851) (lf 122610043404330) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 972891878654083092) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638229) (lf 138546786975768) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 945864779774967878) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522871) (lf 134148203970596) (lf 3522871) (lf 3522871))) (node (node (lf 8486322021408760414342) (lf 864776896805077020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 105014500835340) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 81366276538380) (lf 16309182643) (lf 16309182643)) (node (lf 3539297) (lf 7674728341350577111096) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1062968271664152632) (lf 1138821)) (node (lf 129205167022219) (lf 11544100904) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995624981) (lf 115461539381260) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 14495809548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094170578948) (lf 12215148598) (lf 1098997070293794896) (lf 1206980094170578948)) (node (lf 66524279136297) (lf 13825835086) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 114355585286180) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 7231871355800711905300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910023) (lf 136349106503696) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 116560447045686) (lf 516151) (lf 516151)) (node (lf 909415) (lf 909828286174543928) (lf 909415) (lf 909415)) (node (lf 3244301) (lf 936842186350477348) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 1135012667535654936) (lf 1237135) (lf 1237135)) (node (lf 15906513093) (lf 9150666030031676768320) (lf 15906513093) (lf 15906513093)) (node (lf 7584211023) (lf 122609103241290) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 972878685990748202) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 7748569363040101335100) (lf 2483134469)) (node (lf 4362461225) (lf 1134999473395974184) (lf 4362461225) (lf 4362461225)) (node (lf 119311307415701) (lf 122605478903828) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 936849882931986444) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898509) (lf 16107044931) (lf 44531361898509) (lf 44531361898509)) (node (lf 136352328261800) (lf 963875884916981824) (lf 136352328261800) (lf 136352328261800)) (node (lf 778319) (lf 134155384815652) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 7748461254658811691028) (lf 1056879) (lf 1056879))) (node (node (lf 1261038684137005076) (lf 864776894657298456) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 827433) (lf 103360469106748) (lf 827433) (lf 827433)) (node (lf 3522845) (lf 118759872757796) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 756690505747988508) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 9150566961834990714964) (lf 131405532717255) (lf 131405532717255)) (node (lf 925805) (lf 1062963868517261392) (lf 925805) (lf 925805)) (node (lf 3211601) (lf 972891880130478122) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 131948912074776) (lf 909834883042984004) (lf 1630343)) (node (lf 11289920815357025861650) (lf 9150422822457658785832) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441649815) (lf 945837291984273428) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284664) (lf 936857579513495564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 119859854442586) (lf 5570256915) (lf 5570256915)) (node (lf 138001260109995) (lf 1080983768879988826) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 122606687322150) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 7748515297854340235284) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 105564659515416) (lf 1286173) (lf 1286173)) (node (lf 5302181895) (lf 14362083414) (lf 5302181895) (lf 5302181895)) (node (lf 15906726059) (lf 122608700588100) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 111056849027108) (lf 3195179) (lf 3195179))) (node (node (lf 1315106069256880132) (lf 113260167282716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510223377) (lf 1135039055815114848) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 129756868477023) (lf 7852679251) (lf 7852679251)) (node (lf 3195229) (lf 8707800049377184710706) (lf 3195229) (lf 3195229)))) (node (node (node (lf 2885787659) (lf 113262785298510) (lf 8707800060372300988486) (lf 2885787659)) (node (lf 101717107957927) (lf 1134999473396383784) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978131) (lf 105015306240036) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 134148203970572) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 981879286431170576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399599773) (lf 16107044910) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 1004403883919212594) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 972892978165727252) (lf 17249050817) (lf 17249050817))) (node (node (lf 103364630364308) (lf 13825064984) (lf 103364630364308) (lf 103364630364308)) (node (lf 180325276237892) (lf 8855401025763917086774) (lf 180325276237892) (lf 180325276237892)) (node (lf 132507057873069) (lf 108858027245638) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359035) (lf 9002812839971183280166) (lf 3359035) (lf 3359035))) (node (node (lf 2751782949) (lf 8043735265026314502172) (lf 2751782949) (lf 2751782949)) (node (lf 102158438020455122562727954) (lf 97862910623756) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 846758097832804364) (lf 68727597867109) (lf 68727597867109)) (node (lf 3309923) (lf 7674737348549831868472) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 9003074058645175894072) (lf 1138823)) (node (lf 8633913990596238000266) (lf 954857690277511208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 14496292876) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748884) (lf 936839987327189004) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301739535) (lf 12885426211) (lf 118761349414994) (lf 5301739535)) (node (lf 66524816023577) (lf 1409120) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 122609640030244) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 6936741465019331723284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838921751) (lf 8855364976076177129488) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 131953610063926) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 118760075100216) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 882806686598234148) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 1080983764853276696) (lf 1826959) (lf 1826959)) (node (lf 15839396042) (lf 954876377143345230) (lf 15839396042) (lf 15839396042)) (node (lf 7449731119) (lf 1098989372571549770) (lf 7449731119) (lf 7449731119)) (node (lf 3457353) (lf 7674728333653995716650) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 107213927612432) (lf 9002947960054632546364) (lf 4630814725)) (node (lf 7583834159) (lf 113260972589096) (lf 7583834159) (lf 7583834159)) (node (lf 972894631594852500) (lf 846758100181942292) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147449) (lf 1062950674377408524) (lf 8121147449) (lf 8121147449))) (node (node (lf 5435957261) (lf 16913031292) (lf 5435957261) (lf 5435957261)) (node (lf 67623924949035) (lf 1116998272247857216) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695248) (lf 882810541465698342) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105595) (lf 9002839851673342902292) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1134992876326060056) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 13282196226605658701864) (lf 909834889686761540) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3473695) (lf 118760409694244) (lf 3473695) (lf 3473695))) (node (node (lf 105563922071696) (lf 11544002588) (lf 105563922071696) (lf 105563922071696)) (node (lf 8191291231262545068174) (lf 1135023662652194900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 925777) (lf 118761350226002) (lf 925777) (lf 925777)) (node (lf 3195219) (lf 7674674294856513683506) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 8707800059272789360708) (lf 13355901063)) (node (lf 133603213598867) (lf 864783493874843688) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 122610043224084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 945866977925742604) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 702640708586242064) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 136350985551968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1098969576328912934) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 7453376399873705295892) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129505521677) (lf 136350985551896) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 14630518874) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 1098986069003329604) (lf 16846250155) (lf 16846250155)) (node (lf 3178801) (lf 1062963868517138468) (lf 3178801) (lf 3178801))) (node (node (lf 56628540203047) (lf 10469769244) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948559) (lf 14967046207) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 134155385634932) (lf 16577896691) (lf 16577896691)) (node (lf 3342685) (lf 1098976173398655026) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11476787339) (lf 117660831809622) (lf 1098987168514932806) (lf 11476787339)) (node (lf 100617327796375) (lf 1409070) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 105015977410596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 846758097832935444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981046450943836164) (lf 1135001673762045968) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139101174472877) (lf 954868679756480558) (lf 139101174472877) (lf 139101174472877)) (node (lf 827429) (lf 936846585403932722) (lf 827429) (lf 827429)) (node (lf 1157563659344281792) (lf 1062968269248233492) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 778273) (lf 16107044888) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 9298239977124063477814) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 1062972120894373958) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277117) (lf 7748515307749944885286) (lf 3277117) (lf 3277117))) (node (node (lf 3825541157) (lf 9298113862040845713436) (lf 3825541157) (lf 3825541157)) (node (lf 118211795902611) (lf 103360468844556) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 945837291111350284) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3228009) (lf 972888582535069752) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 548869) (lf 3178861) (lf 972891881070002232) (lf 548869)) (node (lf 12349415590) (lf 9298140883638609985564) (lf 12349415590) (lf 12349415590)) (node (lf 8043744303020015894674) (lf 108858027065356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 91262015537164) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 909820593553129611) (lf 138550009159804) (lf 118760812544074) (lf 909820593553129611)) (node (lf 9076653869361651826838) (lf 11543511086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 108864469516324) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 70926889492573) (lf 945837291111481364) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 954848892909928580) (lf 105562780467216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1135012671898730652) (lf 131948912312366) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 122607492628530) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 882796790993436708) (lf 3252619) (lf 3252619))) (node (node (lf 1319055) (lf 1116992771199516696) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 8855392024062220468288) (lf 13893197963) (lf 13893197963)) (node (lf 16175177901) (lf 945866978798223434) (lf 16175177901) (lf 16175177901)) (node (lf 3506497) (lf 9002947947960004640806) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3219847) (lf 7674737350748855124028) (lf 1335435)) (node (lf 15839109290) (lf 1135001675372658728) (lf 15839109290) (lf 15839109290)) (node (lf 119311307530437) (lf 129749620613132) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130803) (lf 945849385739436044) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 13825065027) (lf 134154915053660) (lf 9731956871)) (node (lf 136902151184567) (lf 927841590339813430) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839366271999406669852) (lf 6376095780) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975724) (lf 7748434233061047418900) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 1080943082923098128) (lf 14429905047) (lf 14429905047)) (node (lf 141300197728441) (lf 117660227125306) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 1004410481660166204) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 118759604289572) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 1135039055815114776) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929465358) (lf 1080977167783559246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1004418179583852624) (lf 16040911055) (lf 16040911055)) (node (lf 3260747) (lf 891806190882308138) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2617368583) (lf 13087637528) (lf 1098997068951617596) (lf 2617368583)) (node (lf 7583834129) (lf 138549740404776) (lf 7583834129) (lf 7583834129)) (node (lf 1761367) (lf 891817739512496148) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 103360267517964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 981901273039798307) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 981901278542774356) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 1004413778718703654) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 7748479269057321205780) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 864783491727163416) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 131955220676686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 1004417079266902084) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 936857579513495588) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 94568469757980) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 9298239994716249522262) (lf 6510223439) (lf 6510223439)) (node (lf 132507124990160) (lf 1062964968028889170) (lf 132507124990160) (lf 132507124990160)) (node (lf 3424597) (lf 882803389674061874) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92368641507460) (lf 13087604776) (lf 118760409890884) (lf 92368641507460)) (node (lf 8929061901273685835922) (lf 8855364989270316662824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564376788) (lf 1062972117538930708) (lf 14564376788) (lf 14564376788)) (node (lf 16980599027) (lf 114355383959564) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 9150287701274697891856) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 12214255662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 891817740988891178) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 7674755343157132083220) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 6442827800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 963883583311200390) (lf 16643981408) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 936857586962661446) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 14496268324) (lf 3359031) (lf 3359031))) (node (node (lf 819747502366670982) (lf 8043600157037493141532) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1728595) (lf 12818087948) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 134155384815708) (lf 16577880243) (lf 16577880243)) (node (lf 3473761) (lf 846777891189915704) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286739) (lf 3342701) (lf 945857082992246840) (lf 286739)) (node (lf 10994736881380117200906) (lf 9298239962830412316700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1744981) (lf 114362027737100) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 111055640756236) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9887580933094851559428) (lf 548910) (lf 9002956978249003581520) (lf 9887580933094851559428)) (node (lf 35737953558553) (lf 12215222326) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 111057050353700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1098959680723779604) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 116558702747780) (lf 119856431841296) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564735) (lf 102266795671606) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1004410481391730744) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 1062940778772611108) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 105559559241752) (lf 1269903) (lf 1269903)) (node (lf 14027415749) (lf 1080969471202164800) (lf 14027415749) (lf 14027415749)) (node (lf 16980484269) (lf 122610043666506) (lf 16980484269) (lf 16980484269)) (node (lf 3227973) (lf 9002812842170206535722) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 972888582803505212) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 963862685005758504) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 134155384815628) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 846777889042399244) (lf 16577880279) (lf 16577880279))) (node (node (lf 927820697673220230) (lf 1597536) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136352328261814) (lf 1116992774689718326) (lf 136352328261814) (lf 136352328261814)) (node (lf 794719) (lf 129757338239012) (lf 794719) (lf 794719)) (node (lf 1139548161054703804) (lf 7305739396888977145876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10330428900450345598996) (lf 94568469200920) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9445602264933595545760) (lf 136351925076026) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 991335) (lf 936852082962071612) (lf 991335) (lf 991335)) (node (lf 3522841) (lf 882808885621522468) (lf 3522841) (lf 3522841))) (node (node (lf 6509830169) (lf 6715371533333206204444) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300559) (lf 8043744303011894837332) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211025) (lf 114355585384528) (lf 7584211025) (lf 7584211025)) (node (lf 3440975) (lf 909820589391822890) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1171591) (lf 107214597963800) (lf 891820484533469252) (lf 1171591)) (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 936853735786283028) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 936856480001851404) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570207763) (lf 116561319559252) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 1135023665873649748) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 7305793440084505690132) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 11543101464) (lf 14698111115) (lf 14698111115)) (node (lf 1026937276495052932) (lf 14227865684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 122610043617348) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 936859778536783908) (lf 3162407) (lf 3162407))) (node (node (lf 1315106069458231330) (lf 100066027552796) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 53331750412305) (lf 9298239996915272777818) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 14496292956) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 9002920932959310135346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 1597612) (lf 7748542346939895201862) (lf 1138699)) (node (lf 30239992635415) (lf 8855401018067335692328) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644776148) (lf 122606686879780) (lf 16644776148) (lf 16644776148)) (node (lf 16846315739) (lf 115454895603724) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496403) (lf 11543904272) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115557187757) (lf 14227767342) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990819) (lf 93464864456746) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 936830092528189460) (lf 8657838145) (lf 8657838145))) (node (node (lf 846764701413228692) (lf 12214255640) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 581701) (lf 138555109113976) (lf 581701) (lf 581701)) (node (lf 1639378441600868452) (lf 1004418178912763974) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211577) (lf 1099008059235991588) (lf 3211577) (lf 3211577))) (node (node (lf 1035927981061849222) (lf 9298023790048298139676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222141603906) (lf 122606686879756) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 747678904554258444) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162467) (lf 972885284000137272) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1098997068683182136) (lf 1204357)) (node (lf 837764100167843978) (lf 819749701456150568) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 64327135158341) (lf 115455096930316) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 6174310412) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1206980094371930116) (lf 12214362166) (lf 1062963868517236816) (lf 1206980094371930116)) (node (lf 66524279136281) (lf 14228488276) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 122609505796132) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 7748380189865518874644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 138548129792016) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 117659958689846) (lf 516143) (lf 516143)) (node (lf 974951) (lf 936849882932043832) (lf 974951) (lf 974951)) (node (lf 3260685) (lf 945849385739436068) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 1080977167783411736) (lf 1564823) (lf 1564823)) (node (lf 129756332376260) (lf 9298239982621621616704) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584210991) (lf 1062960575552520266) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 828755796099006506) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 972891881338437692) (lf 4630618117)) (node (lf 3154452497) (lf 100066832859176) (lf 3154452497) (lf 3154452497)) (node (lf 134704738771093) (lf 860278798225293332) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 945857082320945164) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957263) (lf 16107724912) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 981890283426496576) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 860285396503117862) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 972878684514353172) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 981870486713761816) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 117660629778496) (lf 581699) (lf 581699)) (node (lf 991345) (lf 122608163717180) (lf 991345) (lf 991345)) (node (lf 3359007) (lf 891820483057057828) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 8855193845887406506012) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 9298140914424935563348) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969261) (lf 1098992666072973375) (lf 8657969261) (lf 8657969261)) (node (lf 3260753) (lf 936842187156095018) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208351879) (lf 131954482479128) (lf 7748569367438147846212) (lf 11208351879)) (node (lf 102816619585683) (lf 7600923341861002149928) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521802424) (lf 118760543928332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570453523) (lf 1117012562409111587) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 1117012565899018330) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 1062954526560845862) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 972885281584218132) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 113261241024536) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 1062957277017636932) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 945870276460675108) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 1135043453861691488) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 129757339123820) (lf 7852679219) (lf 7852679219)) (node (lf 3244381) (lf 9002947954557074407474) (lf 3244381) (lf 3244381)))) (node (node (node (lf 5033271307) (lf 116559776604244) (lf 9002947965552190685254) (lf 5033271307)) (node (lf 101717107957911) (lf 9150666016837537234984) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278171) (lf 122607492284452) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 747678904554389524) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980732527781374738436) (lf 94567664451600) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139100906021037) (lf 16643981358) (lf 139100906021037) (lf 139100906021037)) (node (lf 893029) (lf 882810542271004722) (lf 893029) (lf 893029)) (node (lf 17249018097) (lf 945837291782946836) (lf 17249018097) (lf 17249018097))) (node (node (lf 103364831715476) (lf 14227767320) (lf 103364831715476) (lf 103364831715476)) (node (lf 1663051) (lf 981884780768084022) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 122608834805830) (lf 16980484331) (lf 16980484331)) (node (lf 3391803) (lf 7674674288259443916838) (lf 3391803) (lf 3391803))) (node (node (lf 3825541159) (lf 954848889352650780) (lf 3825541159) (lf 3825541159)) (node (lf 102158438020456222074355730) (lf 105015708942348) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 882786895388639244) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342691) (lf 972886383511781432) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 7305793462074738245692) (lf 1204359)) (node (lf 1053944578863022218) (lf 963864889532268584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995510293) (lf 14967046156) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 91265639432204) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 12886237248) (lf 1062968273408983122) (lf 5301723147)) (node (lf 66524279021593) (lf 16107536496) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 14497079332) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 7231889370199221420052) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 9150512881256066826256) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 122610043519032) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 891813885987192868) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 1135026961187029016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15839346884) (lf 8855392031758801862734) (lf 15839346884) (lf 15839346884)) (node (lf 16175194347) (lf 1098989367538212938) (lf 16175194347) (lf 16175194347)) (node (lf 3539273) (lf 972885283060613162) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1220741) (lf 9663963152) (lf 972892980850081852) (lf 1220741)) (node (lf 7583686673) (lf 117659019165736) (lf 7583686673) (lf 7583686673)) (node (lf 1098997070630109332) (lf 1004406080929234964) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131065) (lf 1098979471933243404) (lf 8121131065) (lf 8121131065))) (node (node (lf 10035389081661512728588) (lf 878307492667850806) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 94902964506261946789871642) (lf 1135012670757371968) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12986944728738600452128) (lf 882796792805621798) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105591) (lf 7231970434992514236436) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 94569274605592) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630403) (lf 136352327729216) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 909834883244310596) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 107758314094628) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 864785696924631068) (lf 303139) (lf 303139)) (node (lf 8781650092566125297806) (lf 9298239993616737894484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 118761349439570) (lf 132507192107217) (lf 132507192107217)) (node (lf 3227987) (lf 972878686527619122) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 9002947964452679057476) (lf 13356032135)) (node (lf 837769598262853778) (lf 8855301938875533361192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 81370236551188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615723) (lf 111056849027084) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161191059) (lf 94567663861776) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 138550008840288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 1099000915765919782) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 7674737328758622568468) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 138550008840216) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 131956025983066) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1099000917779185732) (lf 15772246187) (lf 15772246187)) (node (lf 3244337) (lf 1098992666072973348) (lf 3244337) (lf 3244337))) (node (node (lf 88859811084653856798556166) (lf 131951865233436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448465) (lf 14497079391) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 129755190755420) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 9003074055346641010738) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 119859855065178) (lf 7748569370736682729546) (lf 13624270987)) (node (lf 135801968418983) (lf 100067101294638) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 122608163455012) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 882786895388770324) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182981046451145187332) (lf 9664053264) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 139101174472861) (lf 105559559241774) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 1004418177570586674) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 1098997066267262996) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 16643981336) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 864793389479493690) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 1098987168514957382) (lf 16175177957) (lf 16175177957)) (node (lf 3350935) (lf 9002893904764476096550) (lf 3350935) (lf 3350935))) (node (node (lf 335909) (lf 8043744272225569259548) (lf 335909) (lf 335909)) (node (lf 133604958691475) (lf 107764957872140) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724918087124272316500) (lf 118757188075532) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3260777) (lf 909828285973217336) (lf 3260777) (lf 3260777)))))))
set_option maxRecDepth 524288 in
private def p32198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c5b9494d930e25341468992a2cb037c20541eda2ba07b28b1cf6108223cf28b0c4b908d107b602981eca2bf12dc25c8404a2bb14a429286d884a70714129515b8686037c20451598cda0b7287dc6f321f5455e37a832ea2ab0d0c2045153807e01a28a8c287024601a28a7c1b705f2453216fc31b05bd45360a28172a297157c042821ca29306dc0625147863206e4195420b838601d4105420f838601d410743ad871a0eb41d05145a28a451c588829d163d451e1478297167d45164bf896f052225ca8a1c6c70d7a19628a0c31b0bbe178c170513f806e44e289ec1c300f6083a89dc6170bc210f289cc501068d1d4e2808547066a070c03a8037041e1d4c1a347938fbe1e4a391c7df0e4544de28586a50c2943de19a816121da43dc3ca87258efe1c9289ac4df09c219e2899c6f50d5944c617f912f8dea0cc2371c6e3064544b625786eb07b2130a895c1bb06611fee27f87faa253447437886d8a24f0cfc25d84b906d9449603d820c8ec320943b0512381d21032138c31504e1448601790bf04b60a1288fc7e30e6720ac399511d8cd2199c279511b8aae16a20f5c1c703d50cce18c86f9054e0cca88cc3190665445e09d847ca22b1e1c3f4c7eb0fd14446332813d058143ee2cf86d8a1f312dc18d86770db105de2f680e904c505d60ba818302ed43de21180cd01f9196e04084e509c6137c10f8149005d195e32d86bf0cad43ce40487469f7f19ac353474f82aa0412385c7c910621c9a383c6890ad9074e38590150a1a3fbc38381d28e1f07fc0e8470b9e4e15840e990f90a2243cc0e98ffd1c7202147ca8547037e13d487b8701a1f61d1a0e9d0f9202e1d3c26e84db1e4e1c3c7f78041005e1c040ff81d28e0317542eb900d01d23efa0e9cf270e023adc01c90f9202e06fc27a81d30e921c2c40b870f1fde143480a9013221f1a2421086008e031d3c26e84db21f2405c793870f1fde010401780c7037e13d426b80dd1f7e175c88787430e021d8412a82b72222087c7ca5111a2221c3c7f7850d2227082411351119e4e43e480b874f0e1e3fbc286901509ba136c020802f01ba3efc06381bf0bae13d488787430e021d8412a82b704a609a43f780df201a0cec26b84d5043a3e542a384d30a3607bc7bc510f83aa38e2886c1ff1e4d07560df81d4a21716cc882c5450ad11c3e793803d066a06fc87c901709ea441401f8eb70e1e43b2882cf27007a06fc3a790f9202e13d426e84db005e442c387c7930e1e1d2c882510b866a43b41a38eb7082e037c80651098a8e15a287ec68b0ad51d3e3a78f27006a38e23a7c0531ef21d3c87e510786de3fba881c78f1013207440450fd838213d479381f503a51d3e793804500aa3fdc3a187010e9e014c7bc81c10a3207d40ef90fd045e3e5287ec4dd09ae086c87e858d202943f602a8ff70a32014c7bc87430e021d3c02281c103ea078413487ef066e43e427a85610a220dc480390fd09a615141c78ffca1fb007c80b84dd09b2175c1318fbe8ea743f43a950f9a2063c9c2878fef007a06fc27a90f9220b07fc0e951038a1e1c1c7f750f9a1f23adc2878fef09ba136c26a8d1d1a3e0dcc1b790071fee01541b4803f076600bc35880c300c943e63a5870f0f26143c7f790f9083e404a87ccf270a1e3fbc01e833509ea0d1a3d0c637024e0a12383c70722063ff2383d1050f4238e43c787070e2a13d403790f90121441601e8f268f430cd427a84d500de00a400e9105202e142c80a8f270a8a0dbc7fb836907460df43d087010e86201c0e885390ad1441619a84f5068e10748095103a2060dbc7fb510389aa00a400e8369075644061b99006a1ff1e8487ec8250f1543ee383880921e943e63c9870f0e963c9c058801d002a07440f88066a1ef3c9c0eac03503a943ce28690150a8a0ce4793850f202e13d426c806f005200948798eb721ee404c34490d9100e1c043d0837f08e211cc205900ca1ef143480a85450672143c80b84f5085e404c806868908e643643d4837ea1e743cc71c50f58b6a15a2879c0390a1e405c03781bf21d21d1c38390130e2a058404a50f1803a005403250ef8f4220943a150ed8a0a00ec2118346a1d7106c06780fca1d3141c0ea50e78c6e049c22f50e583520604260873710621f82871c0fd21c31d24390c8110e41437e3d088250e2543760b0809690471cb43f58822a1b710dc036456f87ba043e2d185c8821319ac245406d821e005c084406b80da004c035456b8ade13242b545cd8d6204122e3c5c70d82173286cc5450ad9435e27985a90bbe1b62358c0db01b2067a357c6af0d7a1ac285cc1cb21710efe25d83be8f331f7c3cc50d5904a1e823cbc7010f2d434e41287528ff71a2c2b647c18e161f02381c7030ff51d8e3858762a1a31e9440e87bea19f1d543ab50cd8ada1ea63d08825100d1d5638787a88ea31d444138754a19710d486350c9904a1d3a863c33d069d431606f842b02191c76409871ca18706dc0b850c18242049401750bf8246047c017433186320cc285ec4b707ba0e0c1df461d80c2018c01746178c3a136430b50bb9fde104480650b981ba178c13150b7830a06340b950b5838e008c27181eea167061c0c7817283a306fc0e850b1838e138412c81eea15f1b1435e821105bd42b606e802f09da0992855c05700b6067a854c1b50645) (ReplayFast.packedGroup 6 0x461625086e10352461448a81bb2322463a8c2c4a10dc2461489651bb8c46094a8dcc671029209741705191878a031405483c91691462e09e86650585461e85185c48483461c5228241231624528c3d191230d11f609e847ca36f087c11351b58b0e171a8c8d19123670bec5505191a3222d9c5b786e113c206a425084c3230a2a828d8c05303d546465b39191235f0f5448a5191a3222d9c0dd918d078e2d2287dd0fb098546461e28b6716de1b848c8891503662a8417d89e10942463a8c8c3e3232146b60d1897ea357051c24651a98ac20e828d3c66108f946961c1848ca347140c8d0d181233f43cc2b6519196d64644522519d836e46328cdc387010d46661e98b66a32f0e0c8cac1510cee12328c9c6cf08c1464611c8af6a31f4614261518d815203128c5d18b148915be2c1856ea3174634522918b16d6160c2e3518d87c6462c5b551898b2a0d4c1d44241848246228c5c24323132cfc17e8aa08e5b1cb43c35187948a2cfc11a8af6821f130c1e283d3078e2dac5a48587021d46163f188050fc21dd417182ef165e04e433182c30d2e45461048561044d44e63e08790a24b0f9c1fc8b612243198423d5117820605c2887d18321f71a5c87bc8050fc543a63ac873ea1cb051c5b050dd8e221f82856c04f00a2067a854c70d0e7925360c087f4906f168c1e047eb8cc21faa41ac6e1106712848c1477b8ef61fb2418c0e90bda0992417c69509fe1a5a1d6c341075920ae18e9120905312bc8724827863a45420f6c1c703d9130637384c0904b00cc86e482189fe443a383c4ff0e0d20760e590ac8cd319a487d4295852a2532371c3110dc5205e19a9138902700ec87b48118a9644923f5c4b1222d1f7e01c90e88f6713f43874251838a09420e6c1bf039908360e1820c87030ce41c044c3895e130a139c31504e507860e081e083bf07040ef437d86720df2119c3170465073e0df81ce84ab071412a4789862242a2191c31106450d1e19a834687e70cec1f9435b866e0d6a1f7c33b07dd0fde19d83f687e30cec1f8447d896211f21d3c4b5074d11e625884788e6f1e2439b477b8f121dea3b6c7890ed91cbe3c4872e83031fac0c0477f8fd61eca396c7eb0e5904fe3bf813e80231dfc008474d8efe1d3238dc77f0e351c363ef870c8fb71f7c3ed47b98fbe1ee238cc7df0e311f0e3ef87c28f63204c3d8479d90261e723adc8130eb51f1e41087c68f9720843e5479b90421e6a402c82b10511f4641587d08eef20ac3bb47f190621fc2388c8310e211f3e41887ce8f9320c43e447ad90621eb23bac8310ee91d9e41887668fef204440b47d990221f623bec8110ef91dc640887708faf20743eb47a5903a1e923afc81d0ebd1c5640e87148f6b209c3da476f904e1dba3a0c8250e811bfe41286fe8f7720943dd46bb906a1aea3fac8370d751fce41986ba8fe320bc35d454d900a1532269c7f309a51fbe3f884d28e831fbc269473f8fee134a39ec7f509a5060639f81808e771cf40c047378e820602398c73b03011c4639b8180827f1cc409f40118e220042386c70d00211c2638480108e0b1c1400846ff8dfe0042162c31305890afe18982be85830c4c16042c386260b0a23dc4b108f511262598448889712cc22543a9896a0ea21bdc33906f50dfe19c837e86f30ce41bc43f586760fd28c1c4af098112f625784bc897f12bc25f50af836a42ba8b3c31b22cd0d3e19e834e821312dc08451578632455a527c1c9149d456618d9158a2cb0d0c8b2512d836644b289ec54b2279448e2f69122a1db0cd487651818a060752888c31322210f0e25d83c2842f072410b421b8392086a10cc1c90431121e25b8486871b0d041c643bd89760ef21ddc4bb07750f0625d83c085070c741414287863a0a1a144c31d051110161a1840485c30c6c17042db86360b6a16cc31b05b107a60e381e883df071c0f7421d8392087212fc1cb04bd098e0e58262881b0d0c20644078686101a0f3c1c703cd0dae19f836a88c712e423144618972118222fc4b908bd0a0618e8280850b0c7414242678396099a130c1cb04c109960e58264843f072410f436d867e0db21b4c33f06d10d9619f836486cf0cfc1b3440b8686102a22dc4b908b5117625c845c865b0c64196432f86320cba195c319065542f62d190bc891f12dc247448b896e122a244c4b70911123625b848ca2e30cfc8b8515f8686457a8a5c1c9229544c60dc9130a1cf12e48734177839605da3d0c31d0f4145fe097917d8fca1ca64108728a2f7037c08647398e72060274ac4e10c291da6410876896e73a545b9517983720cc28bbc723103145d62948654a2e715c42be84f2a2e3017c295836ca15f12bc37784c09efb05348574e979d2e106c20b8ed69d2f3bd4211906088130d0c2044e959d2a3a5c2118f7c9d2b106c20b8e94a2df04e40b3516d8836418a8b5c0a5033d45a60d487358fda059c3c48734a2cf19b416d44c5895e13121a7c041069d428e2d0859f09e5260e3f2881f9042207a4a2c4af0352127c2604295852a260c4a382911289260e14e829714910a5614f82950536260a7c4cf0120da106485149878d7e1b1c35344098bda10224a6c98712993dfe0a1816e96e73a647c484191efd10260748408949f0d042af84f285bb0c6c16e47598efe1d624c3c98705320a3c527498794c2)) (q (ReplayFast.packedGroup 6 0xfca93ac0df021549a61039266a3ef143c219834e948b143c5224cb9a4ce07c418d831d063209840bb91f70bc6333461b8cdb083600e428381d10e921fdc9348639055e451465c52738e1e49c62ff926d8fee1d22933c31d24ce0c64588926d146d49be02190c6a4db08d45735267863a0c641569266a4d7143c1a7526986360c7413085cf0bc617fc66d52678632498c65c52658bc24592931d263051a0a4c4b9526392860a3c51d5261863a497e02981e6906f0f8441b525d8626198c3f8525b830e063c0b752598dee17122f3c5eb0bcd1a5e3318696a4af061c1df51dd8146477292ac6bf0d9e1712901c1b3013a480c26247c9836e05ca35ac09d0f9a1f243d887e107521ad4923525382a219dc24550f78dc243da928c1af07aa4782927c0a5014e00ba926c1390cc60b02925c635051106960d287e10fce1c4438e8157017d492617d8330a48f06cc1ea84c4a48b06ec921c2ab2479490608c861f089148fe3a6873ea47b1be488c476d898a09cc3b687eca47710a42315239893612645de4bab87a62eaa073c29701cd48de09b848c84e70a5c08b862104e548d60b181651bfd48ce9188ad9092a272a918c49309422712917c12708c524f6249893ca45b198487d522b835e04ca914c61f0c85039e08b921c81c7039c071819ea44f046490e5225808201a2911c3f908b5488601f8106a43f005400e8068a43b1b9c8dfc1af237d486e18d8145033d48660a282dea42f1af42e551e3a162478a90ad11723fa00ba5d4c3c917512eae1e38baaa33702ac8cd51ed823a47b2909c16d0d6148462aa821a923f0f541e3891ea41f0c048eb520d8bc61862905c3f908bd4376257811921ba1312903d2070296097a904c50b0c29481e0bb82610bd6122a902c03f00c9480e1d392018f621f9a8ffc2f5229947f60a0810102e147ee0048094a3f312740d790f6a3ef037412f51f5824e118287bd18321ee1a528f9c40d088543ee37090faa3e30d0c1a08488a3df178c89b51ed8c4a09c28f5c389029e12328f4c03f00ca473e00f8104a35b0e0c8d651c9a3921eba8e2c11d0c4a25328d6c6bd0d8246962469199831e0efa8c7c7290e6146260c7848c96df045c09747578a56017c1b5472b81221c6c3ca41598e1a1d5a087c10f02b21caa5b5c03f215a00ba5b3d0f7230505668cc815895ef19ac8d24aa1835203cc8e289448e571cac5b54a458872431a48ac0dd0215172610d80a50189056608785c9122a05644f0d0b3229117262e48aa092ff1bcc2e545c9821e475c2e48b6e8c4708448c445c993c246b4550810f0c462dac8c78b6723a245f448a810f037644941958af716d60a2c11c8a45054a17244bf4b3f8f961f9248ac91515422cfc5b54915a39e24528d9c7c916931f84262415982b20f8c5a4518984ae00ba892c6fb225543960a081430c391d8e08a811304a61d8c3844b61827246ca5acc141028600ba5a4cb67169206bc4bf4b4996d6463c0ac8b6113c206dc5b386eb22622dbc87284c30fc21eb40ac83df169244940878159036e0cc435f83df169216548c483a916b20d440ba90b708c2118c215846e96c3463c0ac83df16922d84892c0a315ed2d860ac8b67021e44bc5b791d10fc21eb41ef8b490b2a46241d483a716b20d441bb8b67021e44bc5b784a103760cc435e86bf16c2449457b51b385d246ca892c7cf16ce12bc18b871102221184231912508dd2d8609b813b16c1479e08b8132a25f06ec89751e5828e05ca8f1c27d04c5478626291c5a2fa04d258fc71b101d056658f8158967f043c311415996ce24540ac810f16d6091c3758245167e29148e29146a3bf18bc36c51dd8b3a0e9a2f3c5e70db1476e0dc914ca3b31c0c3a251d78b1e08b28eac05500c919d633a82dea1cb043c24990e502e5474e0d291d10b370ba42cd4159963e05628e8c4a10dc2130a58fc10f0e572a84311c587045905665b5891513c205641228a4482b32d9c48a8623095e0694087897f23a22dbc37a832d05160a9458f8315022e474c5b583dd1692027409987270e561ca4388871d0fca02fc0ac84bea3a72c7c08b86eb238147464bf81a5021e128437084c30fca1ca48e78b6b0df60cb414582a50b93172409951cf847e2bda8d9c663058546be2aa8218821f46bc0878aa08483143c863410f848246cc08781b7018a029417a8587044e087c2af839ca35f46cc1f1824196ce46bc12051c38df6172a120c91516ce188c8d9810f04820bfc37d81b922322dbc14582a512fe1b848e151cd8efe1fd28e5c7f323931f2c2254b61891a2d828d9cb6b231e46cc08751c78ac20e7a8e2c97f05160a948e1cb1f022e47060d991bf898a45f409951bd8b0646461f185c68b93045c58f410f954246f448a810f23220bdc2c286f307c617242cf8227043e02141ce51bd821e0bf4311472d86461cb40995191821e0bf48c78b6aa30b1e1c3f484c4965f028c1d4410f821e2a8245dc677091d043e8c28b6b021e22e61f191b4905f1604279410fa30a27845b78b67122a043c311cb3f04762bda087cb6b09421b840d482e3117622e437d82ef165e043c2cdc66302720c4c25086e1035212bc3f087e30eea1ccc40282c30582059c0b486970d2a20bc03a85470bae03342b4880721a61d843a0820d04a6188c2cd87f0a30b27845b78b67230a463e59f823d15ed) (ReplayFast.packedGroup 6 0x126c4d152fd8caa11b25c4d11917111c562c185c48e0b1c5438252fb82f6131297cc05300d11ffe3fb87fea5eb12e425b92f4a5ef17848af52f581be101a979c34322454bc6604917117dd4bbe25c84bb06de3024976c05506cd4bae4fe849313e924f60e38206898312bc24e85f70982260c3214937926e24f449c52e9885a0d3a973c6f70cb14b9606183e4a5c701340ef52e1817a024296dc4d107e90f468c080770a8a0f4238bc0fd0e421c5a96ad0e323014aee3dd871ea5671b2424347658f861d92958c6890ad6203c3a69180a54b152c03a837f0f561d6438d874d041a024411b81d0a54319ac243529982be438c38751d9a3b20742945c0770121433623790b50dee1b6285ac46f0c56119a6efc2c704c936ce03b854506f911ae2ea80cf037e1f7c3a187490f761fdc1f985ff088e18e42354dad8106021416f4da38c6e48ba6cec0770a8a43341be4d978422053416c4d91807a14241a34d83800e08bc6754d798a0e175c0e882530ec21d0a6b9c1f303a1358606b8d609ad714246b3c03d194935862ed83f49aa34a943fa4d2d8a16186a674c06f043d339e18d831919632a4454982e513793296605870e990f1fdc4054c7589ce184a631c47307e9313e86481de988f00f46124c31804a097a612cc0b03a1303e31f85fe98174a2c3a54bf18a8e1c1a5f6c07708e60dfa380c1cf04cf43cc2b4400784ce001c27e8bed253a2fc460581d10e021d1c40492690a8e151467392af1ac1302e0ff80068e032fc4133800709fa07443a3880906e249a42da927b0a8e15142b586390e0233a49578d828e0319ec3808bed063a0e3c6c58d9100a61a240f78d9d09aa13842198612980b025424d90d897e32fc46128bed253a35e43808267000e13f40ff81d10e961c641b88db3071e365c6ef807701220254058816125be318a5f8c70117da4a7436b819b0d8a062418c839507260f0406285cb17e230146078c0b254216f41d28b8504762c0a5f8c19b0e020e541c98267000e13f45f6929d063a42d40e3819124c2014c02081f103de074426f87430e96435438c8bf1010e00bc6188075256a334405e8d671b06313c2a580df06fe368c1be4c3197da4a74673837119d12fc6380839504ce2fb418d92990442087c0378091012a02f46d681651a591c06133800709fa2fb438081d103e24982380c267000e13f45f6929d063a1d2c3a3879310122fc41a3837306de014c6b381ef09c230c46bc92690e024aca618c40f17da4a743668191072212346b98411083e35ac8b28c4697e31d2c38c8bed17fe4b440298091012a02c46a88161240a3102133c267000e00d401e8bff17da001c01a929d072a30141b88c0e84cf2fb400384fd24c207c40e78007006a1d1c4048bf11849001e64380070a8e151496a400797da0c7402981ef09c232945f380331862099c63a80371902135464392b109ee001c0029269100e1d042eb834f087232c25f8d2690a8e15145f84c87994a32ac5f6929d190e1b5c0cd86c503122f9c01b92db19012fc65f892af1815329695d86d70d8a0c645f38cab09ee32946388547044e17142da8a89157615a411d92dda5ba2032652c5b517da4abc6468545194a01dc27b8569101a1c6404880950162058461892df80a6481296ec71925694aee95d8bed253a1b5c0cd86c50312321c6408be725b70e541c983c1192632341d285cb018a16f405e891ca5772fb494e92baa5b317848aa52d786364b3a96acc71255e3232969c46d0baa18e42ff52d180ea01dc67192af1a794b3e11682230aaa087a874c54b21d244f2966c297053a2a92965c8ef259329f411d8a929bd337a420e8ddea5330c6c18e82192532085a963c4fd09f632023e6c7b10f994b16381853c84cf0c6c18e80dd04cd4b0e411812ea4c7498c51b52c18c7e043a95fc4370cb14af62738614a5770dbc64352b98bc2037c2189154a56f476429e52b3a566151c9578ce6a56b01d404852b3a53a0dbc6b052b1863a144c02981ee8e03151401e87010e1d4abe18d92ad8abe4aae042821ea553152c1be4da3874a36b42398da2989f36b40b08c4ea54f033c2ea83f2a54b12d40518180a5471f0c3a552a18dae1b141e285cb03360f046028c0b074a16f448e529f8d9a0644213848aa53b0c7494dc52b00be07ba94cc4df003a07ba1e8c7430e961d1c86a871910120df404883d10ad14a5e31c846ea52b01dc9445293889a4a4602a836aa51f01ec2a5837ea51b01dc04a528b8f260d1a944c74b0e3202522fdc7490fee17ea943c5e10c254a1618d831d250703a42f68266a50332f40484aaf957a0a3c557527f863646ba636c3e301892fb65f68c6ca4e32cf411d8af4a4d313dc87a52678bc6098266dc2e51661334603a8094999b009408542b98572151c1074cbd8e2a1d1a522c043148932e632782ae996f49c40e84c3786320aba5f6d269197232dc93381f1063a0c6427e8bed197a00f40e687490fee334415786390c9e336c2eb85ff0846103c20b8c37199a49f601f927499af05bc0af8cc993a6274417389e297db13f4934926703e20c7418c82af0c72335c36b819b0d8a06241ca8bed199203142e580bd0b7a244a93dc7450e061d1c40484fd0b6a49ea66bccd70b6a073c3a3874510121c0c93dc569099a14f2870c03901f643840e85279889a456a93bc5db01ae))) (q (q (ReplayFast.packedGroup 6 0x2ed6983822703aa1d1c404874b0f2600d427e840f260e0d1c5da84351bae2eee25b85b521ea15ac56d8ad50a8e124c6784bb59ab633945d7c54721e92e960508dd697371d340ea49f581ba041246bc36f06e64c2c6b4420f8a36146463791711915027e8e683a88023004404f8c61189a235c107836f1889271625c84bb0a36146461c91711891235e6358c5d09f2046c62b85d50826235c4fa8c490a3227124fac4b909760d9428989c58a2e0e542a28c6691af314c1b8820fa616312208dc4b9096e109c987409f8022027c10789c513ea1a4c98486c30da2194c25684b709762f746ee8dc108e62f2c5d288d7023615141e38dd7072a36aa4fac09f0022083c4e2930913ea2e6c6ee84f91b821754207852f0a2e15149858dd71ae20e545cec3711b552e6e6ee86cb0d8612dc6e0841308e630fc1ca86a72622375a4fdcddd0c7e347a4fac639086a45824e2cd8f0d2710d4050420f813e004410793130d260cd427d8037138a27d46c48da1082217541a3878b13f61d040df8c9093f712e425d851b0a32331c8b88d6493eb13ec4fa803708222fb487f834693eb4c4c4fa49c5813e00441078693262627144fad30b06de35ba4e2c011138a027c107869326160dbc6b249c589a2004404f820f0d26104401b84fb068e1e2c3dd847307ea031c3ca871b00ee00fc082870982aa0252349c6931a81145e239833917da1e9c3aa87c10e7a003c1fa4515897212ec28d8519198245c469d411b882611cc2ea84f906722fb43d387550fee1f0439e85f907de0fd428a85170a3219fc342811b23951a4e6af93131a96104c2ea84f900ee1b0c36887b30caa4c2c69d8519105a33040e0804d0e1233e44fa86928e1320b466081c1007e01dc0c5819301ba04140aa81730e12097c4e289f5806a3212384c3390e11271613482a900d602c4642808f03ea1c4c86481e08e130adc16390e919c91a4e19c8ced01ae1c22107cd4f0da200443618653013e13ec01b8693068e1e543a68ddd041e18fc68f89c5194607d40e649c5905a334a4e1c4b90976334c8b88d70905b00fc3c6c20525f11a4e20e8ddc8b3312e425d8cdf22e23602107cddd006e13ec36586c3096e10741a387910fee083c21d8bb51776124c24a85f9178227ec2e785d70baa1aac17c8ca519fd083e20e84fb097212dc06f840d0b9e17fa04fc09f1b8a4c4c6e8409f8022027c6f386930b32355427c840f068e1e3438187950e3620b431c8d951aaa01dc25d8399041e16ac1f288cb81620242107c20f0a7a0dbc0f88d77118f01548a9482d8022027c2cc83e708761ece25c846c8d2700dc6aa8599886a37422a6c04309571434863420f897212ec28d851919aa45c46bb4011841e1ecc9528011013f02846e840118022027c23ac41101ab02846a7409fa5ee12e42338dc080230e7c04f807725ee00442398d4b09f600dc1a387950e3602540aa8165093634c435289fc81a315542c84011813e01dc97b80111a9613ec01b83470f2a1c6c23a809480230e7c04f818b032612dc068801102e6349c0b289f4802312dc25c8baf118e12ec5cd850b00ee0ce43528c850c3600d427085e319f233b406b87c5002201141ac91271a75034625d84b717362ecc1cf850b0ac2027c03b85f10316064c25684fb006e0d1c3c587950f2243543dd871b0fb22fb467684d10a920fd406880d508ea27d4255808f02e619ec370809d03660b8c349861b105a178c5ec818088eb27141cf409fa5ee36246ca8d4109f600dc20883470f161eec8e38d9b0a160e6404f8d6119f6178c30d86a513860594695409f878a365497b8d890822366c01b84fb068e1e2c19d84b9097611d498a8bb1173a232c1f583ed013e4c2c6b2851906b21d0437f859900ea0e9c3bf854ca62b3654249849516a6270e0c581930b1e1a940b989c2a54b143c9374c3f88e612dc25d8b9b1b560e94602d30b1ae1271625b89c517662b1c250858f176d271625b849f09462b4c2c78bcc8f67028462e420f881e083c6308c4d180a319c4e2842d188a13ec01b83470f2a1d343d98c34938b31840c5819302e212dc62b8473138a30d427e92a5262a30fa952c03504424a9461d49c5896e27145698165246230fc3528ad883ab13f40ea4ced88e63582602c077081e13dc2a28ced18ae10b46228037068e1e2c3ca878f21aa1c6c4048c0506fd33b62a28bed18ff435440387598a8a49a2107c4371ba2103c21c8431086e31fc6768d8f0a964c646a5847317da1eac3d387590f82358467c9317056e083a98cc54b09f600dc1a3878b0f2a43543a68bed0f66327298bc5e3194b03741324c0580ee301263fc4310872103c0c58193096e32946428ca9193a324427d8037068e11cc3c587bb1ac231dc2f180dd04ca0b1c0b98c7f262b05944ed4ca5886e10e420784fd006a32946a74ddf8bc6377a3a7c015004a1d3a4d1c5d5134643aa4ffc47313e20d4c4ff47098f821c22989c42b25e94c463448bb6a61f101c8af801709b2431a986c42d25ed4c2e25c84bb25d94c2621792f4977b109c1a749fd896e27f45db849517794c1e25b84bb260b02142af838ca607178c13240a18972119a04fc09f01421bfa4c6c49313194c0625c84b725e54bfe25c84b709760d941b384df003a0e328bbc043086a042a4d1d1770c0124de49b89a3133612844cf49a3892a) (ReplayFast.packedGroup 6 0x3d7298ed31d15794c7e1488952a63b08f4545531b835a461298cd17f09894c561a9844aa62314ec511530f836a4612984c10f25ff2a4c14e8950a5e302a42d45115a15e44543c451858dde46143c452ef83764462975c23f15154ba653e823f11dd101e2038a98a5c34b8411f823d11e14b86540824711d9025e071840c8127193c2374001812e000404952db9526090c50a49839306131296acb3d021e0a744be52a584762a2294cc537021d48e691c8a22a4f70384131517995462a4417382e9152645e44de5279836e05ba932c119237d498602a8368a49b175c0668254a4930ec467f52418d122b8a91cc537144948be07e922d801a0252914c0cd11ad485e00e821a85b70b6c16e80810435480e0fc8f0aa3f316d454f49a38836268a380c5030e0147d601a92d4a3c306bc8f051e38d92485a86ec1af21b90eb62ab83ac905713b44154c0f89f2303a885c50322151a4e03a86928bf313fc2fc51d1806a4a62260c6dd098147360ff927aa397124c91646b587961ad28e3c3cf2405470602d91e2a3671b848fc51718356479a8b0c3d52381457e1f1918c83db49840f6513f806a0742893c03903a1312620a8c48a24700dc1a3510389ee442a87ac495247143a637d911899f7048c67d4cc78c6e331a871c50f25d141de174924c9e8f10ac93c4f37835247426eec335227d20460e188108fbf06fc3ef47898dde1e226d0c43124c920de05488369b37060c0c780c49b130dc41b98f369b03072c0e48305061a05141704d678a12107c6b34d7d80ea151c1064d6f807e042a6b4c63723e935960df86ff0e8607326adc1b9249109c631082709a8f130c90083a89a8301040324d3b852648aa698c6cf0d9217bc8514d2b80ba0d9a48ec18d030a05c248dc91d12360f2c1eb8ba69237247448d83c9124d349e2ab838c923b0f541e983c7123933fe291836880b301640cf4cfb83c60a1a67cc10b02e133960db80a7033d337e1b783731e8d33661b7837320ed335628d81de99a723bc54a83cf1539333e2f38264999712ec054819e998f48bc093842908c1330e3eb87be9983274c59a80f312e532ee17e912e996f16942794c918d920efa639c6c10d921a9a637c6f10ca5319e1ef8c638152314e0dd80c4865f06e41974c4d8352059a4ffc6e72451235e2eb8252880f1b9c0d791b324810046008818b0326101c46b930d183e37042b680ed02e215b46e88161097212dc25d8b9d071e27fc6c74c49819e318a46bc40711ae0042605c0cf019a33fa5f8c4b9096e2fbe2f0840c97b3014c0324a678bc618524e1c03921c60742203cbd90142300c5ec80a114ce321427e840701aa00e44e18d4b03a21d2c39180cf01fa05846aa4be5a4de2eba4fbd2eb13ed299e5ec80a103fe3212050c4330141101e5d784370141083e107856d17dd083e008820f080d145e23992db17d9083e5338ccf01aa334c1078be50866337c66a84f90baa2fc45f7838f072a331c66c85450a2d2fc6008837119952f960508cd294cf334c008811b080f0dbc66040d580220dbc20780d525ee299c6a584151aa9035606a803914ce103c25c84b717b233046af841b1a960d0c891840722be33e406384e117ca2f3c13481ff1af12f966af86c30da219549608d0e97b30dbc00840d594ce035464284231969035606a8a67081e004497b836f1a950356533840f08320352533cbc1081e13648af850f14cd2f06207834e94cf299c6f3841b1b89299e21084151b951e663cc874a938b10546e047b38c9e1eca4e1c42925ed00469858c8b002202c45ec81d50e961c642b688251aed004698589c31ad212ec1f2930b191613f44e18d690daa1b0c2e2839507222f646bb8d3b002200cc0ea841f1815270e36183c50daa172c2de84bb0f1b2d1c1e38b648bff14ec2ff4599883617fa28aca71078e299a107c5190a36144c4e2820f0a2a2f94661852f80821e32107c5190a362f04107840f084610642cc92f717e1083e4e285190a36270c10785990c9e146428d87b31385083e5e0803b0a5e083a5e0c5190a36270c4e28baf041e4c4c5e0803d17e2166420b852f898e133c2978531196d30fe93681d0987718341864c35807203ea4e2c5190a3627144e14bf1897212ec66791711add2f7610081d0938b2fc44e28bdd0072083a5eec20f0a3614645ee8201098e07443a58793186930e62078466986b131c36184b90da211b42338655081e10cc1a3851497e312e45f8843708cd2fc636184b90da24bf25f2c4b909760d925eec4b90976344c8b88cba97b312e425d92f0979f08140f4420f897212ec1074bc18c9e10dc8b04bb5a5de300a5d7c56d17c92e962ff87ff8ffe14f246bc36f1a9d1d4e5d78a0e8adb00445d2856d07260e4446b8c848d27059404a456d8ada2e9461a456d976a2e940088ca3260e31cc654856d0d2632122b6c54700ea13dc19a8037178232d46519313193a104489f87530f161e543c782b70f761c6c4049317012a15b463b849b1ac117e634485f897830cd420e8bf1220644fa5dacbb500212eee2ea85fe976b319c97f8d7d06de375c3498d5a975f2f3c24a8bd4974b00d400884b7097607543a58719174a154c1c88393071a235c03792e11a8d2e960ea8747101213f40089307174a30ec5d78c66974b4c1c11386d50d8617140ea8747101213f45da8bbb1749)) (q (ReplayFast.packedGroup 6 0x11ec5a4812f0892125456385830d4e48342f093fb0511500e360911125de1b9c0d7828b084a164c36793cb0fc21eb49e8859f0b46168454a8a7d26fe499459794031531501e443888909e5500e1a881271b464fc69f88460a7a34ba454f48dfa7a2237a888d11111dd4b269d088fca223444496453fd8b3e1b240a2921905ba072410d825927f944460878a9d12a223bca0192e90d820cb488c81a1153e168c0c28183084a50242d085a30b3e0b8c3678285049e21e4a0386e70d92164c54a8cd31522471c9e583770fc2123c3ba9111153550266699382a80f09649bf540587f6117aa01c951046e0a2c37382a5151e23bca00c11722c14ffe0c18330a7fb00a485153fb831a0422274c4e90b514c961b48da2a5d34ba49c0517da2fa460a974d29925d2491499253f9831a0b829fbc1b727eb02a41ef80c4956f08f455b5351a6a22a8a65bc54f0b212d265a48acf08f6272a5a4c4c1152d059e0e381cb050504be0d191830fca1f8c394873302ce04ba542c23d13752516542823d15651cd615292ee88f706bc9dc847b093e25140bf87348d6b169c65b46b3823202741a986b50752112c3d686b316912abe3678aaea7e7127c07984bf025b45f409652cd824e4b346d1537f90de21b427952cd8bda0a22557c465155d45fe9bf8a92955f0fec092c45f08b604941b4488386860cfc22d4881a59a2aba43cc1cb068617b42794845908a211c279487390e621d427948779102220c279444990ee21e4279411d8c4a047436486cf0f961da4224447b835e03cc8bf8944827b199409e847aa7e30fec23753ef879602748e453118a6e4c42999c1ff26654fb69dd8950907b43042304449889247b41f3824f0bdd20ee41e883b09e52a0e54183c7046a2ac29f5c57f23214e76230939d08b54fa603e821aa7cf2a345138235157d4f9656f83c7158941ce82c836f20e52a0e54183c7150d34ee08b8d3aa7c703cc4e64c4d8e6631329f0c0a3239304748e453df82321cb25b3cb670d2d4c6e14e931aa3930d4c31291c8a36711b48d9846ea7bb045c9ec53db82324f6637091bea7af0bac9aa4ff59fea0dbc7f653d5819e270a9e0c42708c5414617589c699b333641b89050a6a317dc54b4425a7824d4421285c6a7a70f1c54a5203878e286a212c42507c64d428d9c3f91b451ae60ff9202884b109447744c1835e13042fb86b92365109621292c8a7a3253c11d89548e0b1c1404a52c3a586190a212c42511dd4f3e15280e712054f36310925ca7971b9c2624425a6a210941e2857f0b8d10964a88a9d046e4d4436084250372446492182a5278b4e0c08744258b461094087857f279510964de84d50d821b3c9d682ab248619649e285f10c1e06142338aa3152e4eec79b84a124c210943f253cb952a1b042c986cf0c721b9c0739247238e2a3c3f28377054a33ec3e5911919fe4e5c0c28a99279335a4231846f084e0e7a9e3d17f097d4f1630593aca787049c1444135878e04d29e0c57f26a108de4778a15046e29f29dfc1ff1ebd4ef64ef80f316a14eee4de93b981e62a5a8b4d16909854ede1538654a76b2d949d9c0e716394ec6087921d16c94ebe02a83bca75b1b0436782ab0ca94eae47b823f150d4ea62de80e6a74f045c9c351c9a3920ea29d2c11727154e8e08c93970e171c2c09953a189420bac88a539f81da110a9cec12108154e6e76b836f1dc133e6012814319f13e967d2836f1f394e6666c905e99bf337c79c539782324b82138c11704e14e561278270a6c71b9c3b652e186a64b6e30f844a8edb06bc3b652a58dd6131255dd2e111f24a9455d4a89a6c64b6c55d823515114e4e4aa894f047a256a9c8c03d068d3096237803d081e30929c7c6b102512e0e1e48b82a71b46fc08b8b10a7171bbc8df5351a6a22a7a9bec0e5033d4d469be9350a713045c5474ac387920f4c56153878dd60f4c8df5351a6e22a4c0dd937109ae13542d483df26a14e1608b86eb237d4e0e0738a8ea6a34d449b85381a6fa2a4a9bfc28f151d4df611e8a7ca6f711bc1fc846ca6f308f4543537795020a744a7537582a2052420548238dce04cc4118642a6e7049c1435371a5d22a7a9b7c72922e14db61e988f6a6d700f40e84bd980822f62627cc4f0e854da66b79367803e019283dd06906de41ea9b2c3d307ae23da971c52125c54cfe13182dc8fa3039499f46e3834e0bac37147838fa21e0a9b1d2db14454d861e68a20a6bf00d43e392b4a6bb00d400087c7997a07420bdd0ef06fd04d637391e0826304d40bd813082cf05fc0b344258f8e118c1f38424a6b7108c6b548e991d2288c47c823715114d665a38913079e2d929abc1490c394d56374872ca6a7043c58e829712f94d4626b84d525e34bc4062472d835a1cb29a7c83105114d360288462a39706bc8e5534b82a20b829a4c05f03d52e165c283c7171d4d1e4c8911513412dd608c811716e94d1631084c0a68705440a3830aa683017422a836aa67f0b24132533d967a2d944be932f168d4cee1fc843aa67316d482e53378b6a424a99ad21f04354cce0fc8f0ca663193c288532d836a4cb2997c1ad265b0f1c8c2532b80a6014414453298dce23b60d784c491d323a411c824511d94c9e08b91bea64b28543a8c23914f9077e3a881dea64708bc50948e991d208fc50943b1876216a2990c5b50b7a) (q (ReplayFast.packedGroup 6 0x332c9a34b49971a4d5c08e899d036e4d1c5a48111108a0f149ca4b49a6ae04744ce81b700c62a0c5d586eb237e04445a45357a7ee26729a3c0631693089c1168b4922d54cb61088086a2d71b5c36a91c9277245aa5bdc14d26ad2d262748b910d9e089c2ac8211058e4e2410282af217e0a22584c6ed0645267608e8b910d9e043c5a492d516f64e645848967132224ec9a38935230a4cb424a83c5132e26746cd8af696132cf436486c122fe4c543c2872902624ef43e5931b078a2df458486a70c121ad499e5399a73204725bdd2d524062cf49f28b7b12cd4f9659e93550222045c4f48227045a0c1c16393c6a7330b8c1164b49971a043c9d682e30f964e645a453c7850a4eee1028288a77302048e453ad845a04729ccc3d326354e5690e87ca9aa3068c18b81390cc6188425a8d50a71316a42928206a70706bc411537f8d9e0a149a8c877040d4cde27284eb0b514c56374832296fb0cfc98a4b7b92764e844d34b718b6a40ea585c23d16151f2e3e58b3a93d32dc45be89e927422dea991c5e304c54c561a084e925ff02a41de52fb8dce1ba45c752e98b6a4052857d0af021d4b0e1fe845ea47716f499b4935836a06a40d78934a42f1b5c36a85cca407277c59e82eb16d947262ac821e965304ec09c8b2892d726944c9823d12d52e365c68972a2ff069c0d6893b047a24c2857c29d171b25f44c7c23d12c11126367844892cf26844b3898e8893118c22483430d6927be4f784951719259e11e8966a0db33ec415483d910620f27b5c8a3021e0a744264c4d844e08b417a821e93db263c0d189ec90b72ccc5978aea8a2311bc23686cf0892216c23184270a22428a5c8c1c9044d2d2629b8b3c961318446394aaf95f22cbc5a544e989c613a243bc6d70d921b54360887695532f4c9878b94954f41b41b7907c95072f4c5c8823d16111f2e5b2823d15e51ebe30f835307521ebc3d687cb0fc24bec98a4a818026005405748bf81ca0b2412f48898a76297a43dc081033d21de8ae81ee90e700ac277840a90d310f422285e10c29216e91d846c90a310cc1d0447b852e11ea422c1851ed520ee14e88888fe71e8441884628f13127c9e346b3892a04ec4144681852e2b9a2fbc051025111ee36e81a301e617dc4434449a7e2118a212c3c7168d0c4608b9394825f214414b88be823b2a74212812f27a21acc2d085a30b3e1b042c986cf023a196432a84650c0e183443d884510e621a4a0381af0dc245e208ec59327a216842d18a83025e1acc212844905160aa423d8aaf0c0e2a0437781b510762d2437781b5062212bc2c98a990c4a04743f987850fca1e2485784c50d024f9241dcaa714fe45e455446b3953a109409793d1150625442cf85a30b4220ec36786c10cb2119c42d844922fe1aca42dc6cf19f61e840938cff10f2118a41dc95108920a2c15486b39526168c9e99389271511262d085a30b3e1b042c986cf248a490c15593ad03421964224860708ca211441d887710e64724359887a88930aac360832d05c61b3c32c893d248606e40c28183275a49142338c4d0892216c43b4c4d8d9e18142f0830b08c6450490b836890b7211441d84f3189a216a541ca83153947261e38872950708dc3608a8325de29f450a823515252a0e11b93d10b422a0c0f485a3142a0f8c9e986b895074f442d1812f054e2a0c9e885a1239228548d886b8a3930f8c9e8487d8d4a186a43dc87d10f6428a434c86b10d2428a8bcc3c706a645e42624c4d893e03cc0d583d5097e4fcc3f1817f18992a0655883c7150145e69008b2ea22300841b44a839506480a55ac0a3078e4722540ca8115622ad49f08aa499b333649cc4f8b89c2139c2d4488982324f5a443c1170c424b0a097c951021e4444097887fa37a4f422e4c343067e368c43e44c182721c4223dc5a10b3e4dfa097ca9d025e4bfc8889323036e221c260812f25d22a7c43f8a930d921b042e4830522f24454249847b10da22222e4d2e9153e2a4c2cf81b70d9205147c5931b222a0f1424985c92432360423d88889f170b8c16f8a8f0b920f140734889836e4d42443d111264606dc26092e9153e3e2c43fc887111221fa7c5d2e9222204bc2609323153e06dc21286c90d821b3c5499383060a45e498d9115078a124c23d8fbb036e071c7c553838b3e06dc364814527fa0b8c6c0931b222a0f1424985c908f60b8412c90a282470a14141812303d54d4698d83c51f754c8e0978ac195462a4c9d089bc898304bc2608881055e185c9a88ac0a3fb053410d44c1a5d204bc54f85a3084a1b0497f91fd1546130417193fd22f12b06237901689831304559932d158147f69a8861700da4eec2378efe96931b243608b48825f2544097810e90ff0f8c7dd412f953a4ba454f812f0b464f4a097d3830d8244440dd833125d21094367873528060f1454f859f0b4217248d8812f10fe3e2c4378fbb818a366c8fe8171007e493a7c5c3c503960a247b5c195018921fe2d0859f0d921b049bf887f061618245a4c5830d4d21fe36486cf04b24fe4144447b86860d04243887e825f44440dd9403078a1b0439a842525d22a7c2d091b10b3e1724977833105c604bc898861708f611a49a88fbb1ed63e2c0f9932288f716842cf86cf024e0a2443c846f08bd04be36786c10d9210942cf85a1137a1b9c14581552772) (ReplayFast.packedGroup 6 0x47405b85ab0d92164c3678311013a471c1d4837706a2213c152832d22320bbc0c1818513d60a1418b8853849e20c483b8da3091e2c9c59490dc909f1b9c0d786cf10a6225444c93a322c22c5c088884f08c1214e9b787e486231f943b486c10b4616ac36488a5114e166c59282ef065a0cc4152818316260c4416e48338fe60f544f1810f0fe604740d880b7035e4f2c3f087ad0dce1b042d185930d9e2abc5a58af906a2027418b883305160a5c196911916420bbc0c28b31050a04e441890dd1b462d6a419c5a3169606bc9e587e50e521b9c0d786c10d9e2d249d19161054a2d6c088832d0f42118c17788308fe706c40ad810f122e238c05b811d02b6168c47f8909078e028c0d784a10b26214c1a886e7035e1b042c986cf279e45e4196911901ce243417781850fe6240a191c8311b4506c60ad80b70b460c8c39a815b016e168c191810f106625b40d889728f0f01340f041b191b608ec0d8893112ca1e1c1e787e91e6d20ce0ad80b70b460c8c08789a713a6164c0ad80b70b460474191810f126a269c5a084a10dce228c575809b16660f3c6a383511066227c2d18593118a35a4093884f8b0e1442419c0e716210c8e48888c3126a2384483884f0dde0c8c3c387e91066215426088e290ab4cbc490483391ce24ac48f8f36816f1b0408e80b71ab62152414c0ed24a11ace18086c90d82249a05bc15b023a1b0436780b710aa0a94196911905de0bf40d08185050a093c41486b3139a08fc4ef46b3821e1acc5b68b65165a22c445a859b09811ace11f8af910461acc574482991c6043c482891712221ace83b877b09831b7441940b782b6047405b885505de0bf4359810f1202130458e823f15cd13062608117062a277c57a8b2d16da026c09c86dd16ca128441444c190460f6426046b3a532244a260c1b327961f842578985163a277c57a8b2d062a045c04d84c0816f25ac411896b12d20a2c5ca86c106620684087815b0d92265c48083d9016e1b9c3594997932e24024b5c10f02b625aa4b6c96d0476265239ac7351675109637484249603027404d8b009d13056c4884dff904624425cac2af12d12e36803863f21292df645388a50b362c925a4cb2122e22602586c9cf279a27424d3c8db134d2aa658893cd164527ae4e6888f1116474c57449e9892627aa4d3c23b139a4e8457c49a5836608ec8c28ae905ce2be24d0c1b5098926760da9185122e0b9c48246b3895e2bd458e935913be0c5c08b81330d661c9c5af8711070648da4cbd3b3130b08fc9d48ae692d714dc489458b8b1613ca4b4c20700a621da348c8050d21249e2c786ac92330bf42c791329203258411f897c91b70a7411d896091b303a420548c596762bac59b8b330dce06cc8bc47af81460f1c37387ae9187043c483829d11c121563c0815b0eb9214e3708d46909f245c17588e2836308ec0d8931512620bac4b6482395e608fc5b2475d8eba23fa3c0d2710ecf091c11f8aea8ebb244c11e89068e631cc43b382470eb91cc639889268ecf2e3c11d8b068ebb08fc57f473584762bca398c901047a246233fc0df08750f2e1e58b448a930f1c48444e992260f545b24291825e0a44427415b82b604742c384e88a673a2401a8dfe89d346440ad44258dba2e4a15fd1071fed08c6462828f1185056e08e86c102b608c46ad8b8c8463056c4ce811d0d8208c439a896712d614dc96a8991057e24ea118c15b133a153c05881f1023a164c11885a90a26109494c893b134a21544b48853130a26844cb83170c4212bc37381a901460f1c26285330fca1f8440f87ad0fe2190c1d385d30a921d043ae82bf04991096360828b25de4512118c15b046225f215fd3a10b1e269a118c15b18ce14dc4b5415b933a153c08e86c12532056c6ad92d504620afc49e842525f613a40db806300c21b5c36a86cf050a4e240548ccb24362d240a1882b04c910960db86d717a6236c5ca90e50dde4d1c8b542bf84624a64360811d02b6356c96a82bf25f61094274d3470f95109610286c11ab6018c03084e904460b8c9fb933c857f08143608d5b036e018c03086d711b22f4c46d8b9521ca1bbc9a384e91996088c5d582e3155108c6360811d02b6356c03082af26a1056e94c86d70d82043c0ad81bb25de1cd41458b650dce4d1c9d983c51b36332c212415b933a04742c7929925aa043c4ce8061023a164c367920302b62cf49aa917f0f9604440bf931b078a2df42c6933d04624eec9bf4231967a4c543c087750396093c35a8259060e088c10482bf1659056e97d89e9022e056c5c78a0927ae2f520adc1170c420c5425781af2456208c39387290ece1fc43f28273230619fc5cb8a0f161a4d54118815b0e612d9e2508b66a2d7332c9c444e9839206dc36b86cf051245ac0a28623199613a29a3c111108a0f148df4b498dae1b54070937c933b1b044ce87351692354694c897c969306ec08e86c122560bbc113916b108a0f1408892ef05164ec408e86c122560bbc11381bb22d621141e2811125de0a2c65d8d5b0b26043c372921d18ce2a0e4ee8af316d22d1458d8d51165526765c6811d133a06dc54193f7268d2a0e5a492d5022221141e2939515064e2c5ca4b49823a26740db8b910b262d247b590e526ae2e348a28127215e06dc08786e50f962bac59b81af22f24fd459953578dae))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc5c74d1f82c22eac68eccc3094d2e3e5c18c6900822ea46f584b5095e2e3a63ac40f096212bc3ec8de517df05842534bab896212cc06783f0975312d425884af0a1a431c6168393081e37946cf816100ee129c5d3c37b172f43543e94b839706367c5cb8713185a01dc65980bd006a02425cbc4b5096243541bd807718592e5606f802e97072e545c18b970706376c25a84af1bd616cc5d383c508de1bdc1b885c3120235fa5cbcb831bd612c425783c50b66171c5e44b9586e6357421a8dda971f16e45c2c0bd07b52e0e1b983931ab9094e2ed825296fb1bd41964b73882235aa5adc54506fd2cfe2848d7288974a9459f844a96971bac2614b498c0a182c35a4b31863a18b436c482f8aea20ba592c05f16492cbe3158654965342ac0f74b279ca20dbc72b4b258a560da2589c5e704c117a628392728bcb17a42f286d8961b104c79d4b07882e3d8a582c5df0bba1b62580c20500d52bfe33682e09567347c68e819e955f16142e3458b8c52189c27945798af2162a554c6f722e6189c3028654954318ac232865295074a2c86f8db294d7046496d4a698df24bba530c1ab0265293637886a6949315ac58f8000946718146374a2b8c5611824ffc553071927b629386d88f030e7425583988ebb1e043ae49eb8a6e290a4ecc44517de10f24eaccbd19a11866270861893a3142c63a859091e723cc5598247159526ce27291109357135426f8590934f16549f749a585f644aa4cec6c90d7a17124cbc1271ad2439c49c934e81ff1bdc2e540f981fe000c07c4985935626dc11e89b093073b4c1b78ede924f0cfc49347f38fe629ac2498a6892df1bac3708b9690ab2f245ea849b14111fce24f88548eff1fcc3bf496d946608f4530496b81c2470242fc55910bd109637384248c5f18bca0249698c6e4b324b2c59d165d251e281913e928318dc9b949398a564d22235c41b08d51d8e08b8762926b01549a64931908a0a1a495c46308d9249e29184f2825b06bc0964921802e007c034491f81020b4c0728152921b0064010806892130dcc811490180aa33fa473cf591f0239947da84fd03ea4d7a46dd3872716297a419c3731065236629183b524c1213e029884e918b12943c7c7d70f1d217642e8a2290672dcc0fa8832914f058407e800d011d22964a38aa114b1225611a82431609224e29281e88fe71fcc11a8243160d1dfe3bf8a5c910f252c4a3823d128122065248a2b047a293242fc5250b511e260d480f30f1121769b08a1a8763148c1d8485b8a2a0f241e98a6490b301ec9544855892226ca429cf631d16106c7b6484f8a4a07aa425c459091d21262ea860090673cec73f841b1e851fce5c7823915fd1dfe538823d14611dee6d1846c8edb0ed488d47698bda23620d8c50303a1069e0d381b08e7f22044aa4735a4024772359c881263e257232fc46f0beb4f0423645939fea0dcc1b88fe88a930a5c44341b1926a27b2097c12f0361144677b84171db111065c283d317050a4627e935e825f0a4414e812e87970e0c1de43a9a2ce47f48ac41a7926a06b40d38938874f11bc1fe846c858303a4220424f9e6e1dec5b0423197562ea45e941b1846221620adc50b14cd02de373898313fd01e608e80b70b0e047403c86b3023a01e43608d5b02b606c40ad811d00f21b046ad873502b60f54087815b03564f2c3f087ad0dce12bc1d3811d016e01e45c886c11ab6168c2c986cf049e0b045a088c51552216c09383510a2211821d3c15b023a01e43608d5b0e6a056c1ea810f02b60b041d3415b82b61b0408e80791ab6241c0ad891102b602dc2d1854902b61b0408e80791ab6230c160899c874f0a744d242c180f2047417a93ac84e30bf4116424f912208ec45141b192c208ec4b94079816e01e408e85850362056c08e822721e247220d8c11d016e01e42c282f7275904fe2c38b9081a70724111407980f225ec03c80b70b46034c1e5807913ba02dc0d8807901a6168c5808b69021e06ac360811d0b261b3c09f828b052e0cb488c8b4515e62c6c17182ef030a12d418b824e827f02dc0d8807901a62da42d18b01021e06ac08e8b45096a1b7436085930d9e2bcc18b813f054a0cb488c82e305de0614127cb2b050a04e4331824f10620b043bc877f03020ea408c83511b462d5209fcaf3062e12d436486c10b262c6c08b8a8305de0cc40c182dd049e05dc138876b0efe06041d3813b06ee123c5ae40d39d1201e60d880b7023a01e4069898107aa168c2d5813f12650c46177822c827f3cdc3f2876909421b840d986c10d92164c36789751092212c2cd809d1a8e25c41a882ef065a0cc414582a5030606144b782dd049e05dc8f6846312f1034e0ad88e080f306c43f9810f10660f5408e80b70b460c440d793cb0fc21eb437384af0b2627344ea83170136471c1d4835101a6273c14b807881a71b042c986cf054a0cb488c82ef030a2744142925d1062187c6d189d880f3217c42e81af27961f9440f87690fc21b9c25789cf161a188408b876d04e20adc3f886430e22146c2eb80d30cc2197c2fa8079027e1cfa188c1af27961f843d687750dce1b0408e80b70b4616ac36485930d9e0c441458297065a44641778183030a27ac18b809b16fa471c1d4837706720d4442788530509213e449859b161d0c460d793cb0fc21eb43ba86e70d82) (ReplayFast.packedGroup 6 0xe2e33784f307161232247c307070622ea1dcc1510cee0b721dacc89076a066c05483b9091e003c25884ad095e0f1446a88d3124a2f2c31583d71792168c58286d90b86142c2a884f306ba20841c983ba891f12c425783b9076a02a4492840f001e0f141eb8bc90b46123c28585c2891f066c256800f096212bc054892507ae2f242d18b050c7215bc30943b987720ed40c78af7033612b40078b05081e123c309846f1921123e1dc83c507060eec1ae833f076a066c256800f160a103c31586d90ce635b41cc43b9876a0654207800f0d9e169c2d283b908c60d0c2f08d6d10410ed63da83c51b9e1ed42478e89089a0ed41e28b849d130f141e54d6d8a1e431c00c84f29a3b169c1ae83c090430dcc410448f801e12c425983c5091e347474485cf0bc617846b683b51b1a36fc68180d707ee1efc3d28b8f18393a2636785a5081e003c9ce87b70a1e431c00c89269a3b103c00784ad078a0efc1e0884b06ba1edc1a0850f218e006468e45318682142c298448f878a123c6e7484b960a17842ee819708bd123e744800f078a123c2f086cf110616942d3884b09e53a260078c918a1e1eda247c6cf1ada117c1da848e90971b241e28c91031a0e0c42583bc99230064367840f078a11841da90c70731052e0a5802e891f06340ca8c91091d373e1c183be876f063c1db848e9adb117422d81950d9e0f0268ec38509e532861dd83bd0d9e326e0ca8462991312cc2578b5497830eec1de86c923112e1624384890d9246625c1c4b5095e2d1245dc151117519be337867309e5202e2d183be8fb7141c209868d10911f1605483c08f6b12c42578b5c8e7b12c425984af178517fe25a84b3095e0e0c5d04567895e159c2588b5c8acf12d425783831689003e3da87c50bfe2e0c27c800f0ace109c6e18f3b194d159e39e87c4801f003c5e08b8309f217fc2d986891cae1f643ed880b1032159c26886008fab01048ea47c58f8a1ed45c185ff06e616cc27c8d5319861a246a48edf191234fa3e2c7b5170617fc1b9800f06e234e46ba8cc319360d3a3dacc1d170617fc1b98d4d0b66003c25a84af069e103c6e78e570faa1ed45c245ff8bfe1f141b98c0118b734fc5c78ca10f5520861b88d388f8b0dcc5c185ff1042316c60083711a7232246a48bdb0f8a32863a681d51905322625884b3095e113497683831785316e1b98d530842104c6218d4906e234e462acf4709c24a4a5cdc41d1b9d231e01f91d4904317fc3dbc3731a9917fe0078b83096212bc2ff83930f6e30746e78d8d171e1e9c3e087d9069e103c2538bdb02c236fc2178c5a8f6f003c5e0800f17060d3c25884af086a109c3db87bf17b6305c6e18d8718aa2e3c3e1c1610f4e1ef63ec84a68f6f12d425884af0f4a1f5c3db8c21181a2f8c253837b0702058c0378bf317fa088490847b78fae1e9425884af171e364c5f78c4a8bff2e0c25884af1baa17fc6138de10e7a10d42138c651b8e058468e8bda8e7b003c1a745ff801e2f02298c55309e513d63e1881888d7305c7448c0709c23ed21c0c4b5096201ec2a58380836316ac29e400f970613543de850d001e0dc46bd8dd52526371c2868cad09ea0d240d88de0869b2e3c5cd87aa8363175425884af08262f6c3e287bf0f761d343eb8815094e17fc0aa806d18c9003e27a84b109660dc42d98821191217541a68cc30692003c6478d631b1a0154606803508d61edc62587c1118e0fdc0f88065018e02c4083815526b9003e2ea833b096212cc2a28c750f561e9c3aa874d0f820fdc00780030e7a14c40d88ca6991313546448d6d19423e027dad29318393e066c692931ac53b7e2a28c750f52159a6b6cd87194331d486a880722152e5e63a8b971cad20861b88edf1041326e2138d6c9043135464484d909ea0d241a68820991332246509293193520862d98fe924c20e0c41085d725223e047da8dbf0ed2340a7f4cc07256235d2410c5b300aa4a447c08fb5183a36fc01a91650f6e316c3fb88209f6b1a2402a85b3096212bc2268c17006a15ac3db880f0fb21d3425487df02aa01b462a4f819b8611346e74edf8b660dc426e84db09ea135425884b30baa0d346618c21194e35d401a805524c21edc1c387c11dbe00ba79dc40f0baa2f6c3e287bb0e9a205466185ff1b9e10d462f45ff807217fa77bc6f70b853b7e06383f68f7b1ef45c14b8f896a12c45c74e89982e2f8c6038f471839395e25884af1cad2f6e25884b30baa0fba3dec37309aa12c425983711a72353402a9291089a35242ea87bd00d601940f88031007e310c641841b07de4a8c0e647bd86e234e46a684d5252211346a485d524c201549a084b5095e02c40548bdb0b7a3a243de87b507b53a2625884b307ee0fbc06380cf081e488462145ff8bfe07325edc5d517b6137426d84b1095a12cc0aa81b7033e2d64018803f1886106c1f792bb21d5330e25884b30baa104c7448cc307dd3a2625884af0d12104c2524d47896212cc20b85d51a8e205a72bc689094935ce01e8be89a8f44e41f74c75896a12c42a2837898d308048934ba983aa30b25c7c07706f52e0e5c183731ab92e0e6168b8318d201045d48deb00662e3c86384d509ea32cc1b885b31afe376c02a9291089a37243db87c1175610546f247b7896a12bc3a487b703a20f6c0f880b100cd2e3e5c18c6918ea)) (q (ReplayFast.packedGroup 6 0x4f0a33ec3ab1a55147e1d58b248a3b1c8c07c416982720ba40b4435f8b460d7c1e0432386461e821e8c4d709ce186a19ac015236d05be14791e6821b16d4852409fa2761852046cc1b011a374c64f803502de001c18d81f3128e1d0c3a590d30e32077467592ad251a362a046cc9f013e076c0868d33063606240c88319011a1a941838a4502e102360868d330e7233ac0b7809f03b61b5c0cd8dd90a0e0cd45798393072a306c1df8da900ea02341e78aec866b043469987391b0505be0868d3306360c640aa8307060605bc2c78dd282df306c64f850306320c6c0868d3302aa0c1c0b7867b234107761178d7c82df0c6c2a3854519d64ab46c5410d83120644171810d02de077417186cd0d8a1ab42c78ce683bb043462c82e3063606240c8831919ae306a086cc9f1b9a027c0ed810d0872143c17186cd0312064419a861b03ba17843478dbd0916374c1c98c1b02e6362c0b2847313b50cd617186cd0d8a06240c886ad0b1e05cc67341dd8c362d4c5b485e10922122c5b1410d813e076c02182e3031206440ee8dbd01be10bc0b9810c83bb376418e80070d9a1b146e6850705c61a343ed86ab16422be440d81d90e9a073a04fcc1b013e374c19a873919d607743528c9f007a001c18d8319060e05544ea8b3e866b34cc60d8dcd193e077401e85090d9a06443878b731ace1d2c6de8c590e323684349848d255e33aa0eec1dd1bb10ae620e912283bb327c6b5841d1b99027e18d831d013e37640ee92671a0107760ee8ceb0a02306c01b8c9f0572055466887190e961c3a15cc1dd19d6306c64f82b91a66151c280831b0632468433d830685730ae4869874323010c3e8e681d083bb0c6c9568561068a0e7a04fc501066a001c0e08bdf06360c3c6b684171b7a4a1468085d7193e00f40ee8ceb255a362c60d854500ee0f448c091a10e861d2c33e868321aa1d0438c8db30a42147c28e8091013a027a0eecc9f007a35b420b8dbd250a34042eb8501066a001c0e085470e1e1d0c86987610e82077446b800d045e08320eec00703ba35f460d4d6d983637743ca874d2302327a6abc2fd066135560088b049a7b12e48ef4c6d836e31b269bc24f078a0312691c3f924a5341e358810a99ef141c3874cf18a12448a5cac03f1729338e3188cbd856a0a1a654c6fb0659320617e8b7c98c31bec9774c418d3a1b6261fc8930b9521ee26a84e10c3515be37c856e842f085c03e887a87a3140c1e84c238ed2368a129c0d704a52ffe27e81ce97c340841b8901e97034e3c0cf473f873227fc1d044c189821cfa441c88308be067c06f924e8eef11640cf408d806a1c3c65e808c8ed73fbc80684191d6d0f4601a83d08e9f1bdc15486588d670c7408f937d049318b414241db8d6609240ed82268d6732045ff86b306364ab469e81db1aae1c262a285b505c91ace00381f319010b962818267128d092618d81db1aae1dac53e82e5046a08f412442e583b6355c2da831903b6355c3b5800714fa0c7455281d90636092610c853f0e0232020edc1db24fe1daa0edc709063609243598555043e2ffc6408035004a001c0f981cd0e861d2c38c82e519ee076c3a7877693cb009400a81048eef320401a831b0d664ab49468d3c83b70c6c35992ad1a7a01dc19c82e3000e07040c4831d063231047bf815f019a023437f823b03b62792124cc810e120c6c3bb8ce3255a155469e821f17fe01dc12442e586360c7412f424997fe0c6c574800703e600d40e68249016243c2124c7470ebe1d2c38c824905ca02323bbc2e30412088a384cd230eee2ffc640803503aa1d2c38c858f17fe4b4418d83190e120c1a3bbcd230e721dae3598a7c8e73088493f46b3800e08bc67144c1863e1aca256c6b11add09ce77e90690832427a0e1c59d27c10356062891a8097070c03a86fe809332a40ff8c23187e35540248d950726378c4a3874710124c1c67885470a060e3c2b485b91b61012661f8d550092141c6f391f71ba101266118077261635dc19b8035037e07443a5856d1ada1c3402680d518c2379c744803503a21d243fb874b0e461d0c3dd90d300ee0cdc0df8be1095a12ec6b6870d23a2438407e86010bd2013402580491a6e068c0ab87110e7206043f087770ed613041398d791a0e41dc980913d1b8a33c41f982c706b22e02630c74b261635dc19b856d1ada1c340268010987f308c01a850903a21d2c3c98347081e30fc6f392f71b8a10642b64c3f8846105c6e88c6126263712424c507187e21226b6c0cf019a35b2744c5d70baa35b668393011b891b5636a86c3192317141ca85ca991318346374c4f819e106c61ec5d507e9131e2638ea9082e3a9a263c42308323f620efc075187a132426381df041930f60e88c3d0e861334869820c987b313c0e84bc18df617125c2c4a1035243da472c62b08b52356307860709e5053e85185ca8297053c0a5400f801e2e0a466c78f094d208669a8d25083e30f23dbc66f0a6212323daca0907ae2392339c6f70de6184a007c7b5001e0f148d643b783760caa1dac3bb076e0efa007c7b510420ed400784af078a0e0c5c28bc1068617841fc835d089a23343db91a50ce619bc6b6850b072d1ede00785a51ada1eda410c3b5095e12cc5d884b1095e12cc5e18383096212bc2598bc3001e0f145c28429085a1eda2b7c2a7065d) (ReplayFast.packedGroup 6 0xa548618d8a826f047418c81bb130a04dc29384c2930b0b24496811d178248e2496c2c9023a24b44c28bc1132e08e429d8a8a932f14ec5704985a3222a22496c2c91272121408e892d056925b69f584f29293149c31b9290925b0c6409b852719a24a4209bc1bb261624b409b84d5098524b60dd84df09874fd49304137898604dc2c844c38dea310489740a38592028c261853b15b9130e0518a20826f0f8c8e140a380aa248490f82c912720d44579892d1102130c9768369056a13844a08295062e29cc52e894914ca292c37481ad096a028c2ce8621022e04cc396872705c61c443f892cf026e197499f44c38efe29cc52e894907c20a740d6919d155e130c4da8a7514da0bac15a93551282045c525492d859224e44968c6714e62484985805525da33fc29b8a71114b1bec45292ee925b24e41648af300aa248498584850472319c9768cff114a14ec5e948a586321bec89282ef0562333c3414881859224e43d8c2b5090905360a6932c8e77416484a84231dd9112e4b68a7685af4f9c14a8d8b05ae0db629d8abc85af08d416ac9bb27422a1a0bcc17916750b263bb844b05aa030c02a9249078a4c2c1a8836d114a0a2c16483190df20ccc19886d905ae19741ef8881144225245188a4b14ca0bbc4d28317022e12d44b280a314a226d43d8813903461cea440c88105c632ec4d282270ac224b446d8a46925b24b44d78117270e26da46dc4a1035243ea440ca23127e4e9c50b42c9914a0db449082c908960b5402a9249078a24e498583df0efe4bb41b484e11b791cae03b872b22450b26225877705aa030406183c512724c2c443877f0ca21b1436d8a89051646fc0888119022e067c5178881132e1a0c16982c9044522961b6844b05aa0f1449c835114d222949768941110e220408b877f035e3712452c3df05a9225637886550cb21834233483387be4bb216bd21f0eee112c16a80c10186015492483c526161b642ae8535043e0cc416b8887033e044446d877e8eef149c31592908a6b1574167821e86db24e402a8485106614d41b68aec890b080c4ea436d88960b5406080c300aa492498583ab06da4bb41b484df00d2487c01f838d072212141168227066a4abc166877724a5121654483190df20cc436c90f90cd61214861830a906700c40344535927215e429a8b728af301549124535888201dc02a80b101221c6c3ca81f903fe13ec1a3933322a6193c73b84231e21145629a912288970f8c16a444183f207fc70342d59b0611040548c53088202a402a851522a601a449080410896193c16a846506d6148c1df84e1070647ca16ac5150896193c02a80690082454c49c8467089a20cc220851500aa119c1ae86490ca20a2c05480c503122a248ce877f00d22434490893926162614156868305aa16942bc8a350dc24e84452457980822a242bc82590b1e0cd22bcc33f0af24cc449342d58db2179c16a444b8882467402a81a70efe01a402085151272225422584651459112e443893900aa0d441b58a2f0a4e046449888810c4a290c1e9844a945b24e402a806900822254220919d034e1dfc28a8467128228b244ac6b906e62dca419c6b910662252516c887110226145218117270e0f4c14793f314b1110602a851512724c2c1a8836d25da0da467f84e11b621b6c32886f912621dfc22086b9110e22040d78117098a236c3f0828f0f5a28b44b28a569b6324846d8877f08821ae444381af1b7a24c444081171b8b236c1478a43145a295c952920112c936f64438a890516236c08b888116620b56156868304ca0b5416582229b6306ec9778333051636c435c878d8b7a1e326d8c85b1482290c4a19385146d145698580551b06145418c86f9037601a490f83310082366c4228ccb06da4bb41b48cff0ca6135427086d90d36186c905873e9b071bdc2e585a31201145602a89390efe18e428a8db11b051456034803f00821dfc05885151b630f4c9998a429607298c51d451595121ae444388e71cca41647ac8eed044213ec9ae80f301de474481b44418efe0f1c22083d3160608d428a4a63948608f45144a35946a29e411e8a628aa3153c2a886d89b53045c14b922a9b2b142c5dfc5e10c352ee62c6857b09e52e1e9de897c93f327e45c38bb927422efa4d8c6f10cb1229645289b09b17288450c89a92742289a6c1d0931eb239948e681d49aef135c95e4d6d81d2439a699cb1d12fa0a3c59e4d018c564b0a675c6cf0d821962673c4fd09f613dc7a04cd78c0a182c2794cd585f6451a5b8c5bd2671296e2de8b70945f29bc517823d14b5334631b82b086db149c315836c841b08bc2a38cd500120832395c0370e55327e0fc81ff1e1d3166404856a95fb18ac22f4895912a2bf411c8b8698371bdc0a74bdf806e02f495a4b7383fe07e47834aed83fe07e47844a6b8bae09524eac1ff03f23c12444c6bf0d9e172a3f5c5bd1eb11c2e41887a0898704643858a6a88fb02a42d183e1077d11e60d4849509850fa646a8aa082ff08e45754179815212ec5a088a3113e0ddc1c183871672198424988890fca1f8439487cf08f21fac8d3847d13a605fc0bc8137164606dc18d921b215a485459a83e9166e048409389730c3a2c440998293147522261c18b391682124c3709183035e25ca3edc1b327951ce629b88888d2704742e246838c6e))) (q (q (ReplayFast.packedGroup 6 0x61c88c483995fe0c0a3edc1a320ee12843bc87e9025d1dbe155806a8b93095c170459d889a1d5a278c465145513b6322864b0db1138e2df85c11609136e36786c10ca50d5e314852c80cf010403343438932128c24f8bcc867f0ba45a0433d9c8640e40b08ec480532d4c17589d68037229400d81f11459006e014801b1146491443342ff88c6119a00dc01b047a2242099c6eb1179006e00d886e805b047407f40238556320200dc8b7236a0f144578a2d00522134011801b00ca49144518133005a1bbc99388988527167455a4133805204cc1548a2c826722dc1498023003604cc45c8064826717244238119035a21ac016833d067e04cc39387ad114a20dc43a859306a60f144b242938052228c011801b145a4914032412387860f92016c84d114a0bfc145802909da00b42718265052618b41a188a3248a048a1a1c293067e0d0c6d188a5035a22bc3778891047a136a149c8a500520a4c922835689b70cfc45b88af1156224441b8a5d11510d5e1ab88a28527219c149889888931dbc3a243ed8d921aaa17fc2ff051e226417f83ed108626d4454833f0686368c45581ad112222bc3778a5c87db0bfc11d889086af0a3c44c42ff851600a445186f905fe0cb21a0c62d050d0bfe45182ef10dd04be3709182820f045c14b918f22e100a6014846f020d02de1ab83ed215100a6087889b00520cf41a08583073d00a619f8343016e226c1a0812f194200a2097c33f068602dc6d188af0dce226c016833d00360f1409788a30dea215c1f2844909b613c43f2881f12da17c422187db0d560bfc08247db867e0d041a186c70d9226ea278d3290fb620e226dc6f505164462224c4f109b60cfc1a08185030e11241e14857918204be1e2833f068602dc6d188af063e04bc42b48c1913613b4016833d00360d041a188a30dea06ec1989131020a110c89b839e90af0cfc1a18da30dce0cf44d087e5103e25b42f8844301da230429b8856918306d419f83431b461b9c98c8117118125b63218621118122f60d79318816f02dc455439788da10ea05bc0b7003600b4082844708da0e5a456c6f525dd0e5e19e8343087902de44d884d115a02dc1e288af117a210c1ec8397116d22f61e2833f06824bfc01440b7915e046419e83430dce06bc05b93190be24e7a456c28b12da3daa1cbc33d0682160c1cb489b917a043c083833f06862134448889b052e1dec44c489b909a043c457846d095e28c436e8a43067e0d041a18da31132045c8b0884314ca29b43f8925d0cc2226c45d88ac94db0cfc2cb859d116e20dc4544a658e4e36a2518c33f0686187c3108a3094c70a7c0874a5d8b3a45e24dac33f068226d252cc2e922dd230629b88c08d231a443f14a578dea355a528c35312c9292e116822705de087a521c317112128d60c986d8946322646d188aa83ef07f40fb8f0c945f14249b54255856e0952141c62d0505288e32b810e925b0dbc81448d186e641ca464c36f1e95218625984b107ed1fce0df85030a8a48fc38741078046006c08380648ce7142462341078fe60cf41a083430162041c79e8f531ec2458c70a803700ee0244389871b21aa1e545119122820f02c43f9802d00460cf400d8341068601a40f8810720a641842398a2f0ce610f408281551ca24d7400084c90e2643545f64673919224b4339886111a128be1a1833d20c200b400d840f082a042c76b41078036008c03481f1016200b41a18509007a07443a58793068e103c208841f1dea041c0aa935d1cd91fce016833d00360d047b39067210e142401e88a5016239cc03b80910e361e541a3840f02161fca261c6f92255112e261844a945b008c00d8068944713245f68f6683bf00d40ef47878df20cb23a7c62d0e9d1486290878694273a5c8358eff083242824eac6550d8e1aa2014c92d00520cf439f49bb99360f0a4dac3df25fd26be23390b508c5265e0dc9242930b0bf48eb496d83720bfc8ab48cf8b363cda431c6f505e64ffc8ac486190c2128c25088ce90c3218424e88628d2f0ba434b492d86820d0c95048a58046006c0324881a13a419c20b90a68fe70cf41a1909d20ce106477d47398b460eea339c14723e10426981883101ca0422199c2a70c5a0a140c283328a2b1354270918689870bac664444b99b633221f0c3dd16490ece1ee85c6866b19ac644840a85af0f7c59242c983760cca051c0a300d50a562f2840a826f0ecc54040a38146319c09b80a300aa01a4020803112420b24058893926164bb41b48cff09be229414a82d708822dcc3c686b907222bb403b80910e361e5428a840f08de4cca16bd29914850a5611682ef0669028e05181370b0e0b24440844b14c61ce2051c0a3059204dc440805500d2010411682e3052a0b5c443844b07c20f141d043e1a6361ce216bc3e10b8d0a5602a8069044e487c116853526160da467f84df0a4e0cd418d82f70db2464437e413781460d4408e892d026e2a2449f81af052a171c2e283c507c21b6c26287e10f5a284c4b28a1a852b0a5449c82c9026e2a24496811d014601540348041007e2434490833f015211f41f0915f0aa621142e581b70de6130c16b8ce312d9130e37984d509c2347423690bd081a276433987f3143a3a5c853429592720b2409b8a89125a0154034803f25da0f8c544811d1b36172c37982b51282) (ReplayFast.packedGroup 6 0x354368819901f600440eb82870a3a07d427e80a1081e449c870874b018e1c8c5f88c0b0bc627c207dc51d041e080407d86d101aa1b0c32a84fd0142103c62392c11abd083e07d851d09fa0354050840f1a1e348401e93910f2a1d3467b40fb8a3a03545808baf041e34845fd80fb0e421d243ef420f96022ebc050851d09fa103c10089bb0e961c8c07c8161041e30ba580c0a10da203543618655086a20664fd810e8c0310cc97e456d8642274a07dc0d50142103c25c84b702c200cc07b80fb019e317467a451d96020354050840f18f632145a68cb50c022fac2b68161181e147440c4b4da3ee328a580d30b15670dbc64540fb8142103c06680fa941f4c2c6894a09814210f49808d0493fb035405086c30da24afc32a49f381aa028436184b90da21954236843e8a2f43543dd851693b7355c250849313b527c661a80c704c6302a4e2c22d044e084c18347b39946028421c8812833b03540c9819d0332062c559452f807e041206ac0d50142062c0c984b7097608142978053160220b490f8069175e1cfc88b83e3176a05844ef85391359035606a87b31945035606a80a1002207d44e28433261a37044f88dab072a0e3c6eb8c1f1b1e15144a390ef17d927c61b88c048f671ecc06a49c581aa00440fa84b91026193c236481389fa02842078c471a9d1fee2aa86a50442164236aca9b153a124c55146cb96b6003461e46018baa175c36a8c9c88eb180426887fa841f0284076803903a21d243fb820f084e307a107c0a1081e12e421f92d3183103566d7820f014211d406a81f90d9632145f5856d01da204c22186d5a60231da365c6cb138a300a365c0a1081e4e443ca874d03aa2ed21a9c1f5188d035636a8daf0316064c0fc83530ada05840768171138a06740c584bb0d960e5406a8c968d971b2c36186a7195e16d43448a0e86a71b2c36184b9097627c41ca86a7185216d4344930b178e2eb41a98c0893e306740c584bb01aa304a4e2c0a1081e15b401a816103aa1d2c4e18719245911d66d784bb196a07fc23a8d5f0daa30bc2b6816126ba02c405e83e51b7511d6050840f27221e543a681d5185d046e27d803b068d02865a6811b08ea143c050841517c911d623a80a182364bdc5b180a11a96107c0368c568143046c97b850f014249bc62b40a182364bdc05089c482371b0c36589f102361a9a4f8cb6313e231144fe49f1896e0d0c4f88491092e28324f8c4b70686281c24e8a0082372d8c25b8b4d023631ac4f889f314120d0c24f85831791282625b83c7140127ce2488497093228342c18a0893e327cc24c84b7097627c424f8ba298d72d3408d84b7097631ac24c849f07922e8a635cb4d02362d8c1e489f3896e12ec4f9849113e1046e6e28da725ea31ac210811a98d731ac6dd841f1b79371620984111b7636f61ca8d5e9b4f372c6d3841d072a352a5a6cb63096e2d3c5a6849513ad346e86a928e98bb4bcc68d4c45969e12dc2498b4c823731746358413083a315c08d8c4496c72d8c6de8dc506022a726e2cdcd1b8a125c5b18b689b8b37145b1cdcd1b7a12dc24e849116c60c0454d4dcd896e2d346e68b531b7a0c0454b4dcd89262d3a563cacf09262b1a56cc49d09222b626e2c4b716b936f60c5819302e536e66c784731b8136d608c88bc9b63355c5b44daf89f213f465a4da5822e219a6c4c6e122c136162b9857f09e5360e2bb85890b153606103806a8833033c20c83f29aaf277424d8b5c90db034c43682fb113d355634182ae8277126c09d487d8a1621f26a2c1472185016602e80589a632dac0b84d2f836e34665ac81708f0702142af821a8dc702b4017413b827644843c186e29a03141c1008c0f24da073a67fc0cf07e933f67df815285a30b441834ce995d62ccc58881c3166d338e1918b2512811fc633084930fe21f840974cdf8d9e1b0432a4cdb8086037c217810a93db148c4f64c1b99d21bfa1ffc3ff0bc603aa00dc01b1835335e00d8cd69773006c5dc4515803614521f4c01b07d12e5600d8b9491ab006c46a47b780361eda1c5c01b071519be00d866e99a3006c8c3414b8036052a0a7c01b029d2d6600d8b589553006c554458b8036162a5a4c01b169120be00d882e8c47006c3114b7b80362dea650c01b21c91ad600d86b49937006c7dd4c95803634c2634c01b249d2dae00d8b6a98a3006c8514c41803644a2608c01b22392f7600d90d6979b006c85f4b678036430230ec01b0c3900be00d802e89e7006c2794b3f9b36021a57fc11927152ad6344856a955f089c08e45e98bae17a2540c1f51cf529de245873e946b064451a489183522242225c31f089529d60038d54909712e44254a6d89fa2f72532c03d167d21d6277887490df0fec4374a439b02034a415c4ef105517260a485c894671194680435f815a0d7a518c66b091928b601a8cf68573141415c49bb89fa31a24dac627146525be377896e801f003c62849a1801e35124b6c00f1b5d23060078cfc916f003c68c48af801e3252455c00f182122a60078db4914f003c6c248a5801e3692451c00f1b71226e01988a6913306a48b448918dc22d9a3b1c1c50ec521d6318906c90df1384992486b9b12337a433c29d26a920ae318882a81a7034c436402181520efa00cc0210032019242bc00f1a5d21361558786908f06e48f248438d82)) (q (ReplayFast.packedGroup 6 0xa22744c7b31d11414e0dc90e8a05b1e8494d46dd8dce1b745ea502995ea2c745a381c316ad280e9f189608ea71d4c2508493140535b66b687a08ecb1d9493b50278ce20b826e6cdcd042d407e7f6863f20bd1c5637987149ff73acc8028e351ff62ebc80449e9894227a22fac46f0bea0e622e4c5c918d140362a885909feb4fdc9304ff3a2ea195431681ee9ed715747b546778cee4d2a7f4c5510cf1113e236844f08dd3f6637985c49e773cec36c4fbb8a1635dc2c84fb58b1215dc3184f818292067c07082e09ba300746e84f7f833e09ee13d820e9ef31e843ab4f6b859e08622f2c5e522a93d861c383be8e171c2c8734ab38556369a0f3c6f91565015e02b81e69ea71bf41074f4b8d8e0b2c1444f418c62083a79dc6c705960a1278fc01106cd3c7637886d89e23010c8654f0f9e1e3cfc2108f429e1f107c2118f6c9e1b107c2884f098a22108c7c44d3d9a7a18cc2794f0792f63c1614b8b1a9dfb2c8414b89809dbf139c10e444f889e110a597c46f165e119a76ac10f162a4d8c5a74ea788b2067a74bc5ef01c60fec0944e898bca110a73bc0e322a939b6736841f08423fca736cff10846406a72ac41d1d71381e211842120cd18d64f683688c6318d431884f28cdf19bc6f3c14b0919156e2ad820e825b04b44764de38c8e19341074dd99e3a0dbc78f4dd79caa0dbc72748c991923cf26e9c55509e5374601281289b9b0b340cf4dcb8d3a1a8c1074dc58c9219441074dc18f4211b232dc36724c2115432d819e9b7b438c0754dbb8c3a31a40434db99fca18fc8234dab9b56390a6d7c6c50dae17125f0d043083e3b22495cbe106e60dbc81343a7874e24aa6d5d039205a3b145d790349b4f162c32a4c118a5a30426c7c6bd05b935c666f92589abf1bcc34945e783ae001c2f3827f0aa213ca390c1d7000e067c5e6872086430c846604d578d8e353e35e86549a9707c40354d318252067a67ac57d0de6138c34c8cf49a4309742794d1388aa0d9a687c3dd06c9341e010878c984b14246124d0587aa2cea67bd0f1242133d628e84f299cb4b9c32b850b0b15333e31f8e1a996b03740174caf809e4eba5dfc50f085a2efa651c90b11c203cc4714c9d836e05140b84c9ba7022a7a64bc4e704c11a06087868112c1322e62b874a990b2d9c2314c7b8296122a63bc18903360312635c39d010a089a62ec66f090d30d60288c3497032e044d64c5780661c8c38c922e988f054c0cf4c4587ca0e72620d289039930f6020842708da118c49a8c35908a0192617c5870f1930a668d8742983f1a3c346909a9833089c166822c9827141c8934be58d122f92605c947181343cc55a4c0589a214fc1fa847107191f1e05e80350f8e300a58bcb3712f20a3c58b45b98b722ad2601c03525150496315812482f715140bd4bfb809e01925f8ccfb22892fae79381f31ef12f9642480351cc9012e95a804b0e252f769e98a9c978f156c1c64483890628d25dac66f09192ebe06781610e3f00cc28b871f01f9268e01989a281f701dc07d47ef845a089c18382cf17391b2e418919525e5134e27f8545067211cc2ea87ef09a61e943e086ca975b31a4017840d02960e240434b9d841e1a9c18d8306970328a451e8a470e6a29025b5cf5b02c238425b1ce091e52058473d4b5b829200ba2f9c4cf0be614f239ac7351e6d047e08f80ea969b168c1ee91c280b7293c2aa839a80af016c02b819e8833175420c4b31a496047c2064b29807e12da288c51116523be420e8ed4965310442098eda8a23144478046ab8cda0bcc3554b1392724a6c15487a0960b2d9c081891c960302040cf4ab38c5a4eda507c66305d22e12504c19f16b212da4fec4311b2927ee1558ca893e71b3c293802106d1016628181ce8023004402c49ed802227b24f8c0111a61138e00884e289db004427649e780222c4a2a8c0110aa10a560088294910700445c048198022341a10bc011042d204e0088882895b004425646b380221aca3fdc011199d179600885e48f670044582472180222ca236cc01116611b460088ce48d87004486645e78022179a358c0112425038e00880e28cd300445b54601802242b22e6c0110cd11476008915c83db00440f644bb8022310225cc01117b912de00885cc86a70044358420f80221b620cfc011033d06760db8c9a812f00442f2809682af00440e386990d3e15dc8ae84f28197032c0ab80fc833343cc882418ba502075207dd181009300d494040118022012206ac50b0ff50286976852c8027004c8e7401181f602840c5843900220354207819918f6343c27e83528333062c00880fb014210dc0fd87b2831703ec4fe84b908da03ec4fe80d5103103ee07d818b13e61b4406a86c30caa0674050840f1b5e298c087863f13f632d42138c471abd062e5d7819d0142103c00881fb031610cc214930b033232146a584fd019e270c0b08c028333028420784fb188e2aca0c9cb391676124c5a0418b833a00440fd8baf0142103c25c84bb0316353c504811b04d61e2c864852125da35c20c5c0d50da2066400881d7050e4c349858d71173a035436186d10cb22ebc07d819d0316064c25b838f02e2307c6dc8161140a0a5c4f3419d81aa0674687836f141d067606a80a10d8612e43688601033903ee07d80110a3a07d4050820f175e10e421b8812841f) (q (ReplayFast.packedGroup 6 0x3e264af82648ab315742ac8de29e83257c9814f0d863a18b42a84a1f8c9a287a6c2c03d1b093c2618e8f409c2b40e4733815f1ddd29c6739815f1df5297e8aa8a1280b7137c26b805a949302c41e28e39202a16d452f901314e24c3c3478165149136be36484270692122c2f786b5260914d629a820e9b1713449344a3d806e28f26c2c035007237da6b5c145053134f602a92489a431b1c35e86529a27188408b93829a0331a46294c9d871e121a636c411214131867ce935f1c9d30fe286834e96eb13f49ae4a7b80ee062a074c1c901d24a0c108802e94f30d5c5dc4a7389b21642537d06706de41e252ac2032219294e5ba922a936f26dc53c8a710566294a4dcc9b914e629ec1278a54929729bc53c8a7127b6252a61ec6b507812fae7f1836f1fc12f765dc86c70d9214b2374c47f07311b9637486e4904f4be44134b9987be00825aac95711a12cfe016806a8813103c2044b1f8a6600cc70a4a259022433c9474a21a666285250fc6470aa2235249fd333144a24fc5109227143d17ce27c85f282af16240ab46e5853a4f7a333c0a5167d0cd63338334819700cc06546dd8dca1b7241ac1a910691aae37a86aa827f04fc6c24a33824228ca09fc13f00312b1626c840a8a3b075c28e4ac18a52083a558c4b323890cd63638334955700b497846238396188a554c429250d1306017814982921302549d06720d6108476b405b89ce016a543c67320b1289e2f18a8691734cac839402d917200b250ecb6916760bac4ee4425884a1b845cc4a1b850a059c5e64281a146071c1404a19845a30641834a17844e257c10f49c1a43e087a4d4c4151e1a41924afc227058e08b241dc10f13ba2d545b4897b10762cea437c46d10de11ba4acc5d51a0124e659991dd15d524c61b78ff890cb2cec4bd828f163520de17b821e8983034c26082de905703940cf47b1a5162c7c88245cd83fe21aa2bec2ab060d14565bd8298878f487c1e344c18426348416e43ff8c2e0ffc904433f867e2c8a12ec0d304220b7412e861c88fb2d9c22f43e380c618745b380e308c50f1e8e482268533020410f42959f123c248b68510851b10f407189d8827f04fc01641e381c60a52053c0a7127a0a340f18206851b24f43798daf0519029e37985cb014e171a016d1bd00590a3692a85151ae2173466b41e383ae001c379857d0ae233d46d340a78b42337c55486a501a500b61f185c710ca071c14c80a703ca36142b993eb03c62224146802d00c620ac012847d06d221146cd93c710f242c423191af08da36ec1c988d0814f0a342e3888910ca00b463080a7143224fc5138939144a0a742c98a2107260f1c42285f5200d0a66432925f051a4a6c0168c61098222242e381c700c207bc26a87b1200e0a642c947b1906e00b463084c10b261ec4872834e90cb0f8c016820711120a340168c61014e219450c893f144e28940d6829d1442362c4988a17268a28724abc0c30182067a1e3c02d18c2029c50c83c72742286c9fb89a892ab34f4107492f8dee1452448caa321c22a4a09ac13512b10ace1748890805b00b40dd80c3036e171c2c1828b12ad04d64aa895f274224ba016c3e30b8e160c0168aab05162704152915f153a043c4a891e30b8e15cc03182b314862a545608135194203b493c4a1da1ca2872555c2a91383029c50a402d87c600b24abcac1153900b608e802d23860aba3d8c9570f620f1c5588ac5274227023d8cab915ba2aac3d88da492af255c1e38958950f178407547b1a0a22ae2053c11d014d101e54e810f080e25422e4cf351ad6408a16ac46d08de10ac6d140a787c6029a165c2cb0ff5029e0f880a705aa22242e4921f09be21143d892f90a56010441b88d10bea46cc1c647b183e20b548e187b08b93470c0f891b10b91254e05185928b9307c416a87b083ef07dc5f542d587c60b521b6c1471fd10b5637b85cb0b4607c44278bdd0d710ace521830d060a45249f485c8814f0a340f88d13051a029c1b642998a1a30f41a7428d87c600b2053c0a7078a08d414640a7814e07c418f829905661bcc0f88c3f09090a661f182d4851b0a3414c86ef150d0b560f88953063e07c41568484814f07c4053828d063e0b524a9c6f7187d0b5611a82d527cd0a665438a7f264e253a053c31f014e31b418290b2814f07c463680a722a63272146c299051a254a872c3e30339438617589bca0a3414456f4fe9832228d40a28fe8a1bf4b74884483990720c3286ec46d0c6e197a0c5c03503151476003851c8fe70ce43f950d7993a0c12567d23115b22b3a866c49715a5432e052873ea1832a84232842d15f942fe069817302ea00fc5ac50bd82961222817cec9208640fc722902f215b10545d75075831a021c5e644098812284a309c50b0c2541ce18e8bcd005e067c07282889ba337440cf504d8dc2443a00dc6f71112006c28586549a6318046984f7f8f66184a689c6fb05624bba23ec38708f9234683988d106e2413251ec03b1bd90a6e14d810e853f18cc296429b853e0a6c4b94a078636067a248c491140d0a4e32a91f70cb1020e041814b071909ee83a836f20b9086651f8a37145229041498a3c80230044689819e842f085c18e8f6b059a3dfa10bc31d0432085c2ae827aa157043c51d8a412636250a854c62b0251428e3188284a13f02141cf506d8c62) (ReplayFast.packedGroup 6 0x1be427882c9066222fc1e391f7084e1924431848105f609d412186c9193912061458480878f0a5403481ed00d6030c15686f90662489418c8051014613c4145804f243e010497c8395078a0ad4306864709020bbc1e38274856b0b2426d8a21110e0f0c4a942ad85160a5403481ed244a0144035804125f20e5405183c5167e0ac486e8d69266624fc65d822d05f60bbc113894b041214dc4dc4295967e01a40f69225151224840358395052a47dc156834f08ce42d4237838f09b224d425f840b165e355c6a2848d0de22862156c1ed052a01a41ca8b3f244a2a2411682e300a2010497c83c5055a1214855846506821b42156c1ed052a01a41ca806b167e489454480c3009e487c486804125f20ad41568649097e22e414dc4e7142d0a5603481ed00824be459f8295069e136428784bf090a195c14d44bf967e01a49128a8900a2248490f890d00d6010497c8395056a1484156429580d207b459f922500a2010497c83c5052a121414d83410b990a6e03583950536292214ac06903da0e540358b3f244a2a24061804f00a2248490f890d00824be415a82ad0c5a148445c86070bda10fa10cc2950a2210844d441ed843207b4237806b167e12fc3278a6902fd173651d8a371482250c93193a4897f28fc034806b043207b42378a6905160b2459f85cd1976028c1e28483097e28dc5208a4727ba250a2e6ca8f12a2045c4d2453b946e29044a181170f1112fe0ff8f0f1d020dbc73f41ed897e1cac4f8821900d201ac0618a1f14d21be419881ed0a764ccc50a8cbb05de089c1e889c08a7701a41ef853a83db075c0f4852514ea07a40f684d50b99287e25f872b13e2086403480a3078a0ab452a86d1055a295431588e51362178430d926303a5269654e8951270e2a7a3c4c9b70f124f644f1472b897e27c410c806900d6030c06083c5167e195c14582ad06321be432986270c5639dc5098482897f27c459f806b059205fa240ca9d15322a8c9ed895084eb089c29a822c843327c4035821914d228fa10cc9f1081e01a403580c3018202c41e28b3f051609d432786490ca2119490f8921147e0c6416483311a6217dc45f886324be0f7c25f89a50486110c240872b043112fe9a18a150daa428c25f8b6504722bca25fc1af097e1f943948a531a7608e457348639fd244c44318cfc936f2604499824f12e109d603589f1147e0b2403483df04ea497c4a9d333043124de0b08b7484eb01a490f890d07be030c37c833105920c6414580a3167e18ac5158aa12446254c644811104ea158450f89ab24be0bbc9998a4114de26dc9c38936947f2cfc0bfc17f160515662ac88d493d727ac0874a07953a4f144a8472b96e6110457684fb0e5527fe17d817493e32cfc19249eb9482250c0738a3692a72c14515485d8a16154434c8590909f163c7da86990eff047410746d1a4c628fa35cc66b178e0e7a2e6c69b0c3514ee03480c3167e193415683190662156c43e448392ee2d3c58a938516a1078e24181e28a43030c060831d0c5a22e44ab87d104ca0b4c11440e5a646178c07280e1140e0982192c10f0a7627aa13ad223073e155c1c6424386320c941778c4680d301ac6cd8c77046a01048288235008201a459f92f90d722c0a11ac77f04ea01ac11a8c53014a221c2e68a14846b09d418c80690efe2cfc2a98235051601ac6cd81bb18a6318c97788ad0c0202944ff86bd14ee090c6a2837704062e02121c0df172a13748724235814601ac2c982750efe314c0528c6313fe06ec6cd80a3063201a41bb88d1121a24844f882350562497c32486b91fd22e0211ac2c9236505fe11a824302fd09d613a8b3f04062c0a13ac0a30b260ad41568fe30c9e01ac6cd884510d60c7413480a300d2336436889830fbe1d0c3a590c90ec21e4c91490ed1f86412c13a81ff0a423dea034c06b1b3631dc034804120a2213a42dc6cf0d820a4a034c84f12a601ac62980a518c601a4534877f167e216c443885d03fa298c990895a90b7314c052806925de1af41db8c63115a21146cd877f167e154c53b90f905de1634418828124be121442d50f990ba26ac8d8848492a701a44a950f78d4a2df2872d13119aa16427fcc3190a5e06e48729146909f01a459f806b01463fe43e2884f090a2c0a877c58f044e08b417b92ac910f089c2af8a4a80d301ac44380689fd30c6465d811d1fd13e2e3c182ef2559156e7c587b28aaf155c2ad50e582d627c2870c16123f501a659f806916052d0e2008afc80d30ad4156862d0efe2cfc2e68393008201a4544932b044e257c9564a7b8c9e23423bfc90d0efe01ac4908d0100820e62421c3bd10860eea443c319108a366c0dd8ccb1ff11dfe3bf828b0536221c020806925f201445a148878efe2cfc051886b03fa2c0a3bfc39d167e028c53d8399008214345de806925f232bc3c686b91512163c3bf888712de4c9c51f8da3146d173605185cc8da32484368806aa14725f411c896095ff04c40d7917c846b2cf411a8af4947f28fc520894315fe28ea368d1530da214ba5a1c4850682498a1e6cb43169e0f345a85073a5da4a442d3802085370a6c4a18a3b20cb0a7408740df81be14ba53dc06b0162028c97f8ff914f541460dd860100d13fe659f878c94f73d647328a7b21013fa66e5912e9fc7028c46842c181ba0b027f0c6f91ab5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe620f1cb3f016201542c7806903e2081403181e304ea30d415887770556193442582c11466482c1cc82cb0392302498242c180aa212c2078c771b3602c48398b9525da0e0c0db82c104420b2e473837318210b062e48a1d058216f41b9875320cd0b065438f588563482412186170c5e0daa13ac1e300d22cfc03181f100aa163c060857b07220f7c93089b325da090c43d8a330556103c30e814d04ea34bc21e857d067e0fe41cb81db0ce631f213ac9fd0a5e2bf44f58197072d078e0348b3f00c6078c1588c3504ea0b0457e933b088a037c8a4919d21950b0683992ed25220e0c270867e84eb2cfc03481e30516163c02a81f100c60ac41558d9b186a15ec2c687770ca609d421d82c115fa100c93084e113662bf41cc8389004a0b2a1c4c61d0712102a201c35d235a21cc279840318110b2e5a1873e8583366c0589073172a4bb49488383036e13842028a13005227e45f089090442304433987ea85632cfc0f1858f18ee366c0348063186a0ac416081bb18a6318c5ca80a524c226cc30e852725850b0602a8069055e1bf44a493c7041e0b043fd82cb0c46088a158cc771b3601a40318c35056206ec6298c63172a029493089b30c3a149c22f84010e7d0ac603182af0dfa25249e3820f0562439c37487688563072c02a907325da0e0c6048257056110ee03692751ade06dc0158b9510261afc51f41e380d2018c02a858f018603041ef89b325da078c13a84ad088a173421d44ad80d207c42568d191855078e06080c300d2018c02a81e3088a10ec60a80df055e328459541e380d207c404681e3095a27fc615c9d71df6429c7b390671c0e19ca60ac31d024e28220f1c2af0dfa078c8734c119e7a39441488f9e83c7038c0f14c09805e1b8c7b04b3f80d21b7659f86dc909721ec696884b06d51b76034858f05161d74152810f0dba2d4c29b8913163a50045b242d1860e0c6c1684b6996d2277a5eac5d717a926a601b83470f2a1c6c3a68091256a28bc4d44be193ae42425ebc52325212f562fd81ce978f13f48e84b9599963c7a5c0c3270df92dce11e8aee96d3273411e89d296bb41541b7907096a725f4470823f12c12cfe155875c85a3067c168820e8cff10ec33f840c96630dcc7e44b2f82c2278a595c2fb0f912c1617d8b0504452c56488891711c60acc4824b0583722c12586c16302ca37ea260c0d3255a0214260467f8cfe11124f8c9cf12664d8c4ee49d793e2275a3c4c78917ad2c2e587897126c62caa583ced512ed190e3738642960b05cc8a68298960713849798b3096031d5c873929a95e725cc6da8b3695db2c2c5ea4aa1966a4c3c5a744699aaa11a2544cd97141929d60ad8a739aee41b41574a6383ae001a225c31906360cfe225833f1991294e2cb87f49443288410746e381561b8a524c6b514910fb636083ec94930d7414f4a3f92a6117a51dc0151999288628e85a8943f021c5b34a198a0e17ec38743b1982a105c61541e383c61b3c22b85e483c715441d885e503c63a9a506cbcd051126e60b28b74929728344dc8a189103252c4404a19961a3d0a506cf6d160e3cfa4ebcb4f13ae12842c78b529297283420e894a941b31b483549558d7e2552173c2e7167527c64f8849f093a163c4f149f193ba128c2c78b6893d7051c24449c1941a125c50041238722048a4aac6c70d9e25524dcc41d08223d924d4c0771e25269601b8e1092a71b1c36786d312a9252e20990609287277c5b682e9165924fe59d8b4113a62ccc39a8aea924301f458040598ad643cc02c463588ce18d42314237805a08da486cd05120d237634d84ec8d23045c6c4412f8dc21a4409748b99cda3ab472a8ebc910f065483a48638cda0c0a415c10f16760a744bd4827836606a446e478989362f2a395c6090c2213ca133c50304ce1c3a368c5031812074229cc53915c11126151844903a10d9659283648c0707b413145fd88720e7a2cdc59b10690d964a083651a56149c1434251819a0942265c603099617f22e6c4591411148631485208a77126c492452d87be1f12290c627027d14460f68264865f1be419744918686127424842e796560b9c5b4402980522cd21cbc64d0f660e5a278ced71dea104477d44bf97c2408a242cfcb06de3f0a241c4e714e50ac6158836a8903058462b444183ea073a1e3ca4d18e630421cbc6791bc50b264ee8b5d167604ec5b442b5856a394c0b18df6856b05940af8ed8856344d44f642ad8d3e1a6478442958cd6246213ac6d30d8a194a121c4d51d2907b6070882a828b04fc2d0852c80d301a41e280a303da00fc51f8319028a0e549128cdb00d6243490f892125f2014400980c31ff219a48bb828b02d61174198822d0df224fa0a2ca3f063207b401f80a300d201ac486921f12424be406080c31ff219a4297810b02d6051419886bf0df20ac445c9317194a20c44b4839683db028c03483c5167e07b40208395244a4be4035921f1242014402780c3052a0c6430082750516090c1a7838f09b2143c15686f905920cc415a864908ce24d4205937508e235147df9343044e08241e3853b09050f1e5768c9f088201dc2a2837f21aa201c93442b594560ad213ac06903da01ac14a804125f20f1453492ef090a1afc41389ea848701a40f6806b0186489414a83190c02013c0288921243e0e5405183c5055a) (ReplayFast.packedGroup 6 0x21e0a18086872f0efc1de85a706d50db65af8b39047a2bc2146c28d0842104c775433d89fa1f1a033c05300cd0cc67be802e85ff13f40b093d485a30b4401980391c210b4674280351bf50b2e586833c85830a34846841b1ddd0a36779908f082a42620b6cefb214e106c84e40eba1224254209908a805300a403440db925a408a014c58f01b603ac18c82ab24121b746338029064e156a014c0eb0b1e036c15586170dba06ec03180b12412177c6bb8b05081e142c53381f10052088c374825d05820094082816d08760ffc75f8e41126e3cba0b6c10f0a6e250a075c0db03e200a42c7875d01d64fdc0b6802b09de4cdc9048d2d0c9e0aa43268647081e0db486189fd11ca17dc468895703b619cc464416d81d61d742c780db04ea4fdc110816d0c9e19341468c77033a156c696428d994206dc030806301820e448618dbb01b202345044275836e194a075c75d01b600a42c780eb04420c1c2e68d9b228229ec90440eb81a61d7403180db0052163c111816d0c9e0aa4326864711a2030c06083df04ea0b44075844b067e08441dc855b107a0a34696416d8a1608141578a7524120c7442283df0dfa156a075c3ff0b923b2420f902281b707c4014816d0dba02c406d82ab10d60c7c1cb810f039e1d1c3af85370499036e36e816d1b36036c86180db0dba05b4075884504420b8c10281f10052163c145830711a20bfc1548649059605dc231844308ce2342165c639072e21ac6c281d10e86432466c8d9b05c21b243e28331081e17a416543318d921f144eb878d1f6e3e0c550822f09d10bfe4228d9b18ee0abc03c8f4b05c209e47a940db8dba05b4075884500c2018c1cb82050052036c8a482f5014a2074468886b066211a432482fe8663055405881f1081e4d743398e4f06e2392a17fd27505fd036e36e816d01d6366c1108063040a00a42c78307020a27d417091b90056036c3648a79055d03ae36e816d066203ac92d914881d71b74069858f005205b4495833f16f60cc40308063040a07c411182110c3a03ac31182dd0d8e2a22075c86b072e24ac66c81cf0e861d8419f82b7018e29ac42288d105160abc32480eb02ee118c221846681d724ac19f80eb077212141f38402866305b4014886b072e07c466c81cf0e861d8436e858f13c224ac0698063067e04144fa82b716f60b7406386c914d61f14165c78d090905b60b68061018619c416582fb217d0b2e0b680c3018219c4152873f05560c6403182050052163c25b82cb06620c9c236810f089e255c228847b088612b2227c319096e043c23d84ad0886113c9bd83fb0aa219e403c8a3486630c6406080c300c2034c19882d10dd211b423786bf0d7a1b044ab829f1d2e2ee239fc2ef04460b44374821105810b2e338802902da232406080c300c60c6425b82ab021e111416584ac8dd3034c11185550a2919c60b685cd0186018403186e91a322234338886c8dd3163c37482e301da0f1414587cb12de4c3c8f089728dd317340b680c30ca7018485f45cd8b1e17340b6820500520c1c18d822100c61ba45bd89570e7e0384329473f8dd20c1c11082e1204e2f72374c88d113e19c611e88b28ca70e446dd45cd8b1e05b406180c1040a00a414580d30446155428a85cd0552194c168c22301a60b42329c0d30446155428a820901a60f143e5896f0ca60b74364867114f1194e19f89b7264e4c3c58845cd844608240698063078a0a2c157831d12ae04440938bcd0422043c41d921d136d0b46168802525ae07b2168c61d0422097a13ac10501b212dc90b80250da61b1416892d682db1d74152876f078a09d20b5c16d02d61802274c9830846412c9718f7a895b14dc5a8447b8a6e2db458e897d08f6277a21dc67306de3cc21ffd02b06de40921e6d0ed06e6260a1d8c01726cd0e5e27e84fb09f23d0a165ca9306de29bc6b38ee085830cc46c792ce83c71b8c1e040db8a5e0c1c06d80d91e960b82014c1e30b1e2cfc014864f08da11542858069040a018c23784370582366c9048a6707fe13bc6808a728583193c1ef824324c100a60f1806905820aac31c8b3f00c602c40f880550b1e0a2c1658397089a11941d889b3005206dc8a490b31a320b8c11080ed0f1a1f2c550838912de4c3c24e91e1132900a6155828b00da086401483cd15410ec614593f700da08644fc802915420f4c5a743979b3631dc61a835125da4a442339073172a4fdc289840f070606841d883e7072e100e16483d316da2cf49d089de872f0e5c3e58b6912de13145b587e50ce61e6c1ba43b1888603b41cb837307623cfc6d883d78b7a1d4a1d8c4fd039e1d1438185bd0a790e5e3e58b6912de2bcc8f093a113010b2e59f81e300d20b0415580b103e2163c1e2883307220f7c226845508ca26cc1cb815519421f244ab822103b64b1c165867313522f9a1cbc28b00da08640148aa08597076c1d8935d12950b060f18b3f08da11542268453088e01a4102806303e211bc20782c10596314c63180a51366187406383990e7e11c469192ad021e1e341cb84fd039e19cc3a1905720be1eec2ea83f6872f3c54785822f0a6e2bd21c4ce671eb60a447db42cb80d2018c10282af0512072c0ce89f508850b0602a80c301820f7c22189b3182a30dc50442b189d20f5c1e9891084eb2d4c08785372769078e0f188d91a7a)) (q (ReplayFast.packedGroup 6 0x8147e08e2d0b6a07fc27e803503aa4d7c4bb82e50e961d1c320863d0a82150c38c875f0d760244125875b00e208ca567c3711f992b3678d81ff09fa2b347e483951fae38b41c987c71f9d2b3678d81ff145e1d2c1b9836f0e323f5c7e6851f1c5a3c6c6018fce958705844de44c79d52046c263836f1fb64a4c7e64a9b95862a6c78d4ac3959a2b0c78d4acd9fae2b3471683931f9e01a40f8833d1e352b365988fd6958700b405881ff09fa21cc7168035227e1d2c38c8c03256a3f3c3c18f8e958308140344a9b95362a8e7eb837106e63f343ea8fc8953707fc1ca8fc909fa0dbc7e688c71d5238b41c88fcf0a7205847ee4a9182c214e24bbc94705ca1d1426692c492a70154232907300c92546145802d0d232a3c5518a9d11de1a444a848db8cc60ba446d48bb92ee043c14e8b348d531aa47ec478f947a0d1a39ac78f068d187e10380688bf7355c3534539806a4a5489f44e983e201a2203c5070bf607421eac9510dce0f5454f840707a64992203c3d5153e0f4c1ea8a9f0c724c244a88a7d0b2e0c5c145861f088e06bc37384af2652101c3f083e7047e23bc0dd832b115a2a8c92e87eb15222a6c17888bb137a0ddc39a838315290f5637389510c72046401688ef095e25441ea9247025a4584145930920a629f44de83170136069221dc1410afe4dc21d4c89108750b4e27482d3075105060a0850d0a160f144fe8319037614e432b80c116520cac456844506160e441ef9195137a281c1b2895314dd14e629c888193fa4914034453993fa15fc44082a50a7122061e28a06828315fc64d8319028206dc26e88330cfe05c40b98391018201a435891af0ff519fe6508068828315fc286850b09b20e445678ac3063206e41f28acd031a051c0a08881240a2b0402a867f23260f0a566c60115992b3e0c78187009e2b369028170958715fc55d4a878cae2a1a440c4450816220454b4ac1807e4da255fc30b20a60c12556c17510e226f2552c17724a6481a530c11d24b22aea4a2c6d921511956016894501e627aa053c2ab014d170e08c8a608a43195429085c294a34b841e487cd8f9a294209ac1a7005a04d43b6896f23061f94394922b022e29fc552823d155913ae17a91b6871b10ac93a413387a604ca013c4eb004e0e3251ecd8514792ae63b882a0956708840684ab18c563212546c227045a08441834a89805a1e32543d30903a52a167f786731e4d29ee79486731fe129e685d901294eb28c48ca830a93cf10446c84455841e09e44f3405d88aa0172057c04f015d0a7e226829e94e70d742304a198bae2862538c6890996321c86c4a3f94960aba505ca0b12f606b459d4a35886a0e7a50fc2fb0459284e56585371599284657d823d16fd21c6438923514e121c67648e4502c2410a3b6cab926f22b6a32dc871047a196a291cac3153d0b062868028851b148c3b64129851a0b0202ec05d0251282e0d781b512e50b4e13b82d3033d134e28c84d294132a3455f823d15c52816569849b15bd092e2da824a93fb00b464d40fba14a3d9c73980fb210d26fe01689c08d971114221844d0d9526a64d489be93f32bb45c949f788a239da4f7c9db125927ae016939293d300b40878537153d278628d81e08d531b0436486a884bf0b1c12f49cb8a06467c4a349b18cae26c430d49c993da0daa4e3c58f21de0e7a4e0cb3516e62d424dbcc230f4126a654289c8893b26a424f849d139525164a28aca93532b7c25189c690c71a9c43186ae92a743d45678ad28c33135430c494b859626f2169c08105a63b7c288494388f6118a49bc3a901a114e691c93110a7124be014822690bb1b1c35e885c83872a5454c8a8f038629f2496caf916da08f45a0490989fa13e427b8f6e91f7257c64b8a1691670c34181866d14991da691987688fe727a44f7447d8a321fca1fec02507fa11f244fc8fb25d62b82449caa3153a26f41598a90910b142c7bf4875895e12cc25a8ba090e70e54014486d8cf228aa425c395107b161c014483b8a3a07ba0a4c0250292087a234c46916750b6616c8d9716b507a60f48893226a2b02162c139058901f610f829900fa37421decb8d021d042e1de810e81b3042c93a80d887730ee481b43318722122212bc25706611e6e2f18bb88ae315c43cd420d83f20832220c4fd088120ce17891da904f1394497481d839632d2409c1c91ba5196e00c802d110902de19d80b685bf015432d41c18382306a12ec25d05bd1fee0318dba8fe313e45d247eb89621fc200dc01b0b8d1ede37c8ab28f37071c67a4721838e1c82269c41309a5179e0e585e6862b0c5455847898a161eda248c9f7092227023b4cadf15a6126c4e3473f90ea07945dc45e98bd2282c508849314091ba6196832b0d82495a256c4ad09891b7654688fd047e2b8a33cc18d032a287a1f6c3ed196d19c6277816502c637ca329ce011cea106c7374647806a3102301cb5902e517de04381018206040401745e98f12128424a8bd085970b2c70a45cda6ca2a7a277ceab1fce058471740d981b2118a142c88705090ea62aa83a9235d13a62aa91af27d2180c1d444ad835e209a201c403021d11ee35f895288d306cc483444fa1aa0dea225cd97067e10ee6dc810e850f0794143440395d60a744b043bd93a60a74499425f83da097a1dcceed2116033c7ac8bc71cc9) (ReplayFast.packedGroup 6 0x1840e482ad1026149429585150972482427685c9036e42fa2e4c1d7000e0cfc16e896b16a912e628582ad1026149406a81d7000e09dc6969209081e13b42e442d3867e036a156c5dd0bc2178c27080d500d208141db81d7000e142c13b855501a2018403181c9029214540f784c118d20b749e38185186a0f7c25c87c90dfa192c25b833f205d09de06a850b0aaa072413b84f30e56178c1a789c7126d09de2c7850b09c21a7c34c851d01aa15540e4927f0efe27b449b821b235e1e0c9f4802523d6453c30f932305a648347da82ad04ee331c061840f13ca17d435a8a8916060ee2566c21b004a098a0bfc3b702fd1dfe0e4850b0de2155434c858b24fe1dfa52fc0290c3d272e35a8020906f153c2d4481d964a187a343cb25040d19064f2881c8a830dcc75f43f789fa13ec79c4361881e297a18ac22d106e089a10cc5a7004208649b885a7004208648e192ca843346d42d383bf01560eec1b080210432137c3ae80651496010401442198b4e00841dd852b1b01078677f821903c23bca10cce051d1e02ec76d83151e06140478083f71a9605ec7748e8f01763b6c339836f04323b9422683ab25d90fde18a8f031d1e02ec76d803d0a0202c403481f103a219cc9ae85b515b10c5605d8edb159e3a3c56f831500520dbc7728eff0146081c2ce82190ce50c5656f8a1501763b6c7478509007a07c40e8874b0e320c5405883f71c09125e1d5926087ef3a3c3208c0315c50c5605d8edb1d1e00f428481f103a21d0c86a8acf03c23bcc702867307223c0477480770a7212641bd83a307c9078605d83731db502ee7028e8f008202ec0f881f525f23a6205dc9cb1de602ec774833d1d1d02ee1c98f031e023a3c0ff89cb1de616cc74780350082251c1b882e50e861d2c3a38ee509a2151c2a1854121921eec38c87b910120154752856b039202143438eff005e031c05d834f09aa4a4494984471df20fdc24b83f281771344266840f084e3be460283f307ea0e8c223849b092611dc1ed8757012a02d405d8e9900120c540f049cb95e23a3c1ca8f0309d2251c3a190d509fa2b320bdc077128e05ec2a285390936272a576c50121bd2b663a384a318b12b3e5678ee515b201a40f88af315da3812579cacf1dca2b641ca8f0300d207c474785ab15e60b947024af3872a3c0c2a28af1871e3ba2571cea50f063ba2567cadf1d1e13f45718e051db607543a190d515da0e545678f0295db3a3c27e8ef30b8e1f1c1c98ee895c7381477f8ae306e63bca571cadf1d1e075433987450e060f842078adf1d1e13f42d58e990a364a5c29e4adf83fe3a3a56cc36f1db52b3e1c78ee9159b151403b853913960dfc24d8f008d87168c3614aa386ba239254dd0c1055d2a660ba8cd312951986330849320992a560c7818702e12a3e3d085e71281017e285805f0a560dac229929d038e192c2a884f30bc62c4a049c4370125298e2f089f690ab2d9c4a147538ea6215229dc4a10a7528169198a049433255c4d3ca630c3d256e21a806c92ab19fc3e440d992aa10d41a784d5216a0364233495995b2433456f40d9807e3fd406c4955876245da106c689041924565b2802d1221219e54a88ef151e2a7c4d38a988eb7038c5d646bb8296102a169c2d301a1190601a92b487ab043c54e83d5153116662ea85988a47498446842d792aa116a119cf1305ae08cc5608f7085af148c7508f9113761d243fb82d71f36190420786bb1f66303c2ea8fab084e1c2632b92c08d7710cc7d6464185ae3e6c320926b1f6519062918ea11f2226ec31f82d71f36010425591cd1f61148e7c882d71f3607f427e81cf0a4649ac2a68fb31f6218fc8e64523881e10e42178fb312b23eaa16bc2d706e63ea216bc2d706de3e8a20dc12725350b5e11982d71ee108ce1198f9b1c4629943a58793007a13f40fa80b1068e4d74207815500da3a8420f8fae846708cc7d991f71f5908ce2918e231f5207543a183710f763eb47d1823320e63a84223844d1f56106c953452389fa146c0fa81d7005a02c41ca8fb1044e388c4a385b50e861d1c3a2895b21921d7c381824d0a7a3eb48fb8fb30a460b8c6d288670c7b04540f045239ee211043a388091f32148c1ca8fb10b6a43f2291c223023a00b47d480210a4515e6215915a8467010c21a854d1f623c4c7118faf08de00d43448639122a28647c6420d806a080420384d1234507ce0218435122901c603881f3154501c60f98fd7159e08cc7e480411e3601c47ba81f50af2081c54d8fdf041a251c716420d83e63f5c2bc8f1b00e2081c54d8fdf0b7a02c47ba851b03ea13f43a187470e8a434c864875f10121c0c106824d220614f47c7831f1f9e18e40e48085055e252450644c78762078a0ccc50303322992125c03f218907ce0388f751e3607cc1198fc9072a0e3c7ef8e2d0e123f3a119c0711eea3c6c0f98a650ce60dbc2078fdb1f9a028c1038a9b1fbe4a5c8e640719e3607fc03880b1046616d42de8fdf1fae014c1ca8fc90ce63f7420f92051d5108ce78d81ff04663f24517836f1f9a14ac3a5879300e202c496f84c6846708cc7ef8395049601c2119c2330c7a3f3c2a28f1b03fe0b94716463d80e20e3c125cfd7017a38b2119cf1b03fe13f47e48a2f0e8e2024882836f1f9e3f341b9851f1fad01c65668fdf03ae3c6c6858d0900d2))) (q (q (ReplayFast.packedGroup 6 0x4ad438990d3102208bc7498b2506de3b0218dc5411d890c6618f889105c6095a175c9cf16220bac59041198232463c2e141df85b60e0c95941dd8b6a3a320edc46511c9066e18b8a5283231d243fb8598831301dc382408d89fa44fa003c00703ae01a41038191011a062418c81db0dae066c18e82af24b21f541f28197871e0f0a0c8c189072a076a046c1910312076c0ee808d086a430c21986c50d9a0e54353929f032e286403486d70da60c643f781348313066c0c480c506321b5c36285cb0eb9077603481dd0632326c0ef81db069e137426b8041095649ac366831b0dae1b143698319045a089c10f8b9d1476194a0efc1db069e135c02084ab0632077418d8abb21e246da0eec1db0dae1b1464841db934e0c6c0ee92ad000e07e40ed831d0632077c00e82af0c720234327863d195637a4339463d800e07e428d81db09f616d429e88030ffa1d344048a650d71077e0ee831b03be20f48d741df8dae1b1418c85c50eb9077600381db0c7a2f9c638822f03be1fe440090d30e3207744088bdf195632341c88c9283bf001c31e8c71045e077c39581f90a36076c27d831d06320abc31c853d06e616ac2dd892f129e29fc993876c8c7b077c18e8319055e001c28d81db14ca1d1438183730e8643240ef872b03f213ec18c86390a7a16ac2dd892f157627ac3b69387264e18f20efc72b000e07e40eb820719c22fdc63c80a3045e077a395c28b134d077e0ef804d1a211ae68828c8c8d57063c0a380968d3f2a0474846719d963b1c20886728ca73284861463580f22f02319c54b227a433c5f6463187462c92311c3a1073e0f74982460382da108420a90a08beb00cc3d845eb9c9e057c81045e79526381c20f90a68adb058c0af8e7488eb1a2c27f84748a5f1f349cb452d92920a22294cbbd09aa4a4a23dc31d08f505ee281817a8a031404882451586363e021fec01707f913be1548068898318cc53944b9868a28f2160c58105810076016801c879b42d431a4359886636ba05bc359016d0a161a283cc82cf059c142447b8d3e213a225c6990d710ef637087ea8773034c30143a78a0e2f52178c1c90a290b6e1c18b988533335c526425d8c1a293212bc02d045a0074111421b91b64544127417f81a625520a4c22d11210506021842f22f504be329812f03c21054738412f882610846fe40a190a6028474784151ec9028620984211d0d0076050801d05e2034206ac657077900762aa80a127d200740a080d522921624629830c81ab028400e814101aa15549f48c5281ab028400e84d901aa2a1c03489e90aaa0aa469091af159a0b6a050c58d0b1e088400e80d500d2018c03080a107be0e5443980c30182297c85f8657076e075c42f86fd000e04bc25b8256825f08841db865700d2018c2aa81c903ca179c28a844b0e410286034806100c61634110801d01aa15540e48d9b108a028431893c70c4620c4873812f0052297c32b83bd0eae4ab497f8a88825f0d3c3e489f5087d028603481f10b1a088400e80d501621554097861f14be0e4c1a780a1055e136c0108a891eb2399481b89b92121028603181c91a0244ac63386bf0d7a1b041fe80a1029104be56080530cae0ef454480e990ee4a6c3e2401d825e155417880e9235e1e0c8ca801d266a04d64de8a05051627a492282a9026900762aa80e90436007417889ab0f0603442868399235e46540408025090604bc06a89e51432187c0f7812723e6119a074c0e9044209740bf40e984ba0884178812f01aa15540748395074e4ab410f829913ca0edc30f8a190772095c093846c87730cfc6ab848d07724d044f783fe877314ac1ff836d16d212543e543a784ba03a411083b7025e03542aa81c90636084430f851500c603040618a190c3a1c8459481ed179a14a416e8d4f04ad03a612e861f00c621146cd8221025e03542aa80e90a5e27944fa821f05ba1b1c6ab8a1b074d03a6178825d0c3e0184031884504420edc0978555039203a42c6825703ca0a045dc86230bd60ee212bc10f228a0ab429b89de81d3035412e812f0c3e3fcc66f8d571b3608840e4858d08f60e4c9568dad09820b7412b852b01d21f1453b447b876e00841cc878115122ef420782cb1b5615b47fd425d844204bc160802907260e540348063069e256c12e924512a64bfc23d425d80520e541c9812f0442256c12e86bd0d9244ac010847b95120b2c5b4425d858200a41788555072a01a4030812f0442256c0318d9b07260a2c0e483b905ba09743118bb904322a2416589e31266273c9ee89dc877301a463b81c9043e009468082770dfa01e410742f18b1e0bc21d3d29b074d0cc685884f303ca098a178c0d5235e1aac4fe42ad8ce213bc71d815f1d7109de23d858b08d904be2aa8d6b0f9208848d782f1193503562aa81c901aa01a428a87c901aa01a413b850b0aaa0ee410282ad0bbe204c0e4851509721b24295852d0cba0edc5448331025d17260e49253255a42f2198c50b0bbe204c43d85df08ca4822097c1a70be21584233843708521f2c5b482cb066224b44ed812e8973177c8a192088773142c13b80d100d2018406a8a5f072649ac1ca91f7148a438c2078845077241cc4f9845e855b0354156839324d60e548fb8a4521c6103c58083b9a5fe2a241dc42ad81aa01a410283b703ae001c28582770aaa) (ReplayFast.packedGroup 6 0xe0215cc163057235641c78d99069a32b215cc1631baa07d4282816306de35ec15c8dc7089a105c6cc8c3912ad105e22683ab10e90ae60b181f5082e2f6c3e0879105723782101c38f1b2507f61c88b8f1a7d058e10181fd03ea1ef44538c0102c6310c6a98b8f0f4e1f042118d4908262f6a211c42b24f907f63de81f50a0a07f44ab840f082e10743e9927d1b8507f645387bd02c607f40fa8be3084610746104423984222ac25a84b1096612bc3e1878b0f221e5c86a87bb0fb20dec1bc8bdb094a00242668c170cf60d6c2118c06914f1ef410181f51a9a14145cd895718391f0e6c88be88f7b058c10188c503ea303469f8c4b1b2612c425782b9083a1e2c3c887bb0fb22f6c2538d8702aa092c4d344239e8e11342708d0f0905058e10188c503fa07d425884af02c61f0c69f84230f791f0e0fa81fd118a080c0b184f9114e255427c8163114e1f0a1c0c4b1095e2fba0b1c4b5096212bc6008c0d084643b4610878b0f221d8486a87d907020dec1bc84a717e601bc29f8163043a2ff415b82c7249a2fd23ded0ed1b261ef43c849558842354a3e1c4b1095e2e3c3e18d528f7b05843de48a78846255a101c8c503ea0e5428688ab0406229a462c1f5072222ac4628393134123164b682b90f2a1d340ea88ae916f12c425782b9083a23120fec1f503fa0e544558393114e1434101c4b1095e0d3c2078b8f12da1e9c3e087d917b6129c4528161085e003a0fec1fd12aa268441e88b7040619cc4574957971e43fc89141fd92b620f40fa81fd1a1a0e4469f8b8f12ae1eaa0fec95b107a25540fe81f4934f141401b83470f1643545c78d8c83fb141401b8391068e1e2c86a8b8f1a2a00dc2828391068e1e2c3ca90d50e9a2e3c0fe8c8e92b72554600883d17f2080c3398be892ab07d44aa840f1aa610842098c4324fa35224abc74d190607f628381fd227d255620e896d18420e446c98b8f0f561d345168ca6929f1d343ee48a39b2222ba3e9c41d0846317a0fac1f51bd6228c1ca8d5d0fa632cc4a78d9f1bca30b45c790d50f1633c44f383d71b9231546ed494f83ea37ac1c888a28fa735fc0fa8deb11460e541b78d5c8f5331d43d4850083eb07d465947998fa6129a0fac8a3096a30b401a81f501622a0c6cf8799071e35723ccc1f5114616d403480b1185a00d406080c300c60dbc5768d7f19e6376c1ef82de83eb30b445187991aba0e3c6f28d9f02f607c40fa806719b91e666f28c2d17521d2c3c98ddd07ae0dbc4638d7e809b146425a84b303ea01340e8879906b5252603a8077046524de31f92b714d924a6014822c924301e42e548e980aa078a043c391010d23762b0844e910b3c8479284731e51220e5ec82068c07140c30146339d363ae475a8df30c663ac2301c4ff1e5905b6301816d03c2104c77a48739bde07d46f646ab8be21aba003c0070d5521760038a628d87001c361475b800e1d6a0b5c00702d5214e003892085af001c16b4455800e1152427c0071391097e003825e9033001c4fb4559800e1562400c007110907a600381e880fb001c03e47fd800e28823fcc00711b90f3600383cc8bcb001c2f24511800e14420f6c00703d91fae003900c8f9b001c42e4557800e155a2adc0070ab514d600385348f8f001c6e543e3800e0f8a3dac00712ad1ece0038d308023001c00847b1800e3a223c0c0071bc51dfe0038dc480af001c02b4571800e15c216fc00705bd1cae0038b28812f001c04b4705800e27b2271c00709c513b600384ec8aa3001c2a846d7800e220a369c00710311b3600387b28d8b001c66546b1800e1ac2071c00701c519a600386688c03001c30044bb800e12ea25bc007096d0d4e0038352841f001c107419f800e067a35cc7870c2d124624890f506862edc2508bb28ce312840d48f37223e05a21ebc41f07ad10ce21982408ca7001c490821e82af001c0ab416f835a05ba31ed1d90a79068e0d18b6e853b0a7498a444f8fc21dd422745c388ca26da2c2c4650c56482a2a0c2a51901041e0d581068a7716147ec444fa2262d8218ec0071b9907e662892588333066475f831d03f23b1218ece7d03323afc18e80a31d9a0e3c6fa8ec31d9605ec0f881f500ce3a4a0fcc31d06e21f54760419983320dcc76241999cfa06640518ecd0b6a07fc1b78a2f1d821d1c29584971012140476141999d26028c76681f90b6a0dbc7608e7d03323b0c1b98ec511b23b241d5849725da0a7c33843d7883a078218ec2571cfa0c7475f80a31d9a07fc3398a2f081e473494b8ec8863b00b41eb8adb1d9605d418e89bd1d92127c2198aca87af028c2da8ecc863b07840518ecd1d961abc920422f878a2a642c3891a81473b24117831d014607c41c98ec3072a3b146fa91f703c213e43e38e7c863b3b041ca83711d8908be11785870a823b1411785831d7e3b2c1c88df502ea3b0c27d8769093a448c23891950f1643548d7928f1d3908be765822f063a3b1448d844f070637d40ba80bd0b86163c1eb87b50a7624a22e1d36d11f1113e1cc831d845e3afc765839107ca37d40ba8ec3074601dc18e89bd089e0dec24a849911ee2b6c12286731cf9113e3d5874d11d207c45178e7c863b3b0c75f83a31d9600a47558e7d00ee14240fe831b8a7228bc33987430932113a117cebf0162007474e831b07220f7c6fa8ec3006e)) (q (ReplayFast.packedGroup 6 0x103c0b8c4e902e105f66968d950bbe121a0b8c093009a046c33981fd1865028e049804d068a046c69480a310420d3469a41638126046c0af816518bd050625787308243024c00784af17060f7c1ee8121028e05c40dc87308243024c0078b8307ba0f7c25884af179224941238b8b13fe2b4a049c09302c604840268345006e17840a0915b1706003c1ef801900da17840a3839f0a160d1c3c490b721660d7410141638242024c0a0804d068a00dc9508487073e177c696414181260484007804d068a00dc25984af086210dc24384890d8e1af40c1818d241621d41ef83dd0bfa248c5e287cd048e20f45c440938242003c01b84b5096212bc5d1809307ba17f45e48037096212bc6d084b3178610dc25a8ba311a614dc5e5860715462ee45694093896212bc2598bc3006e3684090811b0126439c6c68dbf21720502049c4b1095e12d45d1800f006e024c1ef83dd124a2f241238ad31716335403641419a062e3c86881f482432e0c0a0800f006e12c425783ab02420e0c6d08da316ed048601b812107063682090c00f0756050407681630706003c1d5814103b612c425788d3070e42d4231818d030a04843344163806e17c4258817d0d6e12bc22d88e508ba1b1c0c6848b02c5076e076800f006e17c4258817d0d6e12bc21884370282439c5c183ab03b6116c22e86c7031a122c5bb8163979615244cd41418bfe1cf2063c00f07ba2e0a007c163001e013401b84b1096612bc12588a90572050442b86a5068e22bc4528d910f161eec1f783f11ac2173c06388c11a5a42e4981843721ce494c5e14141857225b4026811b096212bc0b28140868f10c42f0887c857325b40268411114a058c007840f24f9092e0268345235105060a084a682c7013408d84b1095e13ec4b6841f02c22334891404d823600dc0268a4502c6003c9358037096212bc207842d12da347c4524163806e29141c7839524d6438c20782b90496058c63242b9896212bc6c98c4b1a3e361a125cc7f171d07f6653834d191d058e6f0834d1b31013608d804d02c6356412587a703f9092e6a987c11a9a00dc21b842918860ae46a44163809a103c6a9811b006e12c425781630fb2129c0b08c43086e35320b1c163023501361258d59023601340b1c7492302320a026c7d9049635646a9811b02c634e4641851909ee12d4259803503aa01343a1874b197e1e5c38c8ac106b6343400488cb0a3213dc25a84b3006a08040e6804d0e861d2c65f87970e324b7c1ad90e118850ae620a8baa83fb07f44d041638496354c4d0811b006e35640b18d25073e125c15c869b0d421c1215cc9a1006e21ec24b424b823626841c88c5a84070e2c35a84df09820f0c4a1842908de11fc2764163896212bc0b2868f0951046e01b811b17c6058c5228c0083eb176c06b886082c70dbc4558c1d02c6309c01b811b17c610dc2da87a9181a308425a8c0708d601541d58411240a00b45cf416382c600dc08d8be3184210440fa8c1682c7058c08d8be3006e07d695c844d06de301a0b1c0370a16046c5f18437096a12c42598c170f861e2c3cb90d50f760fbc6b083f109a2133c2e78bf500160de40e5920d262e0d6c60685310c36192c3368705180d046e4558037096a12c408d840f02c6300401d81f5184e0e446068c1d0852305c5d587bf0f821e943c8837909920d1a0fac163180200ec08d840f006e205c3c587bb1756305c2148c1c82c7046c2078037085a305c5d587bf0f4a058c60688ab18ea0e546134163871e22aa08dc11b180e058c1b78c0082c749ac01b411b983a308401b84b3095e49ac600841f02361e2c3dd8bab182e11345d84037806e308401b824b17c6058c61382b9040607d42108b97071e3032125c0370496305c0b18c2703ea330c610424b857200dc0b18c27040607d425884af071e3084606868918ea30743d3824b0fb2055425442b9806e30040fa8037184210746b981f50a0a00dc0b18c2718421cd472b4203806e22aa0a0c7d90f22228a01bc16303ea00dc454896d115e0504007842102c2322c3ef41418282229434488b719b626820a0ccc312d900de101814103ea0ae401b84ff068e1e443ec8e570f2a1d348c08ca68283080c15c81f50282105c1c7838101da10aa1c0c141082e0e3c6c98423189610bc1c08d8c8857323c6c98c4b1cae253c3ef44238282080c15c81f50846361c5ed87bf0fae395c6c94423871e105e10182b903ea320c6a98e570fba1d345164141840607d415c84ff096a15146d987ab21aa1c6c3a688070282320c6018947048a15a20a0c4b51b661e9c3ec8e570f822f6c6e18ca7096a36cc3d5874d0e3600d43ef928d18be05540a04203857207d425a8423082e2e6c1018d52882f10ac21181f50572058c6a980371a8e370c6a9839f082e12961b78d748857108c15c84b50407329c8c0874321aa36cc1014423881e07d415c84ff096a1a2420e84130842108c1c08d49071e36746c34423883a1a2427f84b51a9a0e3c6ce8d8c87030ae40fa868909fe12d41c0842b094a0e3c21144a5896a0e3c93784d91e8e36746b1442b82c634e420b839e87031a2427f838124fa310a1c0c38f096a0e04211cd9d18950e0625a804324de136426e857908a20e046ce8c8e870312d401a8d9d009a33141258053105a4b7c5ac8a18869b01dc25a84b1174e) (q (ReplayFast.packedGroup 6 0x5ec871926b081e0e3c14f80d10066140c387874b0e8e315c40481610eb23ffa14fc29f1e49099e2f8838f072a05ec06882671c7a4004019901902c24a3438c874b0fbe3caa133c17b01a20ab471d8fff0066151479485b504cd0ab61568e3306ce1c643a587df1e410d9e0b080330842025400691f51e410ab634484ff21b2203440787190e9a1f7c704816100664a3213fc16104fd0a7e06880cf1e5238245b1871f1e4105ee1ca901d01a2406c3018f2d03fe0e3c8018a911c7d03460bd8ead06de3adc75780d1053e0e7a0bdce7b03fe37cc75c82ad1d660d9c75d817b071e3ac214fce7b055a3acc14f851f0d3e19ca14fc51f053d0ab61b98ead078a0eb2068c06903e20d9c75680d106e63aca0d8c879050103461c88eb11cf637cc03b8eb91d5a142451786730a721d0c3a2840f082222e4156849921aa1c0c75a850b0d4a4a3c1bf92871d36133431c8221036203421b3c39507590a7e69e80550756125c75c8367053e104475a43ad89d20eb475983710faa3aba1d6c0b1075a3aec00e8df31d360a4473d43ad9d663adc8fb81e11be63ae42dc880f0e9a251c73d4237942a1d4411b8a9e86c30f4c9524341a5de0f92191c42b06c20ee41a080690516414c01683b1040e014c116920500ca0bd48a2804106461c2c3d0844d08de3d0422143618856495414580690682414c5f8802d076243c41a0846d051601a41eb83b903e216ac0b1920500ca3134020853f09ce35dc4648361075910ae2c383b887af1d5c1eb43b98516414c984834180d20a2c01680190dee10dc1a084e709b2369c2f185df07721bdc1458342868310ac2c38455051610dc034891d08b607941a0445b885600b400c828b0036058c37b845507ba137c26a8da719ca0f1443d84650385115609f842a886f0a2c034802d08634b7c103442b8dee00b400c828b104e35c42e2859f11aa10ac2188a3b189910c6145925500d210c467d842b104e35c401680190dee17142cf88d525ce168c4ce8175123a0bd41248831079910c614586f7133a0d0c034442b8dee1a4a211d0970d1642621dcc91d0491040e0db817502060ee220bc41317750c6e2848077063510561ef881c812302c44a4809087fb114423343f991ca17849ce43638a4e0d8c1fe802e87e3013c1e143d7805a36021d6c67307590ed67b4867320d10ebe82c8f590e7619ca1d6c70120d10de6183895f06190d7600b8a6686b708b4556434d8f6211ba0b5c16b044d0c061ee85a307060ed4226873885f340e481e90351e6609e601c827885e713d4624427f8a2e1c4c946427998261d2c39187430f762124627849b21d505ae3c18a4f0abe285c2f74105807e48140b5810484c70ebc0574261821e2c2c78389f1049e3bf20bbc1cb0f6a03040618b7b0a21042600b912f04ae27f2070c2a500d1005e35280e10d421a6c00b86d9155e0b1c6ef80252391005e070860b02c61a6c352825d0212178c35090b924f6499c131817715fa0bdc00b801f109e431c0f5d3ed273503862f180e104c6007c93382f30d421a6c157883b0c3d038607081db04fe09e430f40e18d42178c34d807904c21b3c132801f01c207ac65e82fd0239098617b811c833711b412e8466821347dc0cd802d02121a84352869b07420f7c1cf82610c5a193c44a85570ffa2502130c6a10212178c0e5846d08de18dc663861103b6155c493410982121a94428846f24ce0bcc65c85e304c60bdc35282c704c2009417c82b7154a05dc85c869b04ba13b49f683010c65098693382f30d42178c131801f02ee49ec352869b0396451412e860b09da1ad41e641098bc61f44352810924f61ed20cdc6a502130424308860b08dd042608483a1073e1a8434d85e3039609841a6819b06b61b620cdc1cb0bc61a6c3508109073e09841a683a103360d6e62883e48337066c130c5e30762098a084c5e306b6098408481db0d421a6c22a827f0c3d04261bc85e306b60994012810906b90e067939013202a38e40bd8ffc86f3178c28786a1039633421adc35b0bc6143c0e58c511fb10d7628781cb0d6a349c622435b85ee0bcc55d41eb8a3a07aa1a6c6b5070a3c22180c5e303960eb4693850f0d6905c6016801918a1005600a8cf882af055c103416382e2058c907913106010d0e103805310750c062c18aba833711b431b81da801f003c0cd4107801e041a08cc00f02310ae6007894c834b003c0d2424b801e49720c0c00f0301080e007871083fb003c39b41f5801e1fd20edc6a10d36083a0b1c1db1fb2058a0edd20f023905f637885fa82c7483c0b14171836e05c4069867f02e505c6016830102c744c464d41418cb62232090c0c501522a2208dd3f71511031e54985e707ae3bea051c5b51cd1024e08e91c2809b49dc7e340379ef24a6a007c567095e12c401b81211402003c25a8ba3009a028c1ef892515a60f745e48093068a058c1cf88210b1e08841a18cef1b2608fc51240a3896212bc01b8121140212d45d18093001e013408d83df07ba24945e482450ce605c405181611865028e00784b1095e12d401b8ba3075612940264037818e00dc00784b5095e0f7c5a240378242003c0268345006e12cc257814107ca0e0c1cf850b02fa26f456887cd02c6121c05185e107f21a9430985910c561be42a8417d801e0f94026834507060e7c2c7803702fa) (ReplayFast.packedGroup 6 0xb400c831b06c2167c1e983db09b6335c5df43db8d921bdc016864f177a01ac21383b109b2143420585c71f7e0e3c8ca83d7a75a46ac2be43d386c213bc1e9802d21e204742c388fa87a712e417c84ef06362f3c2d5863907a600e401a8def10e6146c27e853d10061d3422043d389720be41b08b1f0b3e00b400c86f70c9e3254035876f1a8243c42868693062a08b462681bd0afa306430043b99c3200cc74643618dee0d842e243ad9d0e00cc70943ab9c1a00cc7404381807214ca1b0c4b905f20e5407f431b8c521bdc2d0820f01fe0e544ce42f99b0a382c0198e7e80cf11b403342cb8162252404742b3a63a2b82153c415057d086e1db81fb83f64a6410d41fba48a07ec2748a40843707ec0168b6483f707ec65d802d0436095c17782fb021e08be29b822e84ff0f14090421b83f6130c1778fe1054e491465d802d04fe25f44c0893312e20f4c10d427f835e08bc1b087e50e5209fc16582f9089e158415942f9948e34ec59042cb939e34ec4d6427f947234ec587422f93be2cb45b682b311ba20d20fdc1fb248a08da0fdc069054a00b454f8a9d07a6281a081c1fb020610e48fb831a8207040c0fd8435045e01a40f88f35208a411c72290430b6a302a106d25907c9040e18d8199041a09fc11781fb081e109c27481031a821f5402882f90b8e0b2a17cc3e5133a495432f93ad0efd040e0fd820d04fe01a40308103045e1abc27484270332103c02080d315120be41c7822d217a04d2165c91b05f1083610682ad910601aa106c1fb041a109c21a91f704fe08bc02080d315120b2c034838f00c242f415642cb833240f472182cb207640d481c868909fe268a156c1fb041a10d40ba802d0162066411791f70d5e109c15687530b6a410472490ad20650ab68248e47070240c2106c1fb055a10e4117820c855b01a40fd840f045e0ab421681f10332411479a903f10e213dc9ea438189ee16d42fa420da08641147228f35208e36e4106800084ff0e0413f8041071e0f7c1268064870308bc9d6437f8ea614dc2f4427f845e09fa1b3c36707821f145fd436782ea1abc3ab822d040e04d42e643578a0625da18dc35b045f0c6c1178393072a0104657825700c90d1e6578c3500ca008497f89cb0c5e2f5a18dc22f0b0e1e341a381fb081e0e541c98435084e36ac617822f872a07ec1ab843506ce08bc3c6831a845f0d9c0fd8357086a0e54016822f06350d9e1ab91f70a1a0d9c2d183ec86cf0e4c1ca8b990faa0eea1abc393072a14341ab837f155a29141f6836686ff0d5c1ca878d206d0d9e6578b9924090d5e5568347005a0e4c1ca88c70e72334a1a3c395206d0c6e0ba894a8587043c4be8b3d0dca2d5a156cdb914450a7e675835683f707ec0cc8041095605d411693ec84ff296c2e3822d153d07ee036806904ea01049b441918322304a005c761219209ac0fd88d700162782126c05507e1065e3718196843314ac30f41f782460f020cec525106d02f665087c88003000405e839500d207c413f40bd8c3e3c9c0008fef017a405452a92e906de28bc7fb87470a3e20242808ffc817b019c11b861f03e200047f78f271c720e447fe819d202500060009007017a38e205cccaf1a8100060fb91011fde00048038067023a16f447c91c30b96478c37988f7072602e447e89bd00ce404c8d5849311e907de000900700ce40542d985c711f10006016800083a7008454440679e4e019c058861f14aa38e427e935f03aa2dd47ca874b0e8e00743dc875f1012405497482190ad6093420a8b252742401c1d183da80cf3c9c03381f7072a29541c88fef150a38e47fe901314f2142429c841f03a507de0338587000344040008fee80cf019c7f791011e4e019c7f7901514aa28bc3a388090c3e08643ac829e80cf0ab413f81f100ce07da10ccff706e2401c13f82be83a710740b280d1202e0d1c7f2419d863618c415f400180d2401c2de8e390082074c49e82ad1b36431c0ce8a890002047456d89bd05b62b5424a90128003401c0e98041218e2a2449e819d0432000480a4219a00e16f40e983930b1e08645da82c28003401c0e98041218e2a2449e819d0b7a000440691030ad63ff433d838305871d4c8094001874602f438c87550f7200046d983db1ffa0e0c809849516bd0ab680383710faa3fda14fc51f1ff9099e20d875682bb0574383854304cd046686b8174820f4ddc54540f781123592024c049128d03d671d8e371c7e09e470440b9a59223c204ac959158e2b22039c3a1277e39ac01a81cd213647343a587190e8643246db909901ea010405c81e102c2209404a80b1016600240398065020e014c4f08f868173425405c80d981b201b207ace6b213200d49df81cd0e961c8c38c80f703c2058404a800d01e903de84d8e6b21324efc01a81cd0b6a1d1c404856b239a171c1d080f70946425406c893a81ef4efc05c909b0b6a03da05cc43501722e3207bc5c7133102e684d8e6b128e0a2c01a90950e8e20243a587190e461d0c3dd8435084e362c0f0908f019e36dc84c812902c2209467f83f301ee02cc05c84770231094e3b2825284ff0e3c1c04267827206043bc82c283d307fc27e863c80af015c0a381e882f703441ca826702f6438c935840f071e0a7c01c82ad1c7a40048089019019e09fa156c26702f601042198e3904ce))))) (q (q (q (ReplayFast.packedGroup 6 0xe041938d5b039e0bf4177810f045e37fa0e7c8d109d201a4673886b039e1d1c40487490fee043c152892b056211bc13d840f0ce611d45b8829c864f0c9c116438180520b6212cc1fb04b200a464d425991a201a443580790f8a096454f8b7109d2309212cc39b125e11b495693051a4611ba10fc4e704b2087a1b3c0cf08e6145c3cc429d92fa2c7414e8b64820b0ec4082435996420d6458d436180e63d7a1acc9cf141e2c3a198c065049a0f9218dcabd047a041a182cb7b0a2a1eca181c6bf024200b494c92d483470a5c0d142f98b16196217bca0315dd08065bc828f133d064670b8e751c0239bc100819085b71bbc21242d995760b2e0fd9370859318fc7af429d852e344a14dc3c507a50a664f588de84f3104c13c42638182098a0bcc4e502f10a3625c82f884bf06b414e416b885205aa12ec1fb0edd083e3678358826b04d411b420d838e0cc20f1c987078d077e61d88b283bb0d143c7419b928a083a069c0d305b105e626a8a4882d7065442e405183921562009c069086200640a9803f051648140288055071a004c0b1883d26e215cc2bf894308da13bc3484153886a30fa0a8c1fb11590526009803f0c8104ee3709246816f0fac05b412183f64bba05dc7170595025e1828163060501f62b8880080bb0a6c7c4403d99aa1d7201cc2e3029100ae77d90a71ece4d6c8334025804a00f401a8e4e804b269479c401f89b616942d388d4800b017425c82f9000e47dc0028031004a0d3c26a84d709ba337c6ab8299007200ac168839d1dee007c1c1878c803f0d3c26e84910f1a01f400f88e880fb302469783b0807301f401c80351c0101f670b80331d1500ae01884b905f200140038025055a0e3c1a784dd23ee355c26a861f07be01a4030836908ce379c2e181ee804b017425c82f9000e47dc00280310c7211942138cdf1aae066c03e8487073a01a40f8809725da02ec016861f0186491403081c71a32065c113811b0056009208dc0c10186187c0f6891f143209f43d940bba3ee337c1ce820d012f0f7c1268d4080fb001c23284b905f201748fb800519be0e3c1688ef70f1a01f43ab861e80fb0f4c1e080ad1a81017625c82f9000e47dc0028031072a30fc1c982d112a6337c1dd878d0dee1482002c005000f0e0458f4005863612e417c8031000a01940038393072a32bc48d82d0800f12e417c80050ede01ac878803100ca0ec4328864f0236001c090805d0c0230640a98fbf0af90176002876f037a001e25c82f90c9e00143b7811b000e00c487880190faa2ac403283b10c9213a418d84ef0c720174233807d05a2246c65781e30b4e0d24364816b0b9901f625c82f90062001487887d502c60c6c277828b25ca025c2d284eb0d21017625c82f90236180445f802b0176017401a81dd075a0eac1dc80a11d1624242ea85190ffe17e2015c03900660eb41d583b90142386c2ea85190b6a1fc2002c4b905f200c40fd806900c200ac1ca80c3000a058c68c8b910231001625c82f90c9e07ec015839502360304061806900c2192432884e9000e0c6c27780310c7204841138b9104be00141838a8d0fde494c924838f1562119c2078025007200cc1dc89091c36385c5388e0e804b12e417c80bb004a00d402ece031c021a240a8402583ba1d4c74540058056030c06084b905f2193c0fd8395023613bc3288121044e097c32484e9000e0c6c00286390cf61a9c63982f70aba14d4956807d0ca60094232805d027602ec0a88035075a0eac1dc8e8b09a63a0a0a8cded074e37c209dcb87007216d41dc412190c60c3208dc6af02ea013e1168196805712e417c81fb00d2018432486510c9e001c18d84ef00620b446cd802b08ca430c090878d030e077c1cb8393070e013c9d68366809f22cc1138b9111f60d6429a402b8c9219443278007063612e417c834f09ae30fc0fd884505a2119c08d84630056218c63583148057065c1168227151a0e741468534800f01a400384b905f2109c5de850d09b214a418d803100560ec4032840b009e04ec16883cb123504ee32786511f7e025c1c783e5232e1b241eb402b89720be40038bbd09ba1364213803100c200ac06180c101c6206435d819e80570aac00384b905f2109c5de850d09ae135429486510c9e0f9c18d828b05a20f4c3648aab030e06dc3c692ff07961a9c9d682e309220b2488a8178800f0f9c18d84b905f20a2c018836121c63484015800700d20154155806502a20b44090878d036e24b416d85bd13be2cf409d8b5e832f2244186810282a30e5406180c1032e038c30e8d2f02a1001e01584b905f20d848718d21063600c40038a2b0c5606140ca820f00d21be412e8395012e24740cb83e302a32a3464d4007805612e417c836121c6348418d84ef0062001c10786f904ba0e5404b80c3018201a407187b302a2065e5c88a4282a3018430e8d2f16f62a342be8aac800f1afc01584b905f20d8418d803104ba001c04bc3b10032065c1f2400789de030c060806900c2038c3d9809702a2001c0a5857d01a509761b082d104ba0f4e3e28a8884bb0b441b0831b00620064263891a805712e417c836121c6348418d8c6f0c5618a4015825d07260e54168929107761e32015c4b905f20d848718c6f0c5626d437885e5080a00ac3788d831f7d0d8625c82f921c6136a18dc4b905f2) (ReplayFast.packedGroup 6 0x54c1c980bb1cc2397c7078e5d04f237e205dc50d069e103c5de815307260e5401480bb0416086c1198edd06e23b9a119c50718261d243fb823321063ffc31f8598846709e4837837120fd086e0f0908905fe4212105cf4f06e23d1205dc50d069e103c5de815307261f5400e80b101760a4411940bb9d063d547a8803302c2033c05d41ff8b061aa20e5c9d312660a3c4e741a1969212ea0cac2fb065d05e62e4930480b7016c113417592162d4411f8aee82e7188414b8642815b01b45c380d0815702b454a80ab0201053e2aa878327d2202a014c0290b0e00a42c18069029e0a944a88028829f00a40a3c02d2595051619f8102818f06fc0e28f188053031c3ae8093018e01a487882ab003211b423782cb058200a41a587d5177a15ec42a40c7818e212c07b414380c2018c33f80c104ea34bc35887fa818f007403480f7058200a42c782570726199c03190c7040a018442281fb028609fc544818717320e5c36080c71535050e1028d9b03f602c40a18f1111cd050e0f880b10712430c183919513dd04de7428dfb05223a8a07bc1fb13f9031e36782890396187412d86b4817313840f28178813f32c43368890812b1bc44ea4093805609740498583005607ec2c3828b046e0a943484093812a06e4419809305f605cc0a192ce812b0c940158093107a0e4c42581fb012a246c0f881fb1eb24204732909109fa14e40b091e91dd90256015883d0726212c0fd80b881270b2c015c02b0b1e16242bb90f716fa22b437a869d003201a410383b121e20414029851d005e13cc020811d0f62031c54b402b812600ac5a68069012624f40a2809f0056120c65b85910aa62e6412680f7030e02549028d81252207bc5478329155903de03480930056027c0a28cb70b22154c1268b99090603dc49e832b22321afc1d892051b0201940f780410732051c0c78195026e0e2c9e3846106ba10244ec8a12828f16442a98cb71732120c04a803704ce1f440cf4093812601a204ac6b5024630f2049c09f13561bec27284d509c2053c1c8839521d2060c0168ca920a603dc53a820a805701a401583930722148a015c0f7013e00ac04a839501263eea04ac0f70056027c7dd813f09c60e62015c09f02ea051449e802b232a2ed40c1814706160caa015c20700a601949028041088a02540154175927a051407b809f0ac200b410d88ad00c6018465b89ab0b220b8c2a98b990f1a05d41ca8b8d0cde2b9456e8ad7239625720bac02d135632dc2c8855317320da400e866f0a4603045378769012a17dc697414581ee027c26a850d0a1610ec2bf814518c6148a0a2c5cd171a227a07bc0f70a16195a07bd243030e29a400c86f9013e05d42a9854f0ae63c342a887770c560f0c433409f8af6163404f8a69003205d204fccd50b1a163c2c38145127a081c02981a101ee0e4404f834107ca1af419480630182379c39581fe813f03dc0d0814519aa16342c783df020a21a404f89d7005503de0d08145040e33542c6858f073203dc1c18c67041704140ffc869013e124401540f7964a03da0d0c20700a624f466a858d0b1e161c1c98395069e01041a3878d00ca4bbc6cd86bd091a06820a2c32d0d7a0cac0c183b719aa163c2c3814507260e543ea848d1086246c0d0c37f212105161db81450b1a163c2c3861f00a6481404f82b101a9051619686c10d7e0cac0c38185076e16342bd8587078a0e441988123007e3604111814503ae1d5c295881308be06c43178b0682eb1be417c4145907a163c20780c70d7205d441e858f018e103c6ca84f10ed60c8425f403b839e051401d875c828b46d4095c0f70342168c034803b0256081407f93090b2504ae07b81a10b4603fc0a2861e81ef04ac8da811d01fe05142c98323025646d408e85cb0de623440e785c7002603dc01d81ff1bae26f40af830d125507fe8da8cd2834300ec0e78aba825700ec0e7875c807b165437591c68077073c03581ff0256073c4cb803d23d203dc01d886b07ee1c3c3a5879303420a1466c41a1863e07fc31c81f10342164c095878711a2073c4cb91e901ee21ac1fb803d00761c3c3a48771054209a410380530df2191443b81db0d9a09ec207820a84f734b41d041ff834207fc0e7827b19aa4dc213dc1f1025600f44358c2511a1082e0f8812b0ce600f20ffc6fb124106860e7806b05560512095c12b238646d408e412b839e0ac207bc98306e609ea01ec1cf23d2260c0e7803d01ee163c1d040f7823a25fc9b8403d839e00f408e89bd0bd60c348e19370807b0e8446891b5039e004c014858f0b1a15ec13d803d01ee1d7442182b10706393c82d89db165d03de468886b03fe01a40e78013051a09ec48d904b1c9e350c19b812b122625f45a389df06aa03bc07b412b839e246c01485930ac20ec443581ff17fe1d243b8874321a6006429b85b10b76043c3ae831f2486213417787b705460a84110930302563e9424281a104da2c54059823f04160aec15e82b8807b46d401481cf007909ee4c183711d9d0966814822f847a2b9a0e7c06903e202c41d0801d039e2a241d088451b3601a40308063005a23443e280a925fe4fdc1c38079023a00a42c6893d19be30f401790db144d073e43583f71f4a4d7c6eb414591a201a45608079039e171c8e1888908da0abc4b48144839f09643ae825905b2)) (q (ReplayFast.packedGroup 6 0x7bc2d487810c3d0016303860f0196072403492450022005c003806100c6014452788d507be17f49308d2f000a187410a8070800b01a403180cb03920014028860f0c0e293c46a8061002217f469783df24c2450c9228017000e030406181ed00e22dec10981df05b901c618382d280a3014406783df00d2491497680710191033e06581c90022005c00380691466427c30e4051800a005c00382a6800b032c0e48011002e001c034806100c600b44408929000a0bd495685fd1a5d001600b8007005a01a40658881125201440088ce70c9a103c922863903e20304061872b060e00141678705076a0c3c46440cb8022089c44040718552079414f401181f2005c285839100d200a449e801d00c2018c1ef80110c3636542ef80710c96119c33c83cc80e303e428580170022186c31385df00d2018c0308391005224f443d866f07be0da400e8143019e491400380c101860fe418280fa80230f7c07c839100d200a449e801d00c2018c06080c30c0e01c407c8069248a142c00e840f0182030c0168017072200a449e81430e56033c07280070be2018403181f1217a10f4232864b0c8a00443f580fb01a60c14171865d000a04246ec84fd03a219cc3a580cb1c610426016886503962e1449640fb860e0cfc1ff8beb10ca072c3f984950942080207cc0170a160e440348029127a0074003806100c603040618617048635dc90485e107be050c1b4872b10d211b433c894280e310a4071875b0ff621b40389260819f0e440348029127a0074031862d110e059c2f18176802f005c0348029127a11ec067801700d21a6401480978de20d0a00bc06900c6033c306824102a2030406181630e56271c00b809f0d36009e9f68198802f01a403180cf0c1a09044e383df00d2018c067860d04821bc40a88163073e1ab400b80970f0620e433b802716f5033e06780f9158204240a882af0d0603ec171802d01fb043c29b82c281f7030406181630e5611b41ad40f9819e030406181630e5601a401683df10fe095c1138207138e217c0bd830303b503d68a2817a819f033c30480690052055a067c163019e01a40318241138d033e30c806900c6090406080c30e5601841ef836908de07aa065c719003a0e4404840bb805a259a008c3df00d2018406080c306d201c400840b5805a2a7c29b82b2809f00b4058837f01f5001e05d806900c60e5428790c7148a001c0fd804f00a2089c08c8196809f143c1ef800703f600b430a86fd0ab5001e05d80b500d2143c1ef90e323ee24f400382d7024a35da003c00700d2018c030893d0186291468c819724860f52003c50f00d2018c03080c3148a24f468c804f21c60e3c85e80b523ee0e5401680cb0c2a173c003837f214a41e4843847d1ecd013e1ca83b7009d02ee05a850f072a438c8fb8a4509be139416b80bb048608b4065c069248a018c03080c31a320f7c1c780c1078a00b4171830716f605343da8bcd0222032c1458ce920524c3c376872d12f5032e034924502f603260168d33078a33a412c823d051e258205dc06900c6018427280c3148a346405d40b580d2018c1ef8a4500c2030c4d983691a3202d405dc243248a065a05ac06900c6143c86383df25da26cc8fb806106d20d8c0618a451a320e3c060814d04864914047c307028901c61ef92ed0a4e063403891f721c6117a038c3df09ca01a402a806309be020c295839f008b00a430f4003872a14340148153069e2ef420780bb000601dc0388035011e0114068850703a21d1438187490fee1d0c86a8c0f0c7e134426785d50a7a0df41e48eea808b01c404781530a1a2ef41a7840f01760e540018077067201040148c130e861d2c3a4874521aa1c8c38c87f70e06011405a889b01620ab205ac507211a403c607863f09a2133c29e83c906f9011660987490fee1d0c01a81bf0052175413c80cf0dfe011403280b1003a0a446078f96811f054c2868bbd069e103c05d8395000607840479099215a423a047c1530a1a2ef41a7840f0176000c19e80718176054c2868bbd069e103c00180711eda07848568f6480e301dc1ca83930a1a0d3c2078bbd02a601c47458e851d0e175423980b50f4e1f041f78447011e0dc474040b582a63a2c2868bbd1d0e11cc1ca8e8506f64a3c1d28e791d0200743ea4071872a0e4c286834f081e2ef401480711e523d6c7b1863f09f217540678599102a1eec1b883f31e9a111c047d0730fa901c601980770a1a0d3c2078bbd07260e54014816100e23c8c792888506ce033c62785170f7e1c4c3d2808f079e0dea038c161006601dc1ca850d069e103c5de90ad1eae326431f80710f561e9c3d187250e361fdc38180cb01fa03e40478c0f099603240d580b50ba2174c34285f3030216bc0fa40718a1a2ef41ca8393069e3d5c02083711e92254c3ea802d003a3c5c42c83a30461000e01480031c1237b46678e171c36384c27c85990baa0bca001c029000639d40f08e3f1ce211cc06784fd1376270c3a1856d21aa1eec081928f19da38a4038801d0aaa088416390f10439000e014850701ea03447008dfd0c7e17542398417102a206c3dd874d07ea000c0e640f58a0e00a407a820b0c7e0642105cc130e8a1c0c3a487f70e8643541ca850d04f2398c31f8c0f099619ec34685f3020616ac1e48ab310b2389a05dc50d177a) (ReplayFast.packedGroup 6 0xe60589327243a2c3c44b89cf1642044c08a8d370ce203c4025402f821e00b478293530d023bf414b88ed0b2e2c3c1ac87e10c76092a015c02d1aa1009e00883df004e00bc02786ef036a019c8a2802b0071019e013804f13d201a4008893d000e0f1498782e3045202f42c78318809f25ec017c02713d201a4008893d07be00b40d6906500ce00ac0178b1b02de1ca43c2804f1612097c5e9404f800e01a41718229017a163c50e402f87be00444f4802720ca019c0158069127a001c1e286ef261e4c9c1718229017a163c1754027805a2cf44f4801107be009c01580671056100c3758597005e06bc5998a5d166d00be4c989890f5e262a015c36500d201846b487a1024e21bc0bb402792e645141e28b3b0dd64e3200bcce308da00ac11340118052001c11380f6800f00740e4800500d20304061802d000e0e3c00880e30c3a02044298111004e005c54f802f02c605444c38a3113521db44f58c6f01064e1a017c02d002e2a7c0038011018601a40e480c101c618744298027071e00740308063005e07ec1958f6b021a379c0278769085e3462017c02d002e2a7c0038011018601a40e480c101c618744298027022200740308063078a1db44f58a090dd604b408680ed094234bc4d44017800e0044061806903920304071861d10a6009c00e8005002e00bc0388d21149a2a32038c1c9000e0044017806901860304071861d002e0e3c0a68853010200740028063011e1abc51882e301be013c038840d024e0abc07a4071805a0fec07e404f958a431a017c06900c2018c0618cdb1a31005e003838f00d2072406180c10022038c30e8853004e0074030806303f622b4921812119aa1af46f3804e8023001c1c7801d03920014034806100c60304061802d217a004400b802f115a01c466a872b02da10fc5a88491021901c600b802f00d222b40088007071e018c0e48061217a00740168a9f0daa0432017c011000a005c32b80070182030c017816300e1020e0868495156e041a038c72b02da10fc45d817a805f004400280170cae00b401790af000100be0088017000a195c000802d000e0e3c03480630392018485e801d25aa064c08640178182030c034806300c2072400380171a320d4c65080ed02fe0b8c3da816303f60a2c008838f217a0d1400283c500e2348426d802f03360d4436d83750f3e1e7439787e7026202ec98784bd131a2652038c0690392005c65087b50222018c03080c3000e3464076817f05c6058c0fd8011071e42f410480c1005a2e0415790e700e2047410b407182c607ec14583df01860f1401691ff058600b403880bb261e262c4c9898914a2258a038c133026227e450887270dbe1dd4396918b1715005e0fd8069000a0044003838f00c6072403090bd0182030c041825705c60a2c1e2872b02da10fc5504011800e0e3c03480630392018485e83df003a001406080c3078a0b7c0388349146a34bc008828b03f62b040d3808304ae0b8c05a80a108ca0aa42be8b7b0f6a044401680168143030c060806900c60f7c16f801103f6028205ac1e301431dec157408383f60a2c00e80050182030c1e2802d153e1db44f581350dd646fc357811106390046003801d071e01c451a817b039201a403080631a5e030c06083df05be0f1430f81d7002211b46d18209228a281c456832b05de0982008c61f000e00741c78071146a05ec0e4806900c2018c6978349217a0f7c00283c5005a4914232817d034e046c0cb89c5151a3fcc13b86db143600e40088ce880e3030c060806900c60f7c16f81c908de119c558806f00d211bc922800500c6030406186d3016226fc050818b025d00be47282a90dad009e21383fc800f030c060806900c601840034017a05233a4376872d007100461478258800f0f7c00e81c9073e00bc982847f0b910016034806100c603040618017000e004400282431aee009c0e3807107be0e7c04280830e4100be1ef839f010a4c1401780e318f501c600b80070022009c56080050c2e103c121806900c207c40168227082a07bc663846d23f20ed2028c22713f9009e00b80050c2e103c6bb82430022001c034806100c607c406080c3078a00b430f828b03f60abc013892f153e0f7c1cf86fd02824984041855b198e1ed43ad846d022210f41da80ed0b6e27ac45e876c804f001400b86170022001c034806100c6030c0e480271a32427c08040278c3e07ec00280b50182030c39581c90c3e07ec00282af002e35dc008806900c2018c12b8a8d06f200bc17880e3023d00160088017000e0e7c013806900c6030406180510da60014327893d00c234bc00b887b0c8a4914008849700e20c1c5bd87b502d6494c1ef9305044d01c603480c1018608a404283e308cd009e03480630182030c02886d3000a193c49e80611a5e491400b830d1122009a028c069000a193c49e86450c96004400b8007078a11941ef839f0aae2354028820703ca070a028c017000e0014008839f07be10a4034806100c605e4113403992f625e44b08a5d12e9001603480630182030c00286d3002e21ec06581c9248a0044003806103e202c401c82a90d6618740378853024e4b641b58b27137e09cc02488c88073005c00283d110f6032c03492450022001c03081f1005a02c41ef9261164e339c464935d02aa01c401c80db059e))) (q (q (ReplayFast.packedGroup 6 0x34037855f0ec2202493484d1142e4ab412a8fd2804b001400b8009000e009499080051c2202c474288250e36203c55a8f5f23ee3d62012c005002e00242748007073a0b440588025026e07242af808500d2366c42285b50c3a1b440398a171b7900960028017001213a400382d1039a1d2c38c80b1104a16d43688e6b23ee399200bc4e9000a0d1400b80290741005e00b8069068a187c49e80250a56009c113879b006d009e002801d0741005e0028016804b001400b8b2527ee00940a48036804b00141a280170eae111c1fb802503ba19cc3c58f5f1d0a1eec20c83af0b3a3d5a012c345000a1cec2ce8128802f0d1401d401585520a1a005c0290e7d00260048007008613a45228015086a12ac00b800b000e13a40048017002a10d4522804309560e7401280272136425c7ae8a2d02ca1d24323877d00ea0bb47dc82b7045a452a013c015086a010c25585c7045a47e2012ce111cd2028c02c4017802a10d402184ab1e66005c81d8a5b00b1005e00a8435148a010c255903b207a1a2481c4015948a03540818a45005242547ac90930d1648ec02c400b983e108a004c0070012291400a882d01a900260038009001610d4522854d06c1002e52290948013001c27480090016005621a80d88017336c0148f592126422c2f8909101d62f92004c5f1000e00240f980d4801317c400384e919b6035421a8009018e3dcc7de8f191c563f4427c863f0a3600d419d85d5080e24dc0e887430a9a1d042b18fd4801317c406a843519b60b8c0e285d70016345c7bb8f231c6a401428d8507006a0cec06b81d11af21d0c3a38f110a9a09bc3b087411012135c8058a6b0a8e0adc7c981c10012011c804815d0c8d002e2f880d50c7e005c0878283002a387401a800a802f18fc08782831e1600561358207146d002e21a854d0bae141c0e887430c7e002c2038f850d123e0a008c07502b235f2003c007236a005c0088007044e00547c5839a802b08b4003401180523fb411a81f100763ce4103929b0eae09a43d08017063e004400a8e4f03aa2ae43a44015805218e48f7901e802300a401d82072536001c3ab87a1164a07940088019109a088c37490f1043e14c400a40178eba00460e78069004e081c49e8007002e095c0db818500222c9494d8025049200ac6758cdf1692017c1bc402b802e0614013802500d2081c94d8249164a001c010802b044e016c4af92aa805701a479c81f1000e095c72780b104420a447ce402580d2009c1038fed004a3ce40f881cd0e921dc4008802d253609a496a84030a6e08f41504027802e009479c8185002200b40038029125e2b041cd805b16e202147bd851b007607a450b86390a5a0aba00bc06900c23ce401680071c9e366c4228257018a075436280a500760da4592890109be149c30f8045062a24bc82e8535239a18e45c0401180d2001c0dd8f39016207c492281fb076e0bbc1fb801116e2088463040119fda00b49a9905908da46346714007800e41740148fed004e00bc54f80110a6e0c6a008c02b005e009c00b8011000e41740148053115a26ac82c81ef18c60d9416a402b802e001c015905c805f005c003905d005a00ae0099058804f005c008812b007e014c0e3811d0a561d5c9308c0901ba2c4a00bc017137a001c008811d1da6009c01580ff272603cc82c812b0eae119432a88f28057417401493091fd9009e0138017000e41740148011038e08dc874832b2486446435184831356024c015901f0a162744214853120b631743b4402b804e08dc921810e804f001c82e80291fda3ce476989bb0e921dc43a187bb002208dc00b89bd03e20474013831f238606ec01582a3054203cc1349059140e05d42328757025500ae08e800720ba00a47f68f391da626ec3a187bb004e470c54f81bb002e26f480f90f70dba4eac250905a804f061c7698017137a001c82e8011038e047414c803b01e603bc29592610eae41641df84470b3a415c1f985cf0baa14c482f4017800e41740148fed0646326c0b1800720ba00a411b9053132e3eec00ad01f021d004611b800720ba003e0148206800f15842e391f8800b01a40089245000e00140148050800b00b4002897d00d20044922898f12e500160088069248a27f40088017000a355c034809700d200449228a0b002e009c0028657127a018403180c3078a00b401c802b02961ed4088804b237e131469987e50fd21ca4017804f16462bac5888663001e18941368b170fb611945b3801513a5013e147822e80972cec173804a807300b4058896f16761bb448a402b80d200449228a0b002e009c003893d078a00e43da8ca1060e0cfc0158229022e158458d8b210cc22c6201cc011002e009c0038069127a49141e28111005602f417180391676012e432872c807301a449e811100c2018c1e2812d01da34ba017cb2102de2d02015ca0b005a0c1c19f82290ac20db43e58661237e2c841478b40804f001c0028d5700d224f45bd82e10f6a25ac30f4017802201a492289fd0022005c034893d000a355c0038b7b05c21ed413e861e802f004412b8069000a355c66f893d01860304359861d1e3a001c11380c1000e01a40089245010e0c1a008c00700d2018c06080c3078a0f7c00889e9004e22b4195812119aa0bbc36d84b70056005c08780b1005e034401c85371229) (ReplayFast.packedGroup 6 0x61400a40618b1a15ec014820701260004051923d00c2061c02f807d0141028e000800a81270004049800a814300a410391f700be00ea04dc05b198208ec17b409785923c8a048d3b512f9023e18b809b03f90096935839e803300640fc401580320092002c0050029023600c81a0810f00140fb4085800a05d2041c005020902060028dfe80270014009407d800a048a03dc0051a8101d600c8a0c80e700140574071800a11a2037c005076101ae00282b080cf00145a94065800a2c52031c0051219018600c87b680b70014651405980320fa202ac0190b15014e00c86b480a30014878404f80323252026c0051081012e002883e809300141f24047800a06f2022c0051209010e0028916807f00144834039800a240a01bc005122100d600288e080630014475402f800a23ba016c00511fd00ae00288e2804f00144874019800a0062012c6b500f2178430389ae8043000492c401f800209c40008d5e803b000492a400d805a01ac000899d003a1bdc00f800d0685007e000802d00d6495400e92e7003235c441392590b3e235423386f7133a0ec400f8a60803b0074016806b000218d200ec02d00d6081c00d83e1005a01ac0f882ad040e014c0328031240a000492a8021064645144159309044e08b44e3862306f20b6c8d9801d278d008667380d1057e376423781d1081e1d2c53d8673090238c200fc3431e821e8200ecb270646044400d83c5005a4e6c085882b1186100c25680b3062e069200dc0010b8d003e1d980018002003c00d80030075006e014802d0002003c15688d0801f161c0078395000200a415f83910b06024c593832314de26f43b48165232a0c2406d400f8b0e003c1ca802d00260a340148069040e0e440f885c10b7e00042d5857f0b0615cc00d851319ee007c79f8b5d209e3e847298ff1037e00742a5807b011a13f40f482b50e8624dc31c83ff21aa1eec553807d15524a3c42c835d081e418c05b804c803f007c7688feb0042393200fc01f1c1638c46fb8e21064626ec3b4874308e2346a00fc01f1bb239fc010c3231585007e0f8801d02aa05843b48e9f08e230a4046401d83e213f429c401b8b8216fc0168019005215fc09f84e31b4e0d32007c02d072201a4009839519ee003c0f880010052160c00d89bd093a19cc1b78e0d02c23a0200dc3231bb2359c068400f851a00a4103800103e22d744988323137a0dbc0148001126217042df8f4d1cb23b8c7d384fb137619cc148874326b6103c07990d320fa01f4408863904761122000c069000200a434340018b06000401485a3008a14ac3ab800307ba470c07f91e30b0e0c0409f800f0bc61e848a286d50035003e0008069005a01142c185a307ba478c2c3852b027e0ec487886c30ae615fc3ab84530006167402a85610bde00741068892800701a40f88002800300b40358029003e0d9400783dd0001003e3ab800e800300a400f83650b0e053c000802d003202e487387a11ada17b401084f30aa6202c0c7867504c9008601485a30b961bcc0a791e30e9e32a428583a924321c2a000c069001e1d5c00090e7003d000622c852b00422c942d184570f8e0f748e1802900020c32010c0290b02007c2ba81b0803f00a494d8206803b00b400c835f015604041e08d1d088a4a4c221401ba0120dcc7f84015922e2444249890e801700143ae400186460002004c8fb044e084461840058036095c0128639003600240028d9b108a002c00e8227151246740548015004e007c3e280210eee0e1c87785350ca20014274802d24761d4c8528f6706ae39ca00fc22717221b042d285a7003e0fa41ce8bd7070e00ec50b820e804f373c1e5858517ad005600d8009002a002c5c8800500d22a24054919d1b36009c6e783cb15ee2f5c546848f08021872013c00500360024005801d15120a2c171802721de0e72013c0050036467400a8009005a12442de8b65170e25bc88a8aff1321007600d8009005a1e340058025003600144228069003a009c0108387070a081c50b82492535009e3bb86c111b20a4c1cd401d800a1f1442d803a8017006c002806900c2018c6cd8029003a0114015893d2336002c0744025803600140348063004a24f40178027008a0e4c01581cf070e002c94d4027805e0094013800500d201e400d8015001200d40e78a89070e0e1410c9291040e285c8164035800a01a40048845005a081c11392ad0abe0bd416392d5015a0d24140929b053500be002806900f2006c0e98008805700b400d878d0011000e8fb8002804b001403480790036005442280291582089c0048005005a00949568d06804b00940044027803616f40044025858e0abc296829a803700b454f89fd03f629a494c4017822604543864015837609fc004400da486061415580a713f61bec00c874f066618b40f3801519f6178c00d800d05de20bc418899d19a20f7430783cc801b047479d8abe8013001400b800700120034286839309d202c400e8137008212ac207802705a200940e640279c223d6c7a78baf1eae2ef47ac4025800a005c0048007001a00741c9850d00520b443a1874b21aa1c640488e671cb638d4712928f08e6398c8718bbd0e1239aa006c005002e13a400480b1001a39a47ae8ef116ea058484b400d800a13a4058839d004a399c7ad8291128e01247db87430e8e)) (q (ReplayFast.packedGroup 6 0x19948c582c5027a057c0d18db504a5005e009866d12310026003801300060c44008804300020034007802b1e6e1f843ba84a1000a013402586eb008a002409c82e911b6151c44c85650b5a092c01990770bb24ad406687130ec246ec3a0400780fa004a002c025000e00440028043130a004a002c00f002200140158013001a000c3388311008900160028833001500160088017005a004c9078025000e06e417d86f90ade490c02b8847007200c400281d91c3d005e087801100260004007802d062e165c01a81af047200c400581b919aa0bec52b82a5108e010c01c80270c420ef2008c01f003a00440098001001a003c0018af900320bf40878961048a4ca451487e50a82207c57386ab02e500460348013001e0004375800d002e043c7f0884d05c60bbc00e888b111e25844e68ae9094204e400880ef1131005e009800f03660004006801b19aa008499487e10fc61dd4399823f1116223c4e684a100462ba417480168047004c001831080370a94010800f0516004c00086eb0036008c41489fe8037000400784a1047e0004007801b15cd008e000823f1399007e3b38000802344b43f18733036600440788a58803744b43f287291b51005e83b8a59019a05a40198010802b005c53e80170002005400382470059005600a807d139a005e0058013000200540428001002e043c0078239047e06e4018803519aa295c0d7828b054a010c9a28038802f000400a800f0dd6003400e802f00560bec0ca80350ade0a2c9938038802b0054087800b002e00640094017802e000411f801f001e127c0d48001001a2d2c3f1873302aa103c00d8042803f005408780170016000400f802f05de213411c8030803f005c00ec23f0001006e022805b14b1005e00a810f14fa005c00c800a802f2be4000800d001e06a424f8b4b005a0054087840f0fc61ccc53e8247000e01a40aa884d05de0bdc52c8ae8802b14dc000c00d004a001c011800f0002006c0148017002a0bbc17d801d119e007a014c023000608b2000c025000e008c00c810f190203840004025863e002a00cc2fd0031000600080908047000454f40218002019a00fc00113bd00760008b2c803700045b64017800222c200ac0011169004e00093d080170004005400f80020202006c06b000300040344009808600dc015824f00890006007800100120084030801d001a0814028806f00ba004c0208075055d004e0048061002a011c006800100de08b4028805d010608141138021003607c400b92ad00ca157c15b82cd0026067c13486830cfa11b459388c92736075404d8743081e1d8433982511f89005e000839e802b0034000800900de014402e82050042018400e81f10b563134157853f09be01d4341932b008211b41b58b2711920b9483d400980120034154807880130004113822d0b3e0024028807b2392292c62682cd008e1802009c051147d0026000822d0d82017c1a1801b010616841138d3d0b3e168c03c825d00de002402880732392313416680470f66067c02c80130c9e00a4228804e8027026c9cd400f823a01840a340078016003c0058007002a274c0128972800f1c540038012802b00fc0318b3b004601c426287e70e3a027405f8089011605544b9803f1676008c0318071113a228400f86390dee005403481f100422bac2cf8a5d166e01646609251025a045c00b87730541009601f80631676008c03884c50fce1c7404e80bf07461f843d6889d114205540b18b41004a0c8c8f093d9127200cc08a8113031100960318b3b004601c4262803f0fce1c7404e80bf02aa0e8c0018b3d0092091401e80770c8e4c82011c6e70dc2043c0038b40803f018c4b98b41007e04ec08780e716221f843d6801b00062bac1ee8b33127e0074297896506ee2cdc1a881272791003e0078b328023128489687e3100a1ccc3f087750fda0f6437083130d2e41dc09c81690cc6093c04486950bae1d8c047820301320042003c069003e001c011800a800f000c0038c730a75007e001801f19360474010401f800e0aac0be4019800e07fc00c800700060252003c00723ee007c276802512fe0f74028844a804b001c00f87f90c9e1bc4196800a803f1814305805302e20124364800723ee01fc01d4007800e33ac00386050c1605c400cc25d0015001e305860d069e00643c0866b0d36058c306806d0006007c12e84bf013e0094003822a804b058c306801900da007c3c0806f066a13c400182730b6a2e1a00cc0190c1618348a1807f069e00ec30586050c1a26c402a800300920e14012407f8de21c14930877700fd021611f802a803f183400f89c1003318143058018803f007c04240198002006203fc60b011901f60018a1e805300a4998406580fe098a030c0011781017e000899c802b0004413401380f201a2003c0010c45000e001800127a1000e04980030a1600a400a80a31902056c6e086150bba090c5548069040e11b449a81ee800700a40518c8119aa00540018007021d000e00a809300d2028c000800300920e540098079072200a4177832b065a060c0c3846f0d7a0b743658086800f00042b08065104614dc5b688b1116a277c2cd8b2c8007000403580150052043c049846f081e13a404b86730006001a00ac0690b1a00a410380930002018466f805f033a002c0498029247a) (q (ReplayFast.packedGroup 1 0x22000c005002a0044009800f00021bac00680030016001c015800900320bf414a810f044a009c01a8209092a11e43f287e10e521dd43e78017008a) (ReplayFast.packedGroup 0 0x16000414580131902)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32198 : (runProg 6 (evenMask 217) (s32198,get4 s32198 0) p32198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h44 h52 h68 h70 h76 h82 h87 h88 h90 h100 h102 h110 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32198 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7665,(R u1 Z4 1)⟩,⟨(R u52 Z985 52),(R Z5183 u112 112),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2122,(R Z6063 u70 70),Z2122,Z2122⟩,⟨(R Z2990 u26 26),(R (R Z6897 u70 70) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4298 u22 22) u112 112),(R Z7798 u44 44),(R u65 Z237 65)⟩,⟨Z1388,(R (R Z5316 u22 22) u87 87),Z1388,Z1388⟩,⟨Z2339,(R Z6194 u82 82),Z2339,Z2339⟩,⟨Z3187,(R Z7044 u82 82),Z3187,Z3187⟩⟩,⟨⟨Z492,(R (R Z4809 u87 87) u112 112),Z492,Z492⟩,⟨Z1546,(R (R Z5484 u87 87) u112 112),Z1546,Z1546⟩,⟨(R u49 Z2547 49),(R Z6430 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z7169 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z5683 u112 112),Z1897,Z1897⟩,⟨Z2792,Z6600,Z2792,Z2792⟩,⟨Z3614,(R Z7378 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7690,(R u65 Z26 65)⟩,⟨Z1111,(R (R Z5204 u22 22) u112 112),Z1111,Z1111⟩,⟨Z2155,(R (R Z6087 u70 70) u110 110),Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z6936 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4379 u26 26) u90 90),(R Z7836 u44 44),(R u15 Z318 15)⟩,⟨(R Z1416 u26 26),(R (R (R Z5338 u22 22) u26 26) u90 90),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2364,(R (R Z6215 u44 44) u82 82),Z2364,Z2364⟩,⟨Z3216,Z7074,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z551 79),Z4882,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u24 Z1617 24),(R (R Z5520 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2610 49),Z6492,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7230 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z5051 u76 76) u112 112),Z758,Z758⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5824 u112 112),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u127 Z2837 127),Z6628,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,(R Z7449 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3995 u26 26) u90 90),Z7721,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1199 24),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2186,Z6130,Z2186,Z2186⟩,⟨(R u52 Z3089 52),(R Z6982 u70 70),(R u52 Z3089 52),(R u52 Z3089 52)⟩⟩,⟨⟨(R u68 Z386 68),Z4460,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1470,(R Z5390 u22 22),Z1470,Z1470⟩,⟨(R Z2477 u44 44),Z6256,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),Z7119,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4922 u76 76) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5541 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6540,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R Z7255 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5080 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2028,Z5852,Z2028,Z2028⟩,⟨Z2899,(R Z6656 u44 44),Z2899,Z2899⟩,⟨Z3703,Z7577,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4164,(R Z7754 u44 44),(R u68 Z173 68)⟩,⟨(R Z1283 u90 90),Z5266,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,(R Z6156 u110 110),Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R Z7015 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R Z5415 u22 22),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6302,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z7140 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),Z689,Z689⟩,⟨Z1810,(R (R Z5579 u26 26) u90 90),Z1810,Z1810⟩,⟨Z2753,Z6570,Z2753,Z2753⟩,⟨Z3553,(R (R Z7278 u44 44) u82 82),Z3553,Z3553⟩⟩,⟨⟨Z941,(R (R Z5113 u26 26) u90 90),Z941,Z941⟩,⟨Z2066,(R Z5938 u110 110),Z2066,Z2066⟩,⟨(R u113 Z2946 113),(R Z6695 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3758,Z7633,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R Z7669 u110 110),(R u1 Z8 1)⟩,⟨Z1023,(R Z5187 u112 112),Z1023,Z1023⟩,⟨Z2133,(R Z6068 u70 70),Z2133,Z2133⟩,⟨Z2997,(R (R Z6905 u70 70) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z249,(R Z4312 u22 22),(R Z7814 u110 110),Z249⟩,⟨Z1393,(R (R Z5324 u22 22) u87 87),Z1393,Z1393⟩,⟨(R Z2343 u110 110),(R Z6199 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3194,(R (R Z7048 u44 44) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4818 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1550,(R (R Z5504 u87 87) u112 112),Z1550,Z1550⟩,⟨(R u49 Z2551 49),Z6445,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R Z7180 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),(R Z5004 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1906 102),(R Z5739 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6608,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3620,Z7387,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R Z7700 u44 44),(R u65 Z30 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z5208 u26 26) u87 87) u90 90),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2165,(R Z6096 u70 70),Z2165,Z2165⟩,⟨(R u127 Z3049 127),(R Z6945 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4392 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1429,(R Z5346 u22 22),Z1429,Z1429⟩,⟨(R Z2372 u38 38),(R (R Z6220 u82 82) u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3225,Z7106,Z3225,Z3225⟩⟩,⟨⟨(R Z562 u76 76),(R Z4900 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1648,(R (R Z5527 u26 26) u90 90),Z1648,Z1648⟩,⟨(R u113 Z2635 113),Z6503,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R (R Z7234 u82 82) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z762 15),(R Z5057 u22 22),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2002,(R Z5833 u112 112),Z2002,Z2002⟩,⟨(R Z2855 u87 87),(R Z6634 u44 44),(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3668,Z7461,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4065 u26 26) u76 76) u90 90),(R Z7728 u110 110),(R u1 Z101 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5236,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R Z2212 u44 44),Z6136,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3107,(R Z6990 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z408 1),Z4656,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1479,(R (R Z5399 u22 22) u112 112),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6266,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R Z7123 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4933 u76 76) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1755 102),(R (R Z5564 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2717 49),Z6547,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3493,(R Z7259 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5085 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z2036 36),(R Z5863 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2909 u88 88),Z6671,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3716,Z7596,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R (R Z4254 u22 22) u87 87),(R Z7761 u44 44),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1341,Z5293,Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u112 112),Z6167,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3152 127),(R Z7020 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4768 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R (R (R Z5419 u26 26) u87 87) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6322,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z7151,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R (R Z4963 u76 76) u87 87),Z695,Z695⟩,⟨(R Z1814 u100 100),(R (R (R Z5583 u26 26) u90 90) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6576,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3575,(R (R Z7285 u44 44) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R Z965 u87 87),Z5124,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2084,(R (R Z6035 u70 70) u82 82),Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6710,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,Z7643,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7676,(R u1 Z18 1)⟩,⟨Z1057,Z5192,Z1057,Z1057⟩,⟨Z2141,(R Z6075 u70 70),Z2141,Z2141⟩,⟨Z3008,(R (R Z6910 u70 70) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4316 u26 26) u87 87) u90 90),(R (R Z7823 u44 44) u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨Z1401,(R (R (R Z5328 u22 22) u26 26) u90 90),Z1401,Z1401⟩,⟨Z2349,(R Z6204 u82 82),Z2349,Z2349⟩,⟨Z3198,Z7056,Z3198,Z3198⟩⟩,⟨⟨Z512,(R (R (R Z4822 u26 26) u90 90) u112 112),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5510 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6458,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3327,(R Z7187 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z5009 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1953 102),(R Z5748 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2801,(R Z6614 u110 110),Z2801,Z2801⟩,⟨Z3637,Z7426,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7708 u110 110),Z35⟩,⟨(R u24 Z1135 24),(R (R Z5218 u87 87) u112 112),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2172,(R Z6102 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3057 127),(R Z6972 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R (R Z4409 u26 26) u90 90),Z353,Z353⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5365 u22 22),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u110 110),Z7110,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4906 u76 76) u87 87),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1656 u88 88),(R (R Z5531 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u52 (R u36 Z2657 36) 52),Z6512,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,⟨Z3449,(R Z7239 u82 82),Z3449,Z3449⟩⟩,⟨⟨(R u15 Z766 15),Z5062,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2009,(R Z5839 u112 112),Z2009,Z2009⟩,⟨(R u52 (R u24 Z2866 24) 52),(R Z6640 u110 110),(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,⟨Z3684,Z7466,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4080 u76 76),Z7740,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1256 u26 26),(R Z5254 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2219,Z6143,Z2219,Z2219⟩,⟨Z3116,(R (R Z6996 u44 44) u70 70),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z421 1),Z4672,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1483,(R (R Z5404 u22 22) u112 112),Z1483,Z1483⟩,⟨(R u49 Z2518 49),(R Z6274 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z7129,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R (R Z5569 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6554 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z7266 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5103 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2040,Z5868,Z2040,Z2040⟩,⟨(R u49 Z2914 49),(R (R Z6676 u44 44) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3735,Z7612,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4270 u22 22),(R Z7772 u110 110),(R u1 Z195 1)⟩,⟨Z1364,(R Z5307 u112 112),Z1364,Z1364⟩,⟨Z2295,(R Z6174 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z7026 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z470,(R Z4788 u22 22),Z470,Z470⟩,⟨Z1529,(R (R (R Z5426 u26 26) u87 87) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2539 113),(R Z6336 u110 110),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3291 127),Z7156,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z4967 u26 26) u76 76) u90 90),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5605,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2781,(R Z6584 u44 44),Z2781,Z2781⟩,⟨Z3585,Z7299,Z3585,Z3585⟩⟩,⟨⟨Z970,Z5167,Z970,Z970⟩,⟨Z2105,(R Z6042 u70 70),Z2105,Z2105⟩,⟨Z2965,(R Z6888 u70 70),Z2965,Z2965⟩,⟨Z3769,(R Z7648 u110 110),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R Z7683 u110 110),(R u65 Z22 65)⟩,⟨(R Z1071 u87 87),(R Z5197 u22 22),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2145,(R Z6080 u70 70),Z2145,Z2145⟩,⟨(R Z3015 u90 90),(R (R Z6915 u70 70) u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4372 u26 26) u90 90),(R Z7829 u110 110),(R u15 Z305 15)⟩,⟨Z1411,(R (R (R Z5334 u22 22) u26 26) u90 90),Z1411,Z1411⟩,⟨Z2355,(R Z6209 u82 82),Z2355,Z2355⟩,⟨Z3208,Z7067,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),(R Z4855 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5516 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6467,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3378,(R Z7220 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R Z5039 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5752,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u63 Z2820 63),Z6623,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3649,Z7436,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u76 76),(R Z7714 u110 110),(R u1 Z43 1)⟩,⟨(R u24 Z1189 24),(R (R Z5223 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2182,Z6108,Z2182,Z2182⟩,⟨Z3071,(R (R Z6977 u44 44) u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4413 u26 26) u90 90),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1452,(R (R Z5369 u22 22) u112 112),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6246,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7114 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4917 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5537 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6535,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3462,(R Z7250 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z787 79),Z5071,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2022,(R Z5847 u112 112),Z2022,Z2022⟩,⟨(R u24 Z2875 24),Z6651,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3694,Z7472,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4116 u76 76),(R Z7749 u44 44),(R u65 Z127 65)⟩,⟨Z1274,Z5261,Z1274,Z1274⟩,⟨Z2230,(R Z6150 u44 44),Z2230,Z2230⟩,⟨(R Z3122 u116 116),(R (R Z7005 u70 70) u110 110),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4722,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,(R Z5411 u22 22),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6288,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z7133 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z680,(R (R (R Z4948 u22 22) u76 76) u112 112),Z680,Z680⟩,⟨Z1783,(R (R Z5575 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2739 113),Z6563,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3525,(R (R Z7273 u44 44) u82 82),Z3525,Z3525⟩⟩,⟨⟨Z922,(R (R Z5109 u26 26) u90 90),Z922,Z922⟩,⟨Z2050,Z5902,Z2050,Z2050⟩,⟨(R u49 Z2927 49),(R Z6686 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3746,Z7622,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4288 u22 22),(R (R Z7787 u44 44) u110 110),(R u1 Z212 1)⟩,⟨Z1371,Z5311,Z1371,Z1371⟩,⟨Z2316,(R Z6186 u82 82),Z2316,Z2316⟩,⟨Z3175,(R Z7038 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z482 u26 26),(R Z4796 u22 22),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1536,(R (R (R Z5430 u26 26) u87 87) u90 90),Z1536,Z1536⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6412,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨(R u127 Z3297 127),Z7162,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1892 u38 38),Z5646,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2788,Z6594,Z2788,Z2788⟩,⟨Z3595,(R Z7338 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u52 (R u24 Z977 24) 52),Z5175,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨Z2110,(R Z6055 u70 70),Z2110,Z2110⟩,⟨Z2986,(R Z6893 u70 70),Z2986,Z2986⟩,⟨Z3793,(R Z7656 u110 110),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,Z7666,(R u1 Z5 1)⟩,⟨(R u52 (R u24 Z988 24) 52),Z5184,(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨Z2125,(R Z6064 u70 70),Z2125,Z2125⟩,⟨(R Z2991 u26 26),(R Z6899 u70 70),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4300 u22 22) u112 112),(R Z7804 u110 110),(R u65 Z238 65)⟩,⟨Z1389,(R (R Z5319 u22 22) u87 87),Z1389,Z1389⟩,⟨Z2340,(R Z6195 u82 82),Z2340,Z2340⟩,⟨Z3188,(R Z7045 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z503,(R (R Z4813 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1547 u90 90),(R Z5485 u87 87),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2548 49),(R Z6431 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z7172,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R Z4980 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),(R Z5728 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),Z6602,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3615,(R Z7379 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7692 u44 44),(R u65 Z27 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5205 u22 22),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2156,(R (R Z6088 u70 70) u110 110),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z6938 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4380 u26 26) u90 90),(R Z7839 u110 110),(R u15 Z320 15)⟩,⟨(R Z1420 u26 26),(R (R (R Z5339 u22 22) u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2367,(R (R Z6216 u44 44) u82 82),Z2367,Z2367⟩,⟨Z3218,Z7075,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z555 79),(R Z4890 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R (R Z5521 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R Z7231 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5053 u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R Z5828 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6630,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3663,Z7453,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3996 u26 26) u90 90),(R (R Z7723 u44 44) u110 110),(R u65 Z70 65)⟩,⟨(R u24 Z1200 24),(R (R Z5232 u26 26) u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2187 u110 110),Z6131,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3094 u44 44),(R Z6985 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u68 Z397 68),Z4464,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1471,(R (R Z5393 u22 22) u112 112),Z1471,Z1471⟩,⟨Z2478,Z6260,Z2478,Z2478⟩,⟨(R u127 Z3251 127),Z7120,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5559 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6541,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3488,(R Z7256 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5081 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z5853 u112 112),Z2029,Z2029⟩,⟨(R Z2906 u116 116),(R Z6659 u110 110),(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3704,Z7590,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4176 u112 112),(R Z7755 u110 110),(R u68 Z179 68)⟩,⟨(R Z1285 u90 90),Z5267,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z7016 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4754 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z5416 u22 22),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R Z7141 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,(R (R Z4955 u76 76) u87 87),Z690,Z690⟩,⟨Z1811,(R (R Z5580 u26 26) u90 90),Z1811,Z1811⟩,⟨Z2755,Z6571,Z2755,Z2755⟩,⟨Z3559,(R (R Z7279 u82 82) u110 110),Z3559,Z3559⟩⟩,⟨⟨Z951,(R (R Z5114 u26 26) u90 90),Z951,Z951⟩,⟨(R u102 Z2072 102),(R Z6031 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2947 113),(R Z6696 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3759,Z7634,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,Z7671,(R u1 Z9 1)⟩,⟨(R Z1044 u22 22),(R Z5188 u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2134,(R Z6070 u70 70),Z2134,Z2134⟩,⟨Z3002,(R (R Z6907 u70 70) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z258,(R (R (R Z4313 u26 26) u87 87) u90 90),(R Z7818 u44 44),Z258⟩,⟨Z1394,(R (R Z5325 u22 22) u87 87),Z1394,Z1394⟩,⟨(R Z2344 u110 110),(R Z6200 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3195,(R (R Z7049 u82 82) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4819 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1551 u90 90),(R (R Z5505 u87 87) u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2572 113),Z6447,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R Z7181 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R Z5006 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R Z5743 u112 112),Z1911,Z1911⟩,⟨Z2797,(R Z6610 u44 44),Z2797,Z2797⟩,⟨Z3632,(R Z7391 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7701 u110 110),(R u65 Z31 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z5209 u87 87),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2166,(R Z6098 u70 70),Z2166,Z2166⟩,⟨(R u127 Z3050 127),(R Z6964 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4400 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1438,(R (R Z5348 u22 22) u112 112),Z1438,Z1438⟩,⟨(R Z2373 u38 38),(R Z6226 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3226 u110 110),Z7107,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z568,Z4903,Z568,Z568⟩,⟨(R Z1653 u88 88),(R (R (R Z5528 u26 26) u90 90) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),Z6504,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,(R Z7236 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z763 15),(R Z5058 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2004,Z5835,Z2004,Z2004⟩,⟨Z2859,(R Z6636 u44 44),Z2859,Z2859⟩,⟨Z3670,Z7462,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4067 u26 26) u76 76) u90 90),Z7734,(R u1 Z103 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5243 u112 112),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2214 u44 44),Z6139,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3109,(R Z6992 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z411 1),(R Z4657 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1480,(R Z5400 u22 22),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6268,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R Z7124 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4934 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1756 102),(R (R Z5565 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2719 49),Z6548,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,(R (R Z7260 u44 44) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5087 u22 22),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2037 36),(R Z5864 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6672,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3719,Z7598,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R (R Z4256 u22 22) u87 87),(R Z7762 u44 44),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1343,Z5297,Z1343,Z1343⟩,⟨(R (R Z2292 u76 76) u100 100),Z6168,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),(R Z7021 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,(R (R Z4770 u26 26) u90 90),Z455,Z455⟩,⟨Z1516,(R (R (R Z5420 u26 26) u87 87) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z6330 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),Z7152,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z703,(R (R Z4964 u76 76) u87 87),Z703,Z703⟩,⟨(R Z1815 u100 100),(R (R Z5584 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6578,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3578,(R (R Z7286 u44 44) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R Z966 u87 87),Z5143,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2095,(R (R Z6036 u70 70) u82 82),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6711,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,Z7644,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R (R Z7678 u44 44) u110 110),(R u65 Z19 65)⟩,⟨Z1058,(R (R Z5193 u22 22) u87 87),Z1058,Z1058⟩,⟨Z2142,(R Z6076 u70 70),Z2142,Z2142⟩,⟨Z3012,(R (R Z6911 u70 70) u82 82),Z3012,Z3012⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4369 u26 26) u90 90),(R Z7825 u44 44),(R (R Z271 u22 22) u38 38)⟩,⟨Z1402,(R (R (R Z5329 u22 22) u26 26) u90 90),Z1402,Z1402⟩,⟨Z2351,(R Z6206 u82 82),Z2351,Z2351⟩,⟨Z3199,Z7057,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4823 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5513 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6460,Z2594,Z2594⟩,⟨Z3372,(R Z7194 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R Z5010 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1956 102),(R Z5749 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R Z6615 u110 110),Z2806,Z2806⟩,⟨Z3639,Z7427,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,Z7710,(R u1 Z40 1)⟩,⟨Z1155,(R Z5220 u87 87),Z1155,Z1155⟩,⟨Z2176,(R Z6103 u82 82),Z2176,Z2176⟩,⟨(R u127 Z3061 127),(R Z6974 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4410 u26 26) u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1445 u76 76),(R Z5366 u22 22),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z7111,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R (R Z4907 u26 26) u76 76) u90 90),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1657 u88 88),(R (R Z5534 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R Z6514 u44 44),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,⟨Z3452,(R Z7241 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),Z5068,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2010,(R Z5843 u112 112),Z2010,Z2010⟩,⟨(R u52 Z2871 52),Z6646,(R u52 Z2871 52),(R u52 Z2871 52)⟩,⟨Z3686,Z7467,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4109 u76 76),(R Z7743 u44 44),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1259 u26 26),Z5255,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2223,Z6144,Z2223,Z2223⟩,⟨(R Z3118 u116 116),(R (R Z6997 u70 70) u110 110),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4694 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1490,(R (R Z5408 u22 22) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6276 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z7130,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R (R Z4939 u22 22) u76 76),Z669,Z669⟩,⟨(R u36 Z1770 36),(R (R Z5571 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2732 113),(R Z6555 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R (R Z7267 u44 44) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5104 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2047 36),(R Z5869 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2917 49),(R Z6682 u44 44),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3742,(R Z7614 u110 110),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4282 u22 22),(R Z7777 u44 44),(R u1 Z199 1)⟩,⟨Z1366,(R Z5308 u112 112),Z1366,Z1366⟩,⟨Z2300,(R Z6176 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R Z4792 u22 22),Z472,Z472⟩,⟨Z1530,(R (R (R (R Z5427 u26 26) u87 87) u90 90) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2540 113),Z6347,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z7157,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R (R Z4968 u26 26) u76 76) u90 90),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5606,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u102 Z2782 102),(R Z6586 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3586,Z7325,Z3586,Z3586⟩⟩,⟨⟨(R u24 Z971 24),(R Z5168 u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2107,(R Z6043 u70 70),Z2107,Z2107⟩,⟨Z2966,(R Z6889 u70 70),Z2966,Z2966⟩,⟨Z3771,Z7651,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R Z7684 u110 110),(R u65 Z23 65)⟩,⟨(R Z1072 u87 87),(R Z5200 u22 22),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2146,(R (R Z6082 u44 44) u70 70),Z2146,Z2146⟩,⟨(R Z3016 u90 90),(R (R Z6916 u70 70) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4376 u26 26) u90 90),Z7832,(R u15 Z308 15)⟩,⟨Z1412,(R (R (R Z5335 u22 22) u26 26) u90 90),Z1412,Z1412⟩,⟨Z2358,(R Z6211 u82 82),Z2358,Z2358⟩,⟨Z3210,Z7070,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z525 15),(R Z4879 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6472,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3380,(R Z7226 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5047 u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5818,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u63 Z2824 63),Z6624,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3654,Z7445,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u22 22),Z7716,(R u1 Z44 1)⟩,⟨(R u24 Z1190 24),(R (R Z5224 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2183 u110 110),Z6112,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3075,(R (R Z6978 u70 70) u110 110),Z3075,Z3075⟩⟩,⟨⟨Z368,(R (R Z4415 u26 26) u90 90),Z368,Z368⟩,⟨Z1464,(R Z5370 u22 22),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6248,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z7116,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4918 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6536,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3463,(R Z7251 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5073 u22 22) u87 87),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2024,(R Z5848 u112 112),Z2024,Z2024⟩,⟨(R u52 (R u24 Z2877 24) 52),Z6652,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩,⟨Z3697,(R Z7482 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u22 22),(R Z7750 u110 110),(R u65 Z128 65)⟩,⟨Z1277,Z5262,Z1277,Z1277⟩,⟨Z2236,(R Z6151 u44 44),Z2236,Z2236⟩,⟨(R Z3123 u116 116),(R Z7009 u70 70),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4724,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,(R (R Z5412 u22 22) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6290,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,Z7136,Z3264,Z3264⟩⟩,⟨⟨Z681,(R (R Z4949 u22 22) u76 76),Z681,Z681⟩,⟨Z1791,(R (R Z5576 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6564,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R (R Z7274 u82 82) u110 110),Z3540,Z3540⟩⟩,⟨⟨Z934,(R (R Z5110 u26 26) u90 90),Z934,Z934⟩,⟨(R Z2054 u38 38),Z5915,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6687 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3747,(R Z7626 u44 44),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4290 u22 22),(R Z7789 u44 44),(R u1 Z213 1)⟩,⟨Z1377,Z5312,Z1377,Z1377⟩,⟨Z2318,(R Z6188 u82 82),Z2318,Z2318⟩,⟨Z3177,(R Z7041 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z483 u26 26),(R Z4797 u22 22),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1540,(R (R Z5450 u87 87) u112 112),Z1540,Z1540⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6420,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨(R u127 Z3299 127),(R (R Z7163 u44 44) u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1893 u38 38),(R Z5647 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2789 102),Z6595,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3596,Z7355,Z3596,Z3596⟩⟩,⟨⟨(R u52 Z979 52),Z5176,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2112,(R Z6056 u70 70),Z2112,Z2112⟩,⟨(R Z2987 u26 26),(R Z6894 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3794,Z7660,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,Z7667,(R u1 Z6 1)⟩,⟨(R u68 Z1004 68),Z5185,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2130,(R Z6066 u70 70),Z2130,Z2130⟩,⟨Z2992,(R Z6900 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R Z4302 u22 22),Z7807,(R u65 Z239 65)⟩,⟨Z1390,(R (R Z5320 u22 22) u87 87),Z1390,Z1390⟩,⟨Z2341,(R Z6196 u82 82),Z2341,Z2341⟩,⟨Z3189,(R Z7046 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4814 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1548 u90 90),(R Z5491 u87 87),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2549 49),(R Z6432 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R Z7176 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),(R Z4988 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),Z5729,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2794,Z6603,Z2794,Z2794⟩,⟨Z3616,Z7381,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7693 u110 110),(R u65 Z28 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5206 u22 22),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2159 u44 44),(R Z6094 u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6939 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4389 u26 26) u90 90),(R (R Z7844 u44 44) u110 110),(R u79 Z328 79)⟩,⟨Z1425,(R Z5341 u22 22),Z1425,Z1425⟩,⟨(R Z2369 u38 38),(R (R Z6218 u82 82) u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3221,Z7081,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z556 79),(R Z4894 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1644,(R (R Z5524 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2633 113),Z6495,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7232 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R Z5054 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,Z5830,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6631,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,Z7454,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4058 u22 22) u76 76),(R Z7725 u44 44),Z88⟩,⟨(R u24 Z1201 24),(R (R Z5233 u26 26) u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2188 u110 110),Z6132,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3100,(R (R Z6987 u44 44) u70 70),Z3100,Z3100⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4548,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1473,(R Z5396 u22 22),Z1473,Z1473⟩,⟨(R Z2479 u44 44),Z6263,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3252 127),Z7121,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4924 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6543,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z7257 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5083 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2030,(R Z5857 u112 112),Z2030,Z2030⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6660 u110 110),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3706,(R Z7592 u44 44),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R Z4190 u22 22),Z7758,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R Z1286 u90 90),(R Z5288 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2271,Z6163,Z2271,Z2271⟩,⟨(R u63 Z3140 63),(R (R Z7017 u44 44) u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4764 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R Z5417 u22 22),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6312,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z7144,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,(R (R Z4958 u76 76) u87 87),Z691,Z691⟩,⟨(R Z1812 u100 100),(R (R (R Z5581 u26 26) u90 90) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,Z6572,Z2764,Z2764⟩,⟨Z3560,(R Z7282 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z952,Z5116,Z952,Z952⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6032 u70 70),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6699 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3760,(R Z7638 u44 44),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R Z7673 u44 44),(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),(R Z5189 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,(R Z6071 u70 70),Z2135,Z2135⟩,⟨Z3003,(R (R Z6908 u70 70) u82 82),Z3003,Z3003⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4314 u26 26) u87 87) u90 90),(R Z7819 u110 110),(R Z268 u22 22)⟩,⟨Z1399,(R (R Z5326 u22 22) u87 87),Z1399,Z1399⟩,⟨(R Z2345 u110 110),(R Z6202 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3196,(R Z7051 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4820 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1552 u90 90),(R Z5507 u87 87),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2573 113),Z6455,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R (R Z7183 u44 44) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z5007 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z5746,Z1923,Z1923⟩,⟨(R u102 Z2798 102),(R Z6611 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3633,Z7415,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,Z7705,(R u65 Z32 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5211 u87 87),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2170,(R Z6099 u70 70),Z2170,Z2170⟩,⟨(R u127 Z3051 127),(R Z6970 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4404 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5349 u22 22),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2401,(R Z6227 u82 82),Z2401,Z2401⟩,⟨(R Z3227 u110 110),Z7108,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4904 u76 76),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1654 u88 88),(R (R Z5529 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2645 u116 116),Z6506,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3437,(R Z7237 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5059 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2006,Z5836,Z2006,Z2006⟩,⟨(R u24 Z2863 24),(R Z6638 u110 110),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3680,(R Z7463 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7736 u44 44),(R u1 Z104 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5244,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨Z3110,(R Z6993 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R Z4658 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,(R Z5401 u22 22),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6270,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z7126,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4935 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1757 102),(R (R Z5567 u26 26) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2724,(R Z6551 u44 44),Z2724,Z2724⟩,⟨Z3496,(R (R Z7261 u82 82) u110 110),Z3496,Z3496⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5088 u26 26) u87 87) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2038,(R Z5865 u112 112),Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6674 u44 44) u110 110),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3721,Z7604,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R Z4258 u22 22) u26 26) u90 90),(R Z7765 u110 110),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1345,(R Z5299 u112 112),Z1345,Z1345⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6170 u82 82),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z7022 u44 44) u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R (R Z4784 u22 22) u87 87),Z459,Z459⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5423 u26 26) u87 87) u90 90),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6332 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z7153 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z709,(R (R Z4965 u76 76) u87 87),Z709,Z709⟩,⟨Z1817,(R (R Z5585 u26 26) u90 90),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),Z6579,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3579,(R (R Z7289 u82 82) u110 110),Z3579,Z3579⟩⟩,⟨⟨Z967,(R Z5144 u112 112),Z967,Z967⟩,⟨Z2096,(R Z6038 u70 70),Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3764,Z7645,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R Z7680 u44 44),(R u65 Z20 65)⟩,⟨Z1069,(R (R (R Z5194 u22 22) u26 26) u90 90),Z1069,Z1069⟩,⟨Z2143,(R Z6078 u70 70),Z2143,Z2143⟩,⟨(R Z3013 u90 90),(R (R (R Z6912 u44 44) u70 70) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4370 u26 26) u90 90),(R Z7826 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨Z1403,(R (R (R Z5332 u22 22) u26 26) u90 90),Z1403,Z1403⟩,⟨Z2352,(R Z6207 u82 82),Z2352,Z2352⟩,⟨Z3200,Z7058,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4824 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5514 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6463,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3375,(R Z7195 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z5011 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1962 102),Z5750,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2814 63),(R Z6616 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R Z7429 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,Z7712,(R u1 Z41 1)⟩,⟨(R u24 Z1187 24),(R Z5221 u87 87),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2177,(R Z6104 u82 82),Z2177,Z2177⟩,⟨(R u127 Z3062 127),(R Z6975 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z357,(R (R Z4411 u26 26) u90 90),Z357,Z357⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5367 u22 22),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z7112,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4910 u76 76),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5535 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u36 Z2663 36) 52),(R Z6519 u110 110),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,⟨Z3458,(R (R Z7243 u44 44) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),(R Z5069 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,Z5845,Z2015,Z2015⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6647,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩,⟨Z3690,(R Z7469 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4111 u76 76),(R Z7744 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1260 u26 26),Z5256,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2224,Z6147,Z2224,Z2224⟩,⟨(R Z3119 u116 116),(R Z7002 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4696 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1491,(R Z5409 u22 22),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z6280 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z7131,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R (R Z4941 u22 22) u76 76),Z671,Z671⟩,⟨(R u36 Z1772 36),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2733 113),(R Z6556 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,(R (R Z7268 u82 82) u110 110),Z3519,Z3519⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5107 u26 26) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z2048 36),(R Z5870 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2920 49),(R Z6683 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3743,Z7616,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4284 u22 22),Z7780,(R u1 Z200 1)⟩,⟨Z1369,(R Z5309 u112 112),Z1369,Z1369⟩,⟨Z2301,(R Z6182 u82 82),Z2301,Z2301⟩,⟨(R u127 Z3165 127),(R (R Z7033 u70 70) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4794 u22 22),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1534,(R (R (R Z5428 u26 26) u87 87) u90 90),Z1534,Z1534⟩,⟨Z2541,Z6404,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z7158 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z4971 u26 26) u76 76) u90 90),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),Z5640,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨Z2783,(R Z6587 u110 110),Z2783,Z2783⟩,⟨Z3589,Z7331,Z3589,Z3589⟩⟩,⟨⟨(R u52 Z974 52),Z5173,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2108,(R Z6051 u70 70),Z2108,Z2108⟩,⟨Z2976,(R Z6890 u70 70),Z2976,Z2976⟩,⟨Z3773,Z7653,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,Z7687,(R u65 Z24 65)⟩,⟨Z1074,(R Z5201 u22 22),Z1074,Z1074⟩,⟨Z2153,(R (R Z6083 u44 44) u70 70),Z2153,Z2153⟩,⟨(R Z3017 u90 90),(R Z6925 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4377 u26 26) u90 90),(R (R Z7833 u44 44) u110 110),(R u15 Z309 15)⟩,⟨Z1413,(R (R (R (R Z5336 u22 22) u26 26) u90 90) u112 112),Z1413,Z1413⟩,⟨Z2360,(R Z6212 u82 82),Z2360,Z2360⟩,⟨Z3212,Z7071,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z531 15),Z4880,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5518 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),(R Z6474 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3395,(R Z7228 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),(R Z5048 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z5819 u112 112),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u63 Z2826 63),Z6626,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3656,Z7446,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3988 u22 22),Z7717,(R u1 Z45 1)⟩,⟨(R u24 Z1191 24),(R (R Z5227 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2184 u110 110),Z6127,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u52 Z3080 52),(R Z6980 u70 70),(R u52 Z3080 52),(R u52 Z3080 52)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4420 u26 26) u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1465,(R Z5371 u22 22),Z1465,Z1465⟩,⟨(R Z2475 u44 44),Z6254,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3248 127),Z7117,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4920 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5539 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 Z2669 52),Z6538,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3464,(R (R Z7252 u44 44) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5074 u22 22) u26 26) u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2025,(R Z5849 u112 112),Z2025,Z2025⟩,⟨(R u52 (R u24 Z2878 24) 52),(R Z6654 u44 44),(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩,⟨Z3699,Z7571,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4133 u26 26) u90 90),Z7752,(R u65 Z129 65)⟩,⟨Z1280,(R Z5264 u112 112),Z1280,Z1280⟩,⟨Z2237,(R Z6152 u44 44),Z2237,Z2237⟩,⟨Z3124,(R Z7010 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,(R (R Z5413 u22 22) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6291,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z7137,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z686,(R (R Z4950 u22 22) u76 76),Z686,Z686⟩,⟨Z1808,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6567,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3545,(R Z7276 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z935,(R (R (R Z5111 u26 26) u90 90) u112 112),Z935,Z935⟩,⟨(R u102 Z2059 102),(R Z5934 u44 44),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2940 113),(R Z6688 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3749,(R Z7629 u110 110),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4292 u22 22),(R Z7793 u110 110),(R u65 Z232 65)⟩,⟨Z1381,(R (R (R (R Z5313 u22 22) u26 26) u87 87) u90 90),Z1381,Z1381⟩,⟨Z2319,(R Z6190 u82 82),Z2319,Z2319⟩,⟨Z3182,(R Z7042 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z484 u26 26),(R Z4798 u22 22),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1541,(R Z5457 u87 87),Z1541,Z1541⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6423,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨(R Z3316 u112 112),(R Z7165 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),Z5651,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,Z6596,Z2790,Z2790⟩,⟨Z3602,Z7356,Z3602,Z3602⟩⟩,⟨⟨(R u24 Z981 24),Z5177,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2113,(R Z6059 u70 70),Z2113,Z2113⟩,⟨(R Z2988 u26 26),(R Z6895 u70 70),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3795,(R Z7662 u44 44),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3810,(R Z7668 u44 44),(R u1 Z7 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5186,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2131,(R Z6067 u70 70),Z2131,Z2131⟩,⟨Z2994,(R (R Z6901 u70 70) u82 82),Z2994,Z2994⟩⟩,⟨⟨(R Z244 u70 70),(R Z4310 u22 22),(R (R Z7808 u44 44) u110 110),(R Z244 u70 70)⟩,⟨Z1392,(R (R (R Z5323 u22 22) u87 87) u112 112),Z1392,Z1392⟩,⟨(R Z2342 u110 110),(R Z6198 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3191,(R Z7047 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4815 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1549 u90 90),(R (R Z5503 u87 87) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2550 49),(R Z6436 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3322,(R Z7178 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z744 79),(R Z4989 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),Z5735,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2795 102),Z6607,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3618,Z7382,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7698,(R u65 Z29 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5207 u22 22),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2164,(R Z6095 u70 70),Z2164,Z2164⟩,⟨(R u127 Z3045 127),(R Z6940 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4391 u26 26) u90 90),(R (R Z7845 u44 44) u110 110),(R u79 Z331 79)⟩,⟨Z1427,(R Z5344 u22 22),Z1427,Z1427⟩,⟨(R Z2370 u38 38),(R (R Z6219 u82 82) u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3224 u110 110),Z7101,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4898 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1645,(R (R Z5526 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2634 113),Z6496,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R (R Z7233 u44 44) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),(R Z5055 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2001,(R Z5832 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6632,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3666,(R Z7457 u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4060 u22 22) u76 76),(R Z7726 u44 44),(R u1 Z100 1)⟩,⟨(R u24 Z1202 24),(R (R Z5234 u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨Z3101,(R (R Z6988 u70 70) u110 110),Z3101,Z3101⟩⟩,⟨⟨Z406,Z4653,Z406,Z406⟩,⟨Z1478,(R Z5398 u22 22),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6264,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7122,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4926 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),(R (R Z5563 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),Z6544,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7258 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5084 u22 22) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z2035 36),Z5861,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6667,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3710,(R Z7593 u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z4200 u26 26) u90 90),(R (R Z7759 u44 44) u110 110),(R (R u68 Z190 68) u100 100)⟩,⟨Z1287,Z5289,Z1287,Z1287⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6164,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3151 127),(R (R Z7018 u70 70) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4766,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6314,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z7145,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R (R (R Z4962 u76 76) u87 87) u112 112),Z694,Z694⟩,⟨(R Z1813 u100 100),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2774 u38 38),Z6574,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3572,(R (R (R Z7283 u44 44) u82 82) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R Z964 u87 87),Z5122,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2083,(R (R Z6034 u70 70) u82 82),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6700 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3761,(R Z7639 u110 110),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R Z7674 u110 110),(R u1 Z15 1)⟩,⟨(R Z1048 u22 22),Z5191,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2136,(R Z6074 u70 70),Z2136,Z2136⟩,⟨Z3005,(R (R Z6909 u70 70) u82 82),Z3005,Z3005⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4315 u26 26) u87 87) u90 90),Z7822,(R Z269 u38 38)⟩,⟨Z1400,(R (R (R Z5327 u22 22) u26 26) u90 90),Z1400,Z1400⟩,⟨Z2347,(R Z6203 u82 82),Z2347,Z2347⟩,⟨Z3197,(R Z7052 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4821 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1553,(R (R Z5509 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6456,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7186 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5008 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1951 102),(R Z5747 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2799 102),(R Z6612 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3635,Z7422,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R Z7707 u44 44),(R u65 Z34 65)⟩,⟨(R u24 Z1130 24),(R Z5216 u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2171,(R Z6100 u70 70),Z2171,Z2171⟩,⟨(R u127 Z3056 127),(R Z6971 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5350 u22 22),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u110 110),Z7109,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4905 u22 22) u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1655,(R (R Z5530 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6507,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨Z3439,(R Z7238 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z765 15),Z5060,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2007,Z5838,Z2007,Z2007⟩,⟨(R u52 Z2865 52),(R Z6639 u110 110),(R u52 Z2865 52),(R u52 Z2865 52)⟩,⟨Z3683,(R Z7464 u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4072 u76 76),(R Z7737 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨Z2218,Z6142,Z2218,Z2218⟩,⟨Z3113,(R Z6994 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u1 Z415 1),(R Z4660 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R Z5402 u22 22),Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7128,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4937 u22 22) u76 76) u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5568 u26 26) u90 90) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6552 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z7265 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5102 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2039,Z5867,Z2039,Z2039⟩,⟨Z2912,(R (R Z6675 u44 44) u110 110),Z2912,Z2912⟩,⟨Z3733,Z7611,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4260 u22 22) u26 26) u90 90),Z7770,Z194⟩,⟨Z1355,Z5300,Z1355,Z1355⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6172 u82 82),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3162 127),(R (R Z7023 u70 70) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z460,(R (R (R Z4785 u22 22) u26 26) u90 90),Z460,Z460⟩,⟨Z1528,(R (R (R Z5424 u26 26) u87 87) u90 90),Z1528,Z1528⟩,⟨(R u113 Z2538 113),(R Z6335 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R Z7154 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R Z5586 u26 26) u90 90),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6580,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3582,(R Z7292 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R Z969 u87 87),Z5147,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2104,(R Z6040 u70 70),Z2104,Z2104⟩,⟨Z2961,(R Z6885 u70 70),Z2961,Z2961⟩,⟨Z3765,(R Z7647 u44 44),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R Z7681 u44 44),(R u65 Z21 65)⟩,⟨(R Z1070 u87 87),(R Z5195 u22 22),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2144,(R Z6079 u70 70),Z2144,Z2144⟩,⟨(R Z3014 u90 90),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4371 u26 26) u90 90),(R Z7828 u110 110),(R (R Z273 u22 22) u38 38)⟩,⟨Z1404,(R (R (R Z5333 u22 22) u26 26) u90 90),Z1404,Z1404⟩,⟨Z2354,(R Z6208 u82 82),Z2354,Z2354⟩,⟨Z3201,Z7062,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4825 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5515 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6465,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3376,(R Z7196 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z752 79),(R Z5033 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5751,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u63 Z2815 63),Z6622,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R Z7430 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7713 u44 44),(R u1 Z42 1)⟩,⟨(R u24 Z1188 24),(R (R Z5222 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2178,Z6106,Z2178,Z2178⟩,⟨(R u127 Z3063 127),(R Z6976 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4412 u26 26) u90 90),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1447,(R Z5368 u22 22),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6242,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7113 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R Z4916 u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5536 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z6520 u110 110),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3460,(R Z7248 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),Z5070,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,Z5846,Z2016,Z2016⟩,⟨(R u24 Z2874 24),Z6649,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3692,(R Z7470 u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4112 u76 76),Z7748,(R u65 Z126 65)⟩,⟨Z1273,Z5260,Z1273,Z1273⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R Z3121 u116 116),(R (R Z7004 u44 44) u70 70),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4701,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z5410 u22 22),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6286,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z7132 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R (R Z4944 u22 22) u76 76),Z676,Z676⟩,⟨Z1782,(R (R Z5574 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2738 113),Z6562,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R Z7272 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z917,(R (R Z5108 u26 26) u90 90),Z917,Z917⟩,⟨(R u36 Z2049 36),(R Z5871 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),(R Z6684 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3745,Z7617,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4286 u22 22),Z7781,(R u1 Z201 1)⟩,⟨Z1370,Z5310,Z1370,Z1370⟩,⟨Z2302,(R Z6184 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3166 127),(R Z7037 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z481,(R (R Z4795 u22 22) u112 112),Z481,Z481⟩,⟨Z1535,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1535,Z1535⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6410,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨(R u127 Z3295 127),(R Z7159 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R (R Z4972 u26 26) u76 76) u90 90),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1871,(R Z5643 u112 112),Z1871,Z1871⟩,⟨(R u102 Z2787 102),(R Z6588 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3591,Z7336,Z3591,Z3591⟩⟩,⟨⟨(R u24 Z975 24),(R Z5174 u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2109,(R Z6054 u70 70),Z2109,Z2109⟩,⟨Z2977,(R Z6891 u70 70),Z2977,Z2977⟩,⟨Z3774,(R Z7655 u44 44),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7688,(R u65 Z25 65)⟩,⟨(R Z1075 u87 87),(R Z5202 u22 22),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2154,(R (R Z6084 u44 44) u70 70),Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R (R Z6928 u70 70) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4378 u26 26) u90 90),(R Z7835 u44 44),(R u15 Z315 15)⟩,⟨Z1414,(R (R (R Z5337 u22 22) u26 26) u90 90),Z1414,Z1414⟩,⟨Z2361,(R (R Z6214 u44 44) u82 82),Z2361,Z2361⟩,⟨Z3214,Z7072,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R (R Z5519 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2609 49),(R Z6476 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,(R Z7229 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),(R Z5050 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5820,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u127 Z2834 127),Z6627,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3660,(R Z7448 u44 44),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3993 u26 26) u90 90),(R Z7718 u44 44),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1192 24),(R (R Z5229 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2185 u110 110),Z6128,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u52 Z3086 52),(R Z6981 u70 70),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R Z375 u4 4),Z4428,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1468,(R Z5372 u22 22),Z1468,Z1468⟩,⟨(R Z2476 u44 44),Z6255,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3249 127),Z7118,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,(R (R Z4921 u22 22) u76 76),Z643,Z643⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5540 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6539,Z2700,Z2700⟩,⟨Z3465,(R (R Z7253 u82 82) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5077 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2027,Z5851,Z2027,Z2027⟩,⟨Z2888,(R Z6655 u44 44),Z2888,Z2888⟩,⟨Z3701,(R Z7573 u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4135 u26 26) u90 90),Z7753,(R u65 Z130 65)⟩,⟨(R Z1282 u90 90),Z5265,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,(R Z6155 u110 110),Z2238,Z2238⟩,⟨(R u63 Z3126 63),(R (R Z7012 u70 70) u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4735 u22 22) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1497,(R (R Z5414 u22 22) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6292,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7138,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R (R Z4951 u22 22) u76 76),Z688,Z688⟩,⟨Z1809,(R (R Z5578 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2745 113),Z6568,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3547,(R Z7277 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z940,(R (R Z5112 u26 26) u90 90),Z940,Z940⟩,⟨(R u102 Z2060 102),(R Z5935 u44 44),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2943 113),(R Z6694 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,Z7632,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4296 u22 22),Z7797,(R u65 Z233 65)⟩,⟨Z1382,(R (R Z5314 u22 22) u87 87),Z1382,Z1382⟩,⟨Z2338,(R Z6192 u82 82),Z2338,Z2338⟩,⟨Z3183,(R Z7043 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4799 u26 26) u87 87) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1542,(R (R Z5460 u87 87) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z6428,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z7166 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),(R Z5659 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2791 102),Z6599,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3613,Z7361,Z3613,Z3613⟩⟩,⟨⟨(R u52 (R u24 Z983 24) 52),Z5178,(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨Z2119,(R Z6062 u70 70),Z2119,Z2119⟩,⟨(R Z2989 u26 26),(R (R Z6896 u44 44) u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3797,(R Z7663 u110 110),Z3797,Z3797⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32198 ok32198)
