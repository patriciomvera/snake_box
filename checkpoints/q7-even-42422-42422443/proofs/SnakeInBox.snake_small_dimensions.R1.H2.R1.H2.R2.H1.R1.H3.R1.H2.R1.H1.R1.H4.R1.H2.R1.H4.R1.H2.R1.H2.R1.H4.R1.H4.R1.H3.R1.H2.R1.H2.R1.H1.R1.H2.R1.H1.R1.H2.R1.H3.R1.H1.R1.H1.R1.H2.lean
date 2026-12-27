import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 1098976175008923660) (lf 57349)) (node (lf 1400995) (lf 105564659515408) (lf 134152364851250) (lf 1400995)) (node (lf 14027366541) (lf 8043744278822639026216) (lf 14027366541) (lf 14027366541)) (node (lf 16577880243) (lf 122608834625572) (lf 16577880243) (lf 16577880243))) (node (node (lf 2751668233) (lf 102265520603160) (lf 972885281584218132) (lf 2751668233)) (node (lf 61026049810471) (lf 963856087935844376) (lf 120960776274012) (lf 61026049810471)) (node (lf 134704470319253) (lf 131952939040880) (lf 134704470319253) (lf 134704470319253)) (node (lf 1056863) (lf 909828286174543928) (lf 1056863) (lf 1056863))) (node (node (lf 10134659219) (lf 119858311487578) (lf 114362497417252) (lf 10134659219)) (node (lf 135801968418983) (lf 116554675683352) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861204) (lf 1080966173204283450) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3424537) (lf 134154512228434) (lf 3424537) (lf 3424537))) (node (node (lf 51129237020685) (lf 105561169879104) (lf 990906278640058410) (lf 51129237020685)) (node (lf 516143) (lf 864776896805077020) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 118760074706952) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 114358336487432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 3441023) (lf 1098989369148653580) (lf 1597575)) (node (lf 127005875314855) (lf 1080959575597105168) (lf 114361558204472) (lf 127005875314855)) (node (lf 131405666967751) (lf 963865989312331822) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147479) (lf 860288695038050342) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403029131) (lf 107213927710748) (lf 134154915315732) (lf 10403029131)) (node (lf 35737416622097) (lf 95669054717976) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834291348) (lf 8855301942174068244526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056383) (lf 990899676537126980) (lf 2056383) (lf 2056383))) (node (node (lf 5704458261) (lf 963877534318641198) (lf 118761349333028) (lf 5704458261)) (node (lf 66524279136281) (lf 6862945485923151052828) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 981890278326222912) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 134155385667676) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 131952334995552) (lf 118759604289584) (lf 121506572181645)) (node (lf 581699) (lf 8855419025868775440412) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 801717705861644300) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 972885280778911752) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 13087637520) (lf 118757188206612) (lf 4630683653)) (node (lf 26940786647049) (lf 963875879145439248) (lf 114362363510852) (lf 26940786647049)) (node (lf 102158438020456222141603906) (lf 954865387127341114) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 118760074985514) (lf 2056315) (lf 2056315))) (node (node (lf 10537246859) (lf 85768349966364) (lf 101158828245028) (lf 10537246859)) (node (lf 102816619585683) (lf 954858784151683096) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564376788) (lf 1080959576134516782) (lf 14564376788) (lf 14564376788)) (node (lf 8657969217) (lf 1004423676470984774) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838921751) (lf 107214598504502) (lf 936849888703348774) (lf 5838921751)) (node (lf 12886417576) (lf 963864888726962204) (lf 12886417576) (lf 12886417576)) (node (lf 106994141370981130044981282) (lf 8043744303011894837332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 1098955284019249160) (lf 3309867) (lf 3309867))) (node (node (lf 1319055) (lf 117653515730960) (lf 990902974870536240) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 94569275064360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 105013292859412) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 118756383490056) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 10939531280) (lf 945837291111579668) (lf 10134560903)) (node (lf 129204361732267) (lf 119854821228560) (lf 118760544239686) (lf 129204361732267)) (node (lf 8929206032956583854226) (lf 963886880033259604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727732019293) (lf 7248535600) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13892968591) (lf 963877533915988008) (lf 882806686598234148) (lf 13892968591)) (node (lf 1499191) (lf 102261024309272) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1080963974181027894) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 134155385520202) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 107214866939962) (lf 118758664699946) (lf 3959660571)) (node (lf 16980123835) (lf 7600878299267658596380) (lf 16980123835) (lf 16980123835)) (node (lf 8929278100447367282850) (lf 1135026961187274842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 118756382900232) (lf 3506487) (lf 3506487))) (node (node (lf 4362346525) (lf 1080949679992307728) (lf 972885283597484082) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 9297978760649094119464) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186161) (lf 990873288258060308) (lf 70926084186161) (lf 70926084186161)) (node (lf 3309923) (lf 118756651335692) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 90119) (lf 3539321) (lf 972878683977482252) (lf 90119)) (node (lf 1368103) (lf 119858310889488) (lf 8117450199120411656248) (lf 1368103)) (node (lf 114362766885004) (lf 981877085797302312) (lf 114362766885004) (lf 114362766885004)) (node (lf 9224480056519836713138) (lf 14497079332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92368171745412) (lf 113260637044760) (lf 8117459186528457113620) (lf 92368171745412)) (node (lf 96218744414351) (lf 85769960259608) (lf 16376266860) (lf 96218744414351)) (node (lf 134704738771141) (lf 7084369475098456277038) (lf 134704738771141) (lf 134704738771141)) (node (lf 974959) (lf 990893079467360312) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 131952939393136) (lf 108858899480612) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 117655797940248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 927847082797678656) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375389) (lf 122610312216668) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875817996) (lf 981897979403911246) (lf 134154915495978) (lf 10478164982626875817996)) (node (lf 1564847) (lf 927827291588378652) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1004423672310235144) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 972875385174114312) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 89620667195420) (lf 134154378379276) (lf 1335443)) (node (lf 8486322024707362447522) (lf 954863182198259728) (lf 945857084065988664) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 95669055324206) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 945847187588923430) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 828753594659684388) (lf 11476885643)) (node (lf 62126769446953) (lf 113261241024536) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 927837187193028654) (lf 119311441748167) (lf 119311441748167)) (node (lf 1958111) (lf 134153573490756) (lf 1958111) (lf 1958111))) (node (node (lf 117108525670547) (lf 1080971124630487086) (lf 120960775323684) (lf 117108525670547)) (node (lf 3825541145) (lf 7895963154052764991516) (lf 3825541145) (lf 3825541145)) (node (lf 1827023) (lf 1080969471202164800) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 5460866824533992112136) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 138551552344160) (lf 909834881834975280) (lf 270363)) (node (lf 1630403) (lf 85769960816668) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 1004411577950584844) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 1098987169856929800) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221568645) (lf 107214597963792) (lf 6789149498030877360148) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 105561169854480) (lf 118760410021956) (lf 10920724719606218145800)) (node (lf 102158438020456222074355730) (lf 927847087897952320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 134155385258026) (lf 8255135803) (lf 8255135803))) (node (node (lf 11610988677) (lf 85769960316956) (lf 115454224236580) (lf 11610988677)) (node (lf 837769598262853778) (lf 1135002771930857496) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 837769594302578742) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248952513) (lf 134155385487430) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 7453367402570055188518) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 94568469954588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 9298140914424935563348) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 7453151213295266594824) (lf 3178801) (lf 3178801))) (node (node (lf 1269903) (lf 138546786795536) (lf 13959528496) (lf 1269903)) (node (lf 963883583311200390) (lf 6715398561528040243240) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194347) (lf 860285395295158292) (lf 16175194347) (lf 16175194347)) (node (lf 3244381) (lf 134149546278920) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355835527) (lf 10939727888) (lf 134150351093780) (lf 13355835527)) (node (lf 102816082649227) (lf 138546787385360) (lf 118761216098378) (lf 102816082649227)) (node (lf 51132995624981) (lf 116559776251988) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227553884) (lf 882810542271004722) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 26939175837705) (lf 107214062059566) (lf 945857082320945188) (lf 26939175837705)) (node (lf 30239992635415) (lf 927847081589604376) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 8855301948771138011194) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 14967046352) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957988797898440714) (lf 927848738507571264) (lf 7231952432688632627242) (lf 85232590957988797898440714)) (node (lf 12953428125) (lf 819740900531290140) (lf 12953428125) (lf 12953428125)) (node (lf 6778560549) (lf 1135039055815180400) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 747672308155727880) (lf 3440955) (lf 3440955))) (node (node (lf 6509830169) (lf 783718697226534928) (lf 8117459203021131530290) (lf 6509830169)) (node (lf 13893197963) (lf 837761897721184296) (lf 13893197963) (lf 13893197963)) (node (lf 16175194321) (lf 134153237594132) (lf 16175194321) (lf 16175194321)) (node (lf 3260781) (lf 936839991353720844) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 936856484028383244) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 138550008840208) (lf 972886383511781432) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1134999473396383784) (lf 1695823) (lf 1695823)) (node (lf 138554908754148) (lf 122610311200804) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1138699) (lf 10939531288) (lf 1098989369685524500) (lf 1138699)) (node (lf 855780147877691534) (lf 819747494782369816) (lf 134154512334930) (lf 855780147877691534)) (node (lf 121510330671253) (lf 819750797746552878) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105595) (lf 1004411581708681284) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 138550009159804) (lf 118760812396580) (lf 14161436819)) (node (lf 3825655849) (lf 8053850136) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766813) (lf 954868680561950784) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490077) (lf 16376332479) (lf 3490077) (lf 3490077))) (node (node (lf 10537361557) (lf 1135020368882270286) (lf 118759201587248) (lf 10537361557)) (node (lf 11806492703664705503264) (lf 954848889352650780) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 131956832239784) (lf 134149546172424) (lf 131956832239784) (lf 131956832239784)) (node (lf 3342663) (lf 936849886690082824) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 10939531331) (lf 134154915250188) (lf 872488965)) (node (lf 1384489) (lf 1135007169977434128) (lf 134154915610680) (lf 1384489)) (node (lf 8781650092566125297806) (lf 954863188104085558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577650871) (lf 91266713640998) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559947) (lf 927831143905607708) (lf 118758396182564) (lf 15944059559947)) (node (lf 11216124835161333678120) (lf 11543511064) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061571270) (lf 8855392014166615818286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067577) (lf 114362497622086) (lf 8658067577) (lf 8658067577))) (node (node (lf 116558702747794) (lf 878304194132918326) (lf 134155183292452) (lf 116558702747794)) (node (lf 66524816023593) (lf 756690507358601244) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 9298239982621621616704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227943) (lf 630578717843881992) (lf 3227943) (lf 3227943))) (node (node (lf 221199) (lf 85763786211344) (lf 990899676335603760) (lf 221199)) (node (lf 11953940565910645915652) (lf 1134992876326813724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 118760074739724) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195219) (lf 1098989368880218120) (lf 3195219) (lf 3195219)))) (node (node (node (lf 882786900221427845) (lf 107215269134352) (lf 7231889370199221420052) (lf 882786900221427845)) (node (lf 101166412513416) (lf 116554675683344) (lf 134153572810820) (lf 101166412513416)) (node (lf 133605361361107) (lf 105564659777600) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980598971) (lf 111063492804656) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 1134996726765027356) (lf 16374956068) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 100062001020952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 864791192066850870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 118760812568650) (lf 3195139) (lf 3195139))) (node (node (lf 84626873552489231146975240) (lf 963872585778118714) (lf 118761215803430) (lf 84626873552489231146975240)) (node (lf 16845856947) (lf 7084333436405832597532) (lf 16845856947) (lf 16845856947)) (node (lf 1892547) (lf 1135023662652391508) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 666607518889443336) (lf 3162419) (lf 3162419))) (node (node (lf 1564823) (lf 819740897712504848) (lf 134154512121904) (lf 1564823)) (node (lf 4765294601) (lf 7822203205952626606120) (lf 4765294601) (lf 4765294601)) (node (lf 16040943823) (lf 882786897200971796) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 972858892767887372) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7305658333200028598407) (lf 89620666875928) (lf 7231952420594004721684) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 756690501989793816) (lf 990910678834053194) (lf 8633859947400709554314)) (node (lf 121510599237843) (lf 117659287879766) (lf 121510599237843) (lf 121510599237843)) (node (lf 141304224719069) (lf 122610043469874) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10035244966473436872716) (lf 107214867365946) (lf 134152767078436) (lf 10035244966473436872716)) (node (lf 93696104730989123407855638) (lf 105559559241752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 954865382027067450) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375377) (lf 16376266847) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 7453367404769078444074) (lf 12550627475)) (node (lf 105565599924380) (lf 7084387479601361141788) (lf 105565599924380) (lf 105565599924380)) (node (lf 1892455) (lf 747672311309844488) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 972868788104249352) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 954855485616750608) (lf 118761215901746) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 8855301938875533361192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 122606686879780) (lf 7986896979) (lf 7986896979)) (node (lf 3375473) (lf 1098971776962347020) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1098986070613721100) (lf 1597573)) (node (lf 100617059377319) (lf 954858784151683088) (lf 972888582535069752) (lf 100617059377319)) (node (lf 12322920488879339913230) (lf 819750801236213806) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554908639444) (lf 16376127524) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 2885804043) (lf 138549404860440) (lf 945837292856688660) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 92365419511832) (lf 134155183423580) (lf 8781505959233624260750)) (node (lf 8117540287063797563540) (lf 837765196256067630) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105535) (lf 945863680263340100) (lf 2105535) (lf 2105535))) (node (node (lf 1946329107) (lf 837765199141748782) (lf 14497218596) (lf 1946329107)) (node (lf 35737953558553) (lf 138546787581976) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 963875879816708160) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 120953527591004) (lf 3440927) (lf 3440927))) (node (node (lf 10805813397) (lf 119857706958938) (lf 891813885987192880) (lf 10805813397)) (node (lf 17248559265) (lf 8043744272225569259548) (lf 17248559265) (lf 17248559265)) (node (lf 16107995304) (lf 76972189581324) (lf 16107995304) (lf 16107995304)) (node (lf 3162443) (lf 1098979473275420680) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 89620666875920) (lf 828743699055018004) (lf 1409392645)) (node (lf 31339370061863) (lf 102262634922000) (lf 972888583340376132) (lf 31339370061863)) (node (lf 16107839694) (lf 1080963977670688822) (lf 16107839694) (lf 16107839694)) (node (lf 1693423836756623416) (lf 105014769352746) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1206980094371930122) (lf 981874339434151964) (lf 114360618139684) (lf 1206980094371930122)) (node (lf 3959873587) (lf 819750793317302296) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 981880382721572910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034801) (lf 118760544919622) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237015) (lf 981891933365026870) (lf 114360349753382) (lf 1237015)) (node (lf 105565532897448) (lf 837764099160358940) (lf 105565532897448) (lf 105565532897448)) (node (lf 942181) (lf 981897974907617358) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 7748263089678137262088) (lf 3162411) (lf 3162411))) (node (node (lf 778255) (lf 100059182202896) (lf 118760543928368) (lf 778255)) (node (lf 1630279) (lf 927836092513239080) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 1004423672578670604) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359063) (lf 134154378346504) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617434119) (lf 117658683621392) (lf 828743699055116308) (lf 2617434119)) (node (lf 10994736874783047434250) (lf 117654187327504) (lf 114362497728582) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 954876382243618894) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 14497079344) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 878301994170105896) (lf 118759201587236) (lf 11745222795)) (node (lf 3825508373) (lf 864793387331960856) (lf 3825508373) (lf 3825508373)) (node (lf 138003407855819) (lf 981884780768084022) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 1004423676739420234) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598984) (lf 102265520914490) (lf 828755793683021866) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 783712103512260636) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 1135024762164019286) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 828737101985251336) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627507527822) (lf 954848888546885648) (lf 134155183292464) (lf 8191210140627507527822)) (node (lf 1663051) (lf 9297942731852075089960) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 945837291984273428) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 882782497342259212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677795333) (lf 95668450738200) (lf 972878684514353172) (lf 1677795333)) (node (lf 11611226252) (lf 837755296490422296) (lf 134153975464010) (lf 11611226252)) (node (lf 121510330785989) (lf 1135026964408533082) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153060609606975708) (lf 134155385323570) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1812111379) (lf 113262785298510) (lf 118760409694244) (lf 1812111379)) (node (lf 135802102669491) (lf 113256140750872) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 981886981401952314) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490065) (lf 990907373118521426) (lf 3490065) (lf 3490065))) (node (node (lf 8043618171440365453450) (lf 1080969474624847936) (lf 936859784576581674) (lf 8043618171440365453450)) (node (lf 138551351410844) (lf 7600923335263932383260) (lf 138551351410844) (lf 138551351410844)) (node (lf 1958119) (lf 882780300131205128) (lf 1958119) (lf 1958119)) (node (lf 3506497) (lf 936842190108573704) (lf 3506497) (lf 3506497))) (node (node (lf 319523) (lf 1134999473395925008) (lf 1098993769745367090) (lf 319523)) (node (lf 14832722117) (lf 927833888658145320) (lf 14832722117) (lf 14832722117)) (node (lf 16846332147) (lf 105015708942372) (lf 16846332147) (lf 16846332147)) (node (lf 3506545) (lf 990868890009862156) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 7231952416195958210572) (lf 90117)) (node (lf 1466531) (lf 113261241024528) (lf 7453367412465659838520) (lf 1466531)) (node (lf 14832771213) (lf 963862685677174824) (lf 14832771213) (lf 14832771213)) (node (lf 16846315731) (lf 111063492804644) (lf 16846315731) (lf 16846315731))) (node (node (lf 79790579942186610048679940) (lf 107214866432024) (lf 882786898073387028) (lf 79790579942186610048679940)) (node (lf 91277957943850287122169870) (lf 981870486713761816) (lf 14497218668) (lf 91277957943850287122169870)) (node (lf 121510599237829) (lf 1135039059036438640) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007735) (lf 945860937456959544) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 119859855065178) (lf 945864778902454308) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1080980466318344216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406669852) (lf 7822347334334842257472) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3490073) (lf 134155385585746) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 107215269593152) (lf 114360618680362) (lf 10477894764999764770828)) (node (lf 1581247) (lf 8855301932278463594524) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 118756383383560) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 118756382998536) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 3473791) (lf 118761215590412) (lf 1204363)) (node (lf 100617059360903) (lf 95665565057040) (lf 134154378739768) (lf 100617059360903)) (node (lf 114912858267791) (lf 981880387821846574) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147447) (lf 1004403883113906214) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 1098999265290321940) (lf 11476770955)) (node (lf 62126769446959) (lf 100067101294616) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 864786794020339758) (lf 1761367) (lf 1761367)) (node (lf 2023663) (lf 1004423676336767044) (lf 2023663) (lf 2023663))) (node (node (lf 1946329093) (lf 981880387217866798) (lf 990907372917112868) (lf 1946329093)) (node (lf 4362543145) (lf 7084306414808068325404) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 8855419045659984740416) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 16376127596) (lf 3195173) (lf 3195173))) (node (node (lf 14832345237) (lf 10939727968) (lf 990893079265738800) (lf 14832345237)) (node (lf 614467) (lf 981870488727535644) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 860288693293219852) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 8117450172732132589576) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630814725) (lf 95668450738192) (lf 990873288056274964) (lf 4630814725)) (node (lf 31338833158153) (lf 981890277923356688) (lf 134154378838084) (lf 31338833158153)) (node (lf 102157552558725185994768402) (lf 102266124894266) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615731) (lf 122610043404330) (lf 8389615731) (lf 8389615731))) (node (node (lf 11610988683) (lf 107212853477404) (lf 107756703318052) (lf 11610988683)) (node (lf 133603213631667) (lf 95663954444312) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777878) (lf 9298239972726016966702) (lf 1777878) (lf 1777878)) (node (lf 8657838145) (lf 122608834936902) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 972878685722312742) (lf 12282159251)) (node (lf 1531963) (lf 981879287236476956) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 963886874932985940) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 666607514057605128) (lf 3326251) (lf 3326251))) (node (node (lf 1564833) (lf 6442647568) (lf 134153975185456) (lf 1564833)) (node (lf 127008023109831) (lf 1080958479844114472) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 81370236092436) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 134154915217416) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 13087014928) (lf 118757188304916) (lf 11208302727)) (node (lf 102815948431499) (lf 1135026961187029008) (lf 134154915725382) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 981901278542774356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889492573) (lf 16376127536) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 927837190347636870) (lf 107213658980392) (lf 891813885987192868) (lf 927837190347636870)) (node (lf 31339772796967) (lf 1080966172666970136) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 9298239977124063477814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293449) (lf 115462680338514) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 1135009371618508858) (lf 134151827488810) (lf 6107144219)) (node (lf 12550774941) (lf 7822239228152575868956) (lf 12550774941) (lf 12550774941)) (node (lf 1876069) (lf 131949449314400) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 990866690986508296) (lf 3522871) (lf 3522871))) (node (node (lf 6509830173) (lf 85769960259600) (lf 882803390747803698) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 7084387486198430908456) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 1004423673115541524) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342691) (lf 990868890009763852) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 8117396131735627300876) (lf 155659)) (node (lf 30239724216359) (lf 11543511056) (lf 882806689282687032) (lf 30239724216359)) (node (lf 120960239353996) (lf 9298140890235679752232) (lf 120960239353996) (lf 120960239353996)) (node (lf 139104664576213) (lf 14967046180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 92368171745412) (lf 117658683621400) (lf 1098987170662236180) (lf 92368171745412)) (node (lf 131403384971431) (lf 1134992876326060056) (lf 990910679370924114) (lf 131403384971431)) (node (lf 119311307415701) (lf 7822239238048180518958) (lf 119311307415701) (lf 119311307415701)) (node (lf 974943) (lf 134153237889080) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 131954482970736) (lf 134153706717220) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 119853210615832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 927847084408291392) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391773) (lf 14497079404) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 113260637192270) (lf 828760191729549360) (lf 10478164980977407000588)) (node (lf 1581121) (lf 927827293198991388) (lf 1581121) (lf 1581121)) (node (lf 16175128745) (lf 74774039224328) (lf 16175128745) (lf 16175128745)) (node (lf 3211591) (lf 1098976174740488200) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 107215269134371) (lf 1098993767195230220) (lf 1597587)) (node (lf 8486285992611741450374) (lf 100062001020944) (lf 1098993770148020280) (lf 8486285992611741450374)) (node (lf 131405532684431) (lf 1135002775152721966) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880247) (lf 118758396649510) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 878304192388087836) (lf 882796790993436708) (lf 13624500363)) (node (lf 62125695639569) (lf 116559775957016) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415315) (lf 927837188803641390) (lf 135804250415315) (lf 135804250415315)) (node (lf 1958079) (lf 134153572704324) (lf 1958079) (lf 1958079))) (node (node (lf 117108525670533) (lf 107214061633582) (lf 14496399396) (lf 117108525670533)) (node (lf 8120639529) (lf 8043537106642709839900) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088922204) (lf 105561170116672) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3326245) (lf 630578717038575624) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 1135039058432458864) (lf 114362363183152) (lf 270359)) (node (lf 1663171) (lf 1134992876326617116) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 909804096918732812) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 936859782294880264) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 102265520603152) (lf 8117315071340380995604) (lf 10000375941)) (node (lf 12416524455) (lf 1135012667535654928) (lf 134154915708996) (lf 12416524455)) (node (lf 120410953392339) (lf 954868685662224448) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599027) (lf 105015306240048) (lf 16980599027) (lf 16980599027))) (node (node (lf 11611119757) (lf 89620667629596) (lf 14495907876) (lf 11611119757)) (node (lf 1089973376620322978) (lf 837769590141796376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626072629275) (lf 7822284278442500816950) (lf 67626072629275) (lf 67626072629275)) (node (lf 141304157569216) (lf 114362766057546) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14429905047) (lf 927848738104918074) (lf 1098986072358551590) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 1135001674567352348) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 116556286394452) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 936830095480487944) (lf 3211569) (lf 3211569))) (node (node (lf 1564827) (lf 756690501989793808) (lf 16376266800) (lf 1564827)) (node (lf 1035941177349128326) (lf 6862972514117985091624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 801722103908155412) (lf 16175194343) (lf 16175194343)) (node (lf 3277149) (lf 666609713080860684) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208417415) (lf 13087211536) (lf 7231925398996240449556) (lf 11208417415)) (node (lf 129205167055019) (lf 131949449314320) (lf 114362766164042) (lf 129205167055019)) (node (lf 46734814781461) (lf 1135023665873649748) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245789) (lf 891810589130145842) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26940249612301) (lf 100067102187574) (lf 118759604289572) (lf 26940249612301)) (node (lf 65424633258023) (lf 954868679756480536) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 864793391090106426) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 120960238477404) (lf 3260685) (lf 3260685))) (node (node (lf 10537361555) (lf 954870336271843392) (lf 7453313361573549899818) (lf 10537361555)) (node (lf 16980123821) (lf 8855256896282189807644) (lf 16980123821) (lf 16980123821)) (node (lf 2007269) (lf 666607518017028104) (lf 2007269) (lf 2007269)) (node (lf 3506491) (lf 6789149491433807593480) (lf 3506491) (lf 3506491))) (node (node (lf 4362346513) (lf 819747494782369808) (lf 1098987172675502130) (lf 4362346513)) (node (lf 15772377291) (lf 9297996775047603634216) (lf 15772377291) (lf 15772377291)) (node (lf 17248952529) (lf 134150351478804) (lf 17248952529) (lf 17248952529)) (node (lf 3309933) (lf 972868788372684812) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 972885281047347212) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 819750793317302288) (lf 8117459206319666413624) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 1080956277599633448) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554908754132) (lf 12818677796) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1006739467) (lf 13087014936) (lf 118761215655956) (lf 1006739467)) (node (lf 1071961176664260774) (lf 837761893560287256) (lf 120960775454812) (lf 1071961176664260774)) (node (lf 134705007206549) (lf 9297978763947629002798) (lf 134705007206549) (lf 134705007206549)) (node (lf 2105591) (lf 909834889686761540) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 138551552737404) (lf 990902974870536228) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 138546787385368) (lf 3825655833) (lf 3825655833)) (node (lf 16980353237) (lf 8855392024062220468288) (lf 16980353237) (lf 16980353237)) (node (lf 3522845) (lf 16376332383) (lf 3522845) (lf 3522845))) (node (node (lf 10537361549) (lf 981902379597906006) (lf 97863783039024) (lf 10537361549)) (node (lf 96718788228421268019740704) (lf 8855392004271011168284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131956832239784) (lf 860268902083624972) (lf 131956832239784) (lf 131956832239784)) (node (lf 3424585) (lf 972878683709046792) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 138549404860483) (lf 1098999264753451020) (lf 1409359877)) (node (lf 26940786663461) (lf 864793387331960848) (lf 990893080339775544) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 963870387358842934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1112522164304265398) (lf 134153237741606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15944059559941) (lf 927848736091652124) (lf 990883183660941348) (lf 15944059559941)) (node (lf 11216124826914795094032) (lf 131952938975256) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 954858786567913518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658067569) (lf 122609506762822) (lf 8658067569) (lf 8658067569))) (node (node (lf 116558232961156) (lf 864791194952532022) (lf 16375447588) (lf 116558232961156)) (node (lf 66524816023577) (lf 9297915703657241051164) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 1135012667536113728) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3309863) (lf 6789032397843495747592) (lf 3309863) (lf 3309863))) (node (node (lf 778267) (lf 92361661284368) (lf 107759387836464) (lf 778267)) (node (lf 15369674949) (lf 783720904437121064) (lf 15369674949) (lf 15369674949)) (node (lf 13429788193594314408036) (lf 118756651819020) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227987) (lf 118761215557640) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 113260637044752) (lf 972870987932844052) (lf 1105927)) (node (lf 1400875) (lf 1080980466318344208) (lf 972888583474593862) (lf 1400875)) (node (lf 120410819158163) (lf 1080969475228827712) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315739) (lf 111057050353712) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 1135014318951071772) (lf 882803388063301668) (lf 5301739535)) (node (lf 3825623077) (lf 1080963973643681816) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 927841585239539766) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 122610043666506) (lf 3219847) (lf 3219847))) (node (node (lf 10330320810210796666888) (lf 963877535123947578) (lf 114360350244902) (lf 10330320810210796666888)) (node (lf 12550758555) (lf 7600842270470639566876) (lf 12550758555) (lf 12550758555)) (node (lf 1892515) (lf 981902372954128470) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 1098959682065825800) (lf 3375413) (lf 3375413))) (node (node (lf 1826967) (lf 837755296490422288) (lf 120960775323696) (lf 1826967)) (node (lf 180324605132808) (lf 783718700582027304) (lf 180324605132808) (lf 180324605132808)) (node (lf 16040943791) (lf 891794096455729172) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 8117234002149041668108) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 107212852920344) (lf 7305739396888977145876) (lf 1122313)) (node (lf 8633913990596238000266) (lf 94568469200920) (lf 118760812675146) (lf 8633913990596238000266)) (node (lf 119311307530437) (lf 119858310938714) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249050869) (lf 990896933328093234) (lf 17249050869) (lf 17249050869))) (node (node (lf 10035244966473436872712) (lf 105564660326464) (lf 909834881834975268) (lf 10035244966473436872712)) (node (lf 93696104730989123407757334) (lf 1080969471201902616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 954865383637680186) (lf 68725718605909) (lf 68725718605909)) (node (lf 3408145) (lf 118761350226002) (lf 3408145) (lf 3408145))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 936856486041649194) (lf 14698111123)) (node (lf 138551351525548) (lf 8855274910680699322396) (lf 138551351525548) (lf 138551351525548)) (node (lf 7986798663) (lf 105012487651336) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 8117315064743311228936) (lf 3408193) (lf 3408193))) (node (node (lf 12886220956) (lf 92365419511824) (lf 990906279176929330) (lf 12886220956)) (node (lf 14027415749) (lf 864783495485456424) (lf 14027415749) (lf 14027415749)) (node (lf 7986896947) (lf 105014769303588) (lf 7986896947) (lf 7986896947)) (node (lf 3408241) (lf 828739301008605196) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 936857583540027404) (lf 1138823)) (node (lf 96218610196615) (lf 963865983540641808) (lf 1098989372101443640) (lf 96218610196615)) (node (lf 114912858300615) (lf 864786797510000686) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 16375341092) (lf 2023543) (lf 2023543))) (node (node (lf 5033385995) (lf 138551552344088) (lf 1098993767732101140) (lf 5033385995)) (node (lf 35737416622121) (lf 1080956277062172696) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406036) (lf 7822284274044454305838) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056439) (lf 1004418178778546244) (lf 2056439) (lf 2056439))) (node (node (lf 1946361877) (lf 864786790262095907) (lf 120960238452772) (lf 1946361877)) (node (lf 66524816023607) (lf 774711505353768988) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135028616763703452) (lf 8855401031261475225664) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3473695) (lf 122610311331932) (lf 3473695) (lf 3473695))) (node (node (lf 10805813389) (lf 119859854442586) (lf 909828284765110320) (lf 10805813389)) (node (lf 1153027620231119008) (lf 963856088607408156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 1004393985764278284) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 7453367386077380771848) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 107212852920336) (lf 882786895388770324) (lf 2483134469)) (node (lf 26940786663433) (lf 1135009369000722448) (lf 909834884116725828) (lf 26940786663433)) (node (lf 1728595) (lf 100067101835318) (lf 1728595) (lf 1728595)) (node (lf 206716307161144) (lf 882810541734133802) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 1206980094170578948) (lf 981891931620196380) (lf 118758664650788) (lf 1206980094170578948)) (node (lf 3959840787) (lf 837765192095219736) (lf 3959840787) (lf 3959840787)) (node (lf 14564376788) (lf 1080959575597514798) (lf 14564376788) (lf 14564376788)) (node (lf 8658034785) (lf 118760544133190) (lf 8658034785) (lf 8658034785))) (node (node (lf 3691192343) (lf 100066497658934) (lf 118758396264486) (lf 3691192343)) (node (lf 105565532897448) (lf 864785696924631068) (lf 105565532897448) (lf 105565532897448)) (node (lf 827427) (lf 113257751511118) (lf 827427) (lf 827427)) (node (lf 3195179) (lf 972854494452875272) (lf 3195179) (lf 3195179))) (node (node (lf 86441664369572614215221262) (lf 102258473893904) (lf 134153706717232) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 954857690277511208) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441399517284) (lf 76973062479884) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424599) (lf 972892977360420872) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 117660831105040) (lf 882786895388868628) (lf 4764917767)) (node (lf 10994736881380117200906) (lf 1080981565829988368) (lf 134154378854470) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 113261241172046) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846119099) (lf 14967046192) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 878304193193394216) (lf 990889780730806308) (lf 13892706443)) (node (lf 169328549183524) (lf 927843783054671896) (lf 169328549183524) (lf 169328549183524)) (node (lf 120410684874907) (lf 1080963973644025910) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 111057922941002) (lf 3318163) (lf 3318163))) (node (node (lf 10330428900450345582600) (lf 107214866743354) (lf 882798990016774186) (lf 10330428900450345582600)) (node (lf 9224227823600260169882) (lf 8855220867485170778140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1080983764853325914) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 882780298319003656) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 963856087935844368) (lf 16375447600) (lf 1318945)) (node (lf 50033081278475) (lf 7084369471799921393704) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 1004418175557320724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539297) (lf 891789696731217932) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 107214061027352) (lf 8117396136133673811988) (lf 22541666230281)) (node (lf 1433647) (lf 864776894657298456) (lf 118761350365266) (lf 1433647)) (node (lf 134705007206611) (lf 131952938975328) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056891) (lf 882810542673657912) (lf 1056891) (lf 1056891))) (node (node (lf 3422724115) (lf 116561320181844) (lf 990899676335603748) (lf 3422724115)) (node (lf 101717107859607) (lf 113257751363608) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 1080966172667281466) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522833) (lf 1004423677276291154) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 1080971125838446656) (lf 8117477213021594533930) (lf 1286173)) (node (lf 532543) (lf 7822284264148849655836) (lf 532543) (lf 532543)) (node (lf 2023655) (lf 909801897895477256) (lf 2023655) (lf 2023655)) (node (lf 3522881) (lf 765686710691774472) (lf 3522881) (lf 3522881))) (node (node (lf 352291) (lf 95669054717968) (lf 118759202062386) (lf 352291)) (node (lf 13624713357) (lf 954855486422417448) (lf 13624713357) (lf 13624713357)) (node (lf 16443662547) (lf 107764957872164) (lf 16443662547) (lf 16443662547)) (node (lf 3539313) (lf 76973062094860) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7305739392490930634764) (lf 155653)) (node (lf 2751766533) (lf 116559775957008) (lf 936856486981173304) (lf 2751766533)) (node (lf 14832672909) (lf 9298122875837170237480) (lf 14832672909) (lf 14832672909)) (node (lf 16846315699) (lf 111057050353700) (lf 16846315699) (lf 16846315699))) (node (node (lf 92368171745412) (lf 105564055535640) (lf 1098986071150592020) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 85768349646872) (lf 16376332496) (lf 91277957943850287122137102)) (node (lf 134705007239381) (lf 138550008840312) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007727) (lf 118760075100216) (lf 1007727) (lf 1007727))) (node (node (lf 12013707411) (lf 11544060000) (lf 118760543928356) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1135023662652096536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 7896134310629814681664) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3522841) (lf 120960776134748) (lf 3522841) (lf 3522841))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 134154378625066) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 864776898415689756) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 122610043125768) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 134149545787400) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 3506559) (lf 990906276626792460) (lf 1335435)) (node (lf 127005875364007) (lf 1135002771930857488) (lf 972892980581646392) (lf 127005875364007)) (node (lf 131405666967695) (lf 95669055127598) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798647) (lf 882796792805621798) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 134150351585300) (lf 13624254603)) (node (lf 62125695688721) (lf 102266124582936) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248672278) (lf 9298023799943902789678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023647) (lf 107764958199876) (lf 2023647) (lf 2023647))) (node (node (lf 46731190509573) (lf 95668451147822) (lf 115455969345572) (lf 46731190509573)) (node (lf 4362543129) (lf 7600815248872875294748) (lf 4362543129) (lf 4362543129)) (node (lf 1827035) (lf 981890279936835648) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 16375447647) (lf 3227941) (lf 3227941))) (node (node (lf 14832345229) (lf 13087211616) (lf 101162317971504) (lf 14832345229)) (node (lf 680003) (lf 9298140883638609985564) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 882810539720867852) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 882780301003620360) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9463472261) (lf 107214061027344) (lf 81371108507668) (lf 9463472261)) (node (lf 31339370061833) (lf 105559559241744) (lf 1098993770953326660) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 1080966176693944378) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 990896932791222314) (lf 8389615707) (lf 8389615707))) (node (node (lf 95118293049477) (lf 1080953531236483100) (lf 111055640854564) (lf 95118293049477)) (node (lf 133602945163411) (lf 1080959575597105176) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777876) (lf 1135002771931463726) (lf 1777876) (lf 1777876)) (node (lf 17249050865) (lf 134153707708486) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642899) (lf 864793393975787578) (lf 8117396146029278461990) (lf 14429642899)) (node (lf 11584834533905444192282) (lf 94568469757980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 9298122900026426048596) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 6789068426640514777096) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 131948911722512) (lf 14497218608) (lf 1826977)) (node (lf 118211393151111) (lf 94569275260968) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 747678908379611156) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 990866692060708872) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 131952334995472) (lf 990873288056373268) (lf 13355786375)) (node (lf 129205167038635) (lf 131948912312336) (lf 990900776921169990) (lf 129205167038635)) (node (lf 1744981) (lf 116559776055380) (lf 1744981) (lf 1744981)) (node (lf 1711438235534573676) (lf 16375341104) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 26939175854093) (lf 1135014319756378152) (lf 909828284765110308) (lf 26939175854093)) (node (lf 31339772796951) (lf 102262634922008) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 1135007169977974838) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 14497218751) (lf 3178765) (lf 3178765))) (node (node (lf 3959644171) (lf 1135014320964337722) (lf 7231925411090868355114) (lf 3959644171)) (node (lf 16980074669) (lf 7896026204447548293148) (lf 16980074669) (lf 16980074669)) (node (lf 7315693637) (lf 1135039055815114848) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 74774038741000) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 1134992876326060048) (lf 1098986073163857970) (lf 2214797329)) (node (lf 14698537163) (lf 837761896110571560) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242032) (lf 81371108990996) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3178861) (lf 76973061996556) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 828739304498331660) (lf 548875)) (node (lf 56628003266567) (lf 131952938975248) (lf 1098986073566511160) (lf 56628003266567)) (node (lf 120959836651660) (lf 1080956277062631464) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104664461525) (lf 120959097602084) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11275411590) (lf 117660831105048) (lf 972888580119150612) (lf 11275411590)) (node (lf 131403384971407) (lf 94569274605592) (lf 134154915823698) (lf 131403384971407)) (node (lf 134704738771093) (lf 819750796135940142) (lf 134704738771093) (lf 134704738771093)) (node (lf 909407) (lf 891820491177246788) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 11544060024) (lf 114362765885476) (lf 12013756563)) (node (lf 1515577) (lf 1135026961187029016) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 9298086860234290741312) (lf 16980353243) (lf 16980353243)) (node (lf 3440925) (lf 14496399455) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875768844) (lf 113262784675918) (lf 882803388063301680) (lf 10478164982626875768844)) (node (lf 11806208975238511067168) (lf 9298086840443081441308) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175112361) (lf 134149545910280) (lf 16175112361) (lf 16175112361)) (node (lf 3227975) (lf 7231952413996934955016) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 105564055560256) (lf 990910674673303564) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1080963973643681808) (lf 990910677626093624) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 837769597792239670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781975) (lf 122610043371558) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 114360349671460) (lf 7453250302387237781643)) (node (lf 62126769446929) (lf 117659287601176) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415303) (lf 7896161322331974303790) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445859000902036996286) (lf 134155385471044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85771907383428) (lf 1135002774548742190) (lf 16376332324) (lf 85771907383428)) (node (lf 8120639513) (lf 756690505747988508) (lf 8120639513) (lf 8120639513)) (node (lf 1585320401457348640) (lf 1135012667535917120) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162407) (lf 6124949611188743929864) (lf 3162407) (lf 3162407))) (node (node (lf 778273) (lf 138549404860536) (lf 945863679390810160) (lf 778273)) (node (lf 1728707) (lf 1080949680529866780) (lf 1728707) (lf 1728707)) (node (lf 1126030764498567338) (lf 114358605307916) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539279) (lf 972888579313844232) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 107214866432016) (lf 1098969578475929620) (lf 13221601413)) (node (lf 11342766217) (lf 113257751363600) (lf 990899677409542212) (lf 11342766217)) (node (lf 133605092925651) (lf 963875884916981824) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599019) (lf 107764957872176) (lf 16980599019) (lf 16980599019))) (node (node (lf 774704907278172292) (lf 85769960579100) (lf 120952453464100) (lf 774704907278172292)) (node (lf 1089971177395601554) (lf 864791188308672536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961290) (lf 864791190456238134) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 945866978798223434) (lf 3162371) (lf 3162371))) (node (node (lf 963870385950048390) (lf 954865386523361338) (lf 972886382303821862) (lf 963870385950048390)) (node (lf 12550824107) (lf 6715398554930970476572) (lf 12550824107) (lf 12550824107)) (node (lf 1925351) (lf 1135023662652194900) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 972858892499451912) (lf 3244337) (lf 3244337))) (node (node (lf 1826971) (lf 94568469200912) (lf 118761349333040) (lf 1826971)) (node (lf 1035945575395639430) (lf 7084333443002902364200) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194319) (lf 860288693830090772) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 6789068428839538032652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 138549404860432) (lf 936846588960456724) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 1135039055815114768) (lf 134154378887242) (lf 6862972516324592599178)) (node (lf 51132995510293) (lf 117659287683158) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599029) (lf 118760075051058) (lf 16980599029) (lf 16980599029))) (node (node (lf 26940249612297) (lf 107214598930486) (lf 990893079265738788) (lf 26940249612297)) (node (lf 93694038668630720082395158) (lf 963875879145439256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817045) (lf 927843784262795322) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293453) (lf 122610312151132) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 963875884313002048) (lf 936849888971784234) (lf 12550643867)) (node (lf 16980123805) (lf 819740902141902876) (lf 16980123805) (lf 16980123805)) (node (lf 1876165) (lf 105012487553032) (lf 1876165) (lf 1876165)) (node (lf 3522875) (lf 7231871349203642138632) (lf 3522875) (lf 3522875))) (node (node (lf 6509830161) (lf 837761893560287248) (lf 8117477217419641045042) (lf 6509830161)) (node (lf 14698504331) (lf 7822284270745919422504) (lf 14698504331) (lf 14698504331)) (node (lf 140753663541456) (lf 134155385077780) (lf 140753663541456) (lf 140753663541456)) (node (lf 3342701) (lf 1098969577939058700) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 8117450174931155845132) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 837765192095219728) (lf 891813888537444408) (lf 88859811084653856798556166)) (node (lf 12322920488879339946054) (lf 9298239969427482083368) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 134706416615636) (lf 7248535588) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2885787659) (lf 10939727896) (lf 990906277163663380) (lf 2885787659)) (node (lf 1071961176664260750) (lf 864783491727163416) (lf 134155184308316) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 7084387489496965791790) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105583) (lf 909834883244310596) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 819750800632234030) (lf 111057922768932) (lf 1220629)) (node (lf 8120639543) (lf 131949449314328) (lf 8120639543) (lf 8120639543)) (node (lf 14832803997) (lf 954868682172563520) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 16376389848) (lf 3359007) (lf 3359007))) (node (node (lf 14832345243) (lf 117658683703382) (lf 134152364376112) (lf 14832345243)) (node (lf 12953526433) (lf 954848890963263516) (lf 12953526433) (lf 12953526433)) (node (lf 15436906664) (lf 666609717040283660) (lf 15436906664) (lf 15436906664)) (node (lf 3457353) (lf 8117396129536604045320) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 10938941456) (lf 134149814714380) (lf 2483101701)) (node (lf 31338833174565) (lf 954865381221548048) (lf 1098999267706241080) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 981884785868357686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 206716776947830) (lf 134151559438374) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 9887580933094851559428) (lf 963859940924637212) (lf 134151558971428) (lf 9887580933094851559428)) (node (lf 11216124835161333628944) (lf 11543707672) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9076798002144061571222) (lf 963865984212058158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658067553) (lf 945864779774967878) (lf 8658067553) (lf 8658067553))) (node (node (lf 954848892909928580) (lf 878307492667850806) (lf 828753594659766310) (lf 954848892909928580)) (node (lf 66524279021593) (lf 783720903631814684) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 954876377143345230) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 7231754255613330292744) (lf 3326247) (lf 3326247))) (node (node (lf 188431) (lf 11542921232) (lf 134153572483120) (lf 188431)) (node (lf 14295801989) (lf 819749701456150568) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 122610043158540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 990906276358357000) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 113262784528400) (lf 1098971777499217940) (lf 2617319431)) (node (lf 32438747488267) (lf 116556286296080) (lf 118761216065606) (lf 32438747488267)) (node (lf 133605361377491) (lf 105564659974208) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 13959422000) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239499) (lf 94569275613224) (lf 114361155076132) (lf 3154239499)) (node (lf 3825623061) (lf 100063611633688) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139083) (lf 954863183003811894) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 990902981514461258) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450345598996) (lf 981886984287633466) (lf 134154378592294) (lf 10330428900450345598996)) (node (lf 16845856939) (lf 7895990175650529263644) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 117655798022230) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 747672307484622856) (lf 3391797) (lf 3391797))) (node (node (lf 1564815) (lf 864776894657298448) (lf 14496399408) (lf 1564815)) (node (lf 22012280840) (lf 8855220874082240544808) (lf 22012280840) (lf 22012280840)) (node (lf 16040911055) (lf 909808494965243924) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 1098959682334261260) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13745036271623) (lf 11544059928) (lf 7453313349478921994260) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 783712100156669976) (lf 134154915758154) (lf 8633913991695749628042)) (node (lf 134704738771155) (lf 1080983768879988826) (lf 134704738771155) (lf 134704738771155)) (node (lf 17249050845) (lf 1004423675128807474) (lf 17249050845) (lf 17249050845))) (node (node (lf 1204243) (lf 107215270019136) (lf 114362363183140) (lf 1204243)) (node (lf 101717107957927) (lf 105561169854488) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 963872581281824826) (lf 51133398294557) (lf 51133398294557)) (node (lf 3440913) (lf 118761349439570) (lf 3440913) (lf 3440913))) (node (node (lf 14698111115) (lf 105564055797824) (lf 1098986072626987050) (lf 14698111115)) (node (lf 138551351525532) (lf 837755300651417628) (lf 138551351525532) (lf 138551351525532)) (node (lf 7986798631) (lf 828737104602660872) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 747672312182259720) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 1080956277062172688) (lf 134154378690610) (lf 1335331)) (node (lf 14832771275) (lf 9298023796645367906344) (lf 14832771275) (lf 14832771275)) (node (lf 7718199347) (lf 12818186276) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 114358604922892) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 972886380558991372) (lf 1204359)) (node (lf 127005338443943) (lf 981880382318559248) (lf 118761215950904) (lf 127005338443943)) (node (lf 131405666967755) (lf 927837192293302318) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147507) (lf 16376389668) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033517067) (lf 878294296783290396) (lf 990910675210174484) (lf 5033517067)) (node (lf 26941189333009) (lf 92367030124568) (lf 26941189333009) (lf 26941189333009)) (node (lf 9002984002601856041108) (lf 7896071250339426730030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056431) (lf 118760409915460) (lf 2056431) (lf 2056431))) (node (node (lf 46731190542357) (lf 864786796906020910) (lf 13959528484) (lf 46731190542357)) (node (lf 31339772715033) (lf 6420223628153316507676) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 963875881427320896) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 134155184103516) (lf 3490079) (lf 3490079))) (node (node (lf 14832378013) (lf 119859854639194) (lf 114361557778480) (lf 14832378013)) (node (lf 1597507) (lf 963856090218020892) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 105012756086796) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 936856483759947784) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 107213658325008) (lf 114359141695508) (lf 4630618117)) (node (lf 31338833174537) (lf 927847081589604368) (lf 1098989372906750020) (lf 31338833174537)) (node (lf 50033618231379) (lf 1135007173199233078) (lf 50033618231379) (lf 50033618231379)) (node (lf 1693423836756623416) (lf 882798991828877354) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1206980094371930116) (lf 85768349704220) (lf 990885382684229668) (lf 1206980094371930116)) (node (lf 7718002739) (lf 864786790262095896) (lf 7718002739) (lf 7718002739)) (node (lf 14564376788) (lf 95665565466670) (lf 14564376788) (lf 14564376788)) (node (lf 8658034753) (lf 122610043633734) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838675991) (lf 107214598307894) (lf 134151559053350) (lf 5838675991)) (node (lf 12886417590) (lf 927836091707932700) (lf 12886417590) (lf 12886417590)) (node (lf 876647) (lf 1135020364117311566) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 8117197971152999383048) (lf 3244331) (lf 3244331))) (node (node (lf 1319067) (lf 105557411430416) (lf 114362765885488) (lf 1319067)) (node (lf 6912860231) (lf 963864889532268584) (lf 6912860231) (lf 6912860231)) (node (lf 1639378441600868452) (lf 134153237528588) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473751) (lf 1098993766926794760) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4765048839) (lf 119857706909712) (lf 891794094777827348) (lf 4765048839)) (node (lf 102816082665643) (lf 119853210615824) (lf 972892981521170502) (lf 102816082665643)) (node (lf 8043744303020015894674) (lf 1080977171810222158) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298289549712696230074) (lf 122610311200816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 878307491728326696) (lf 97863783039012) (lf 11745222791)) (node (lf 169328549183508) (lf 954865381221548056) (lf 169328549183508) (lf 169328549183508)) (node (lf 138003407855771) (lf 100063611977782) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 134153976143946) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 114360618188842) (lf 1269787)) (node (lf 12953542829) (lf 783712105122873372) (lf 12953542829) (lf 12953542829)) (node (lf 1990819) (lf 119854821277786) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 891787497707962376) (lf 3408183) (lf 3408183))) (node (node (lf 2214830105) (lf 981870486713761808) (lf 936849889508655154) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 819747497601056808) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 118760074805268) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 114358604824588) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1677860873) (lf 100066497314840) (lf 828743702544842772) (lf 1677860873)) (node (lf 26941189349415) (lf 927827290380009496) (lf 990907380701823058) (lf 26941189349415)) (node (lf 134704470319301) (lf 11543707744) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056887) (lf 882806688410271800) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 117659288232022) (lf 107759387836452) (lf 5570207763)) (node (lf 135802102669479) (lf 1135020364117164056) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 102262635233338) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375385) (lf 115455969452114) (lf 3375385) (lf 3375385))) (node (node (lf 51129237069837) (lf 105561169854499) (lf 1098989371161919530) (lf 51129237069837)) (node (lf 516155) (lf 7896071240443822080028) (lf 516155) (lf 516155)) (node (lf 1892551) (lf 114358336872456) (lf 1892551) (lf 1892551)) (node (lf 3547567) (lf 828737101985349640) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 100067101294608) (lf 134154915561522) (lf 417827)) (node (lf 14832722061) (lf 954855488033030184) (lf 14832722061) (lf 14832722061)) (node (lf 16443662515) (lf 107758515421220) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 134149814222860) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 936849886958518284) (lf 286725)) (node (lf 10773348921001831055364) (lf 117659287601168) (lf 972885284000137272) (lf 10773348921001831055364)) (node (lf 120960239354052) (lf 981877084186689576) (lf 120960239354052) (lf 120960239354052)) (node (lf 16309182643) (lf 13959421988) (lf 16309182643) (lf 16309182643))) (node (node (lf 9195012228) (lf 107215269134360) (lf 972886381095862292) (lf 9195012228)) (node (lf 91277957943849737030778894) (lf 1080949679992307736) (lf 134155184242780) (lf 91277957943849737030778894)) (node (lf 121510599237781) (lf 6863008546213539004462) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007711) (lf 122610043519032) (lf 1007711) (lf 1007711))) (node (node (lf 14161191059) (lf 13087637600) (lf 990900775847247908) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 117654187327512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 8043708263219759530048) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 120960775348316) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875818004) (lf 1135014321366990912) (lf 1098993769208496170) (lf 10478164982626875818004)) (node (lf 1564855) (lf 7896134290838605381660) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 990866691188293640) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 6789203534629336137736) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3539327) (lf 114358605414412) (lf 1597579)) (node (lf 6715398561535624495238) (lf 864791188308672528) (lf 8117513249515194957880) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 1080959579624177710) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 114360350138406) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 878301993364799516) (lf 91262686642212) (lf 11476787339)) (node (lf 35737416572945) (lf 105564659515416) (lf 35737416572945) (lf 35737416572945)) (node (lf 12618104422856248573974) (lf 7822347324439237607470) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023615) (lf 107759388057668) (lf 2023615) (lf 2023615))) (node (node (lf 5704491029) (lf 107214061436974) (lf 134154512121892) (lf 5704491029)) (node (lf 8120705081) (lf 7822176177757792567324) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 9298140903429819285568) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 16376389740) (lf 3260709) (lf 3260709))) (node (node (lf 8117288054694580748428) (lf 138549404860512) (lf 134152767078448) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1080949679992864796) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 882782499154460684) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 1098986070345285640) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000343173) (lf 100066497314832) (lf 134150350995476) (lf 10000343173)) (node (lf 10920688686960707141640) (lf 1080969471201902608) (lf 990910678431400004) (lf 10920688686960707141640)) (node (lf 102158438020455122562727954) (lf 102266125090874) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 1004423674591936554) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 1080971123422527516) (lf 13959036964) (lf 10537246853)) (node (lf 133603213598867) (lf 95665565057048) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 837769592691966006) (lf 1794139) (lf 1794139)) (node (lf 17249050817) (lf 134153706922054) (lf 17249050817) (lf 17249050817))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 1098979475288686630) (lf 12282159239)) (node (lf 11585104751532957909034) (lf 1080958479038808092) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 981901273442500692) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 7231790284410349322248) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 8053260304) (lf 120960238452784) (lf 1269911)) (node (lf 1035945575865442498) (lf 1135001675372658728) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 105013292957716) (lf 7449731119) (lf 7449731119)) (node (lf 3178845) (lf 1098999264485015560) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208351879) (lf 131954482479120) (lf 81371108605972) (lf 11208351879)) (node (lf 129204227498123) (lf 8053850128) (lf 1098999268645765190) (lf 129204227498123)) (node (lf 51132995625029) (lf 1080980470345105492) (lf 51132995625029) (lf 51132995625029)) (node (lf 1711438235534573660) (lf 860288695843356722) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 26939175854089) (lf 95669055676462) (lf 114361557778468) (lf 26939175854089)) (node (lf 65424767508519) (lf 1135009369000722456) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 864793389479493690) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 14497218655) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 927847087293972544) (lf 1098976177022189610) (lf 6107389979)) (node (lf 16980074653) (lf 8043600157037493141532) (lf 16980074653) (lf 16980074653)) (node (lf 7315693605) (lf 138546787582048) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 134149545689096) (lf 3391803) (lf 3391803))) (node (node (lf 4362346521) (lf 94569274605584) (lf 972886383109128242) (lf 4362346521)) (node (lf 15772278987) (lf 8855274917277769089064) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200722992) (lf 134150351216660) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3244397) (lf 134149814124556) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 1098979473543856140) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 11543707664) (lf 936857586492817464) (lf 56628540137479)) (node (lf 120960239304844) (lf 92367030583336) (lf 120960239304844) (lf 120960239304844)) (node (lf 1135041812513980628) (lf 120952655151140) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11275411588) (lf 119859854393368) (lf 8117477200926966628372) (lf 11275411588)) (node (lf 131403384938639) (lf 783718697226534936) (lf 1098999269451071570) (lf 131403384938639)) (node (lf 134705007206597) (lf 8855256906177794457646) (lf 134705007206597) (lf 134705007206597)) (node (lf 115457138689183988937637950) (lf 891820484734795844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 13087637624) (lf 945866977925742628) (lf 14161240211)) (node (lf 4362543159) (lf 131948912312344) (lf 4362543159) (lf 4362543159)) (node (lf 14832853149) (lf 8043735284817523802176) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 14967046252) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 1135020366734786638) (lf 114361155076144) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 8043735265026314502172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16108011748) (lf 134153237495816) (lf 16108011748) (lf 16108011748)) (node (lf 3260743) (lf 7453313342881852227592) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 113260637044803) (lf 118756651925516) (lf 1089541)) (node (lf 8486322024707295297670) (lf 100063611633680) (lf 118759604715576) (lf 8486322024707295297670)) (node (lf 8191291231262545068174) (lf 864791195556511798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781943) (lf 1004423674323501094) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 878307490923020316) (lf 945847186716147748) (lf 1155085)) (node (lf 11215908654132681310224) (lf 119858310889496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311441649815) (lf 954858784957300782) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105473) (lf 1004413780866187334) (lf 2105473) (lf 2105473))) (node (node (lf 954848892909928580) (lf 837769597188259894) (lf 120953527566372) (lf 954848892909928580)) (node (lf 35737953443865) (lf 8855193845887406506012) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695200) (lf 1080969471739166784) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211559) (lf 6272523563778688778248) (lf 3211559) (lf 3211559))) (node (node (lf 221207) (lf 138551552344184) (lf 118760409694256) (lf 221207)) (node (lf 1613893) (lf 9298239962830412316700) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 945832893937762316) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162451) (lf 8117477194329896861704) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 105564055535632) (lf 6789167512429386874900) (lf 13221666949)) (node (lf 12416524425) (lf 981901273039798288) (lf 1098999268511547460) (lf 12416524425)) (node (lf 118211795902611) (lf 981890283426496576) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599003) (lf 107758515421232) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 107212853674012) (lf 7248150564) (lf 1171471)) (node (lf 1089973376418857106) (lf 954863182198259736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 8855301946572114755638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 118760813355082) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 954870335869190202) (lf 8117477210822571278374) (lf 31337759285257)) (node (lf 12550824091) (lf 6862972507520915324956) (lf 12550824091) (lf 12550824091)) (node (lf 1990887) (lf 1080980466855444564) (lf 1990887) (lf 1990887)) (node (lf 3326257) (lf 8117233999950018412552) (lf 3326257) (lf 3326257))) (node (node (lf 1237135) (lf 783712100156669968) (lf 990907372917112880) (lf 1237135)) (node (lf 8486466157489704943750) (lf 7600842277067709333544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 882810540257738772) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 7231790286609372577804) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 138551552344080) (lf 1098976175545794580) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 138546787581968) (lf 1098993771355979850) (lf 8633913991695816810658)) (node (lf 1531274456545771540) (lf 1080981569856733270) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16980599005) (lf 118759201955890) (lf 16980599005) (lf 16980599005))) (node (node (lf 10035172900632860393480) (lf 102266125443130) (lf 101162317971492) (lf 10035172900632860393480)) (node (lf 93696104730989123407855654) (lf 981890277923356696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 927843785873408058) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326221) (lf 13959528543) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 963877535526600768) (lf 972878685990748202) (lf 14698127515)) (node (lf 16979959965) (lf 9297978754052024352796) (lf 16979959965) (lf 16979959965)) (node (lf 16443547845) (lf 74773166325768) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 936839991085285384) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 864783491727163408) (lf 1098989371698790450) (lf 6510092321)) (node (lf 15772246155) (lf 864783493874843688) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 105014500835364) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 972870987395973132) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 882782500026875916) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 864786790262095888) (lf 1098987173078155320) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 1134999473396580392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135041812513980628) (lf 16375078948) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5033271307) (lf 13087211544) (lf 134154378444820) (lf 5033271307)) (node (lf 1071961176664227982) (lf 954855485616750616) (lf 16376332396) (lf 1071961176664227982)) (node (lf 9003002018649834406084) (lf 837765194645454894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105567) (lf 114362363404356) (lf 2105567) (lf 2105567))) (node (node (lf 1677893651) (lf 878301994572759086) (lf 134153975185444) (lf 1677893651)) (node (lf 35737953558569) (lf 1135039055815114776) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053717661) (lf 9298113881832055013440) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408159) (lf 120959097733212) (lf 3408159) (lf 3408159))) (node (node (lf 88521223348365) (lf 117660831187030) (lf 882806686598234160) (lf 88521223348365)) (node (lf 17248559289) (lf 9298113862040845713436) (lf 17248559289) (lf 17248559289)) (node (lf 16108011688) (lf 105012755988492) (lf 16108011688) (lf 16108011688)) (node (lf 3539273) (lf 828737105475076104) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630585349) (lf 13086425104) (lf 81367081975828) (lf 4630585349)) (node (lf 22542605918217) (lf 102261024309264) (lf 134152767504440) (lf 22542605918217)) (node (lf 16174948559) (lf 100067101638710) (lf 16174948559) (lf 16174948559)) (node (lf 1693423836756623416) (lf 134155385225254) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1206973497100812292) (lf 963877533110681628) (lf 93461709930532) (lf 1206973497100812292)) (node (lf 1466419) (lf 138550008840216) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 8855401021365870575662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067521) (lf 1004418178912763974) (lf 8658067521) (lf 8658067521))) (node (node (lf 116558702747780) (lf 927848737836482614) (lf 882796790993518630) (lf 116558702747780)) (node (lf 106115288719529) (lf 819749700650844188) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 963883576398102606) (lf 876645) (lf 876645)) (node (lf 3424553) (lf 936825697433911304) (lf 3424553) (lf 3424553))) (node (node (lf 778263) (lf 95660598820880) (lf 114362497417264) (lf 778263)) (node (lf 1026937276495052932) (lf 864785697729937448) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639371844329750628) (lf 990868890211549196) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424597) (lf 114358336978952) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764803079) (lf 116561319460880) (lf 801722100888240148) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 1135023662652096528) (lf 990906280519106630) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 1135012670757371968) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 14966980656) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 107213927809064) (lf 945853783786012708) (lf 5301985295)) (node (lf 3422855189) (lf 1135007169977434136) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139035) (lf 963870382258569270) (lf 138003542139035) (lf 138003542139035)) (node (lf 3285391) (lf 990902975072010314) (lf 3285391) (lf 3285391))) (node (node (lf 10330428896601853558792) (lf 981891933633462330) (lf 1098993768940060710) (lf 10330428896601853558792)) (node (lf 16845856923) (lf 8043564128240474112028) (lf 16845856923) (lf 16845856923)) (node (lf 1925315) (lf 1135024762163822678) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 74770012209160) (lf 3424565) (lf 3424565))) (node (node (lf 1826959) (lf 927827290380009488) (lf 16376332336) (lf 1826959)) (node (lf 22012264456) (lf 783718702192640040) (lf 22012264456) (lf 22012264456)) (node (lf 16040911023) (lf 114359142178836) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 828739301008506892) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1677795335) (lf 13087637528) (lf 936849887495389204) (lf 1677795335)) (node (lf 11611234445) (lf 819740897712504856) (lf 1098999268914200650) (lf 11611234445)) (node (lf 119311307530389) (lf 119858311135322) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549853) (lf 134153237839922) (lf 16980549853) (lf 16980549853))) (node (node (lf 1543675923) (lf 113261241720910) (lf 945863679390810148) (lf 1543675923)) (node (lf 101717107957911) (lf 1135012667535654936) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 981886979791339578) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457297) (lf 122610043732050) (lf 3457297) (lf 3457297))) (node (node (lf 14698373275) (lf 107215269396544) (lf 936857585553293354) (lf 14698373275)) (node (lf 138550948757660) (lf 9297996768450533867548) (lf 138550948757660) (lf 138550948757660)) (node (lf 6912794663) (lf 882810539452432392) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 1098969577670623240) (lf 3473729) (lf 3473729))) (node (node (lf 303139) (lf 92367030124560) (lf 945853785531105330) (lf 303139)) (node (lf 14027415693) (lf 8043708250025619996712) (lf 14027415693) (lf 14027415693)) (node (lf 16577896691) (lf 105015306240036) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 118756651433996) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 8117477196528920117260) (lf 1335431)) (node (lf 100616656707719) (lf 95663954444304) (lf 990906279579582520) (lf 100616656707719)) (node (lf 114912858300559) (lf 954858790057574446) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147495) (lf 860285396503117862) (lf 8121147495) (lf 8121147495))) (node (node (lf 9597722763) (lf 94568940011548) (lf 118757188796436) (lf 9597722763)) (node (lf 62125695688745) (lf 1134999473395925016) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002017000365523092) (lf 864786792409727022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056415) (lf 122610043617348) (lf 2056415) (lf 2056415))) (node (node (lf 1677893637) (lf 878307492130979886) (lf 16376266788) (lf 1677893637)) (node (lf 66524279136297) (lf 6715371533333206204444) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 9298122889031309770816) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 134155183317084) (lf 3522847) (lf 3522847))) (node (node (lf 10537312397) (lf 1135026963804553306) (lf 945857082320945200) (lf 10537312397)) (node (lf 565315) (lf 981870487116922908) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 860285394758287372) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 7748515291257270468616) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 11544059920) (lf 945837291111481364) (lf 2483200005)) (node (lf 31339370061861) (lf 954868679756480528) (lf 118761216049220) (lf 31339370061861)) (node (lf 63228026183699) (lf 864793394579767354) (lf 63228026183699) (lf 63228026183699)) (node (lf 206716776947768) (lf 1004411579963850794) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 95118293049483) (lf 89620667432988) (lf 97859890708516) (lf 95118293049483)) (node (lf 92487031319406406267060242) (lf 927837185984806936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14564376788) (lf 1135002771931267118) (lf 14564376788) (lf 14564376788)) (node (lf 8657969249) (lf 990900776048754758) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691175955) (lf 100066497855542) (lf 1098976176753754150) (lf 3691175955)) (node (lf 12416630952) (lf 954857689472204828) (lf 12416630952) (lf 12416630952)) (node (lf 942187) (lf 1135020364117508174) (lf 942187) (lf 942187)) (node (lf 3260715) (lf 630578721870413832) (lf 3260715) (lf 3260715))) (node (node (lf 1319063) (lf 116553869885456) (lf 118760812396592) (lf 1319063)) (node (lf 5302181895) (lf 981879288041783336) (lf 5302181895) (lf 5302181895)) (node (lf 1957999) (lf 134149814607884) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 990910674404868104) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597689991) (lf 119859854393360) (lf 114359141793812) (lf 9597689991)) (node (lf 96218878664843) (lf 1080983764853276688) (lf 990910678565617734) (lf 96218878664843)) (node (lf 8929188018558074372242) (lf 113261241368654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 12818677808) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 927848736896958504) (lf 134152364376100) (lf 13892706439)) (node (lf 169328549068820) (lf 981886979388424216) (lf 169328549068820) (lf 169328549068820)) (node (lf 138003407790235) (lf 1135007169977778230) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 134153975357514) (lf 3350935) (lf 3350935))) (node (node (lf 1946378259) (lf 102265521111098) (lf 945849385739485226) (lf 1946378259)) (node (lf 12953542813) (lf 9297942725255005323292) (lf 12953542813) (lf 12953542813)) (node (lf 1597603) (lf 1135026961187078234) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 114358336389128) (lf 3424567) (lf 3424567))) (node (node (lf 2214830097) (lf 85768349646864) (lf 1098979476093993010) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 819747499211669544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946225) (lf 122610043224084) (lf 62129856946225) (lf 62129856946225)) (node (lf 3228003) (lf 945832893064970252) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2751602697) (lf 107214597963800) (lf 1098979474080727060) (lf 2751602697)) (node (lf 61026184060971) (lf 954848888546885656) (lf 134154513154130) (lf 61026184060971)) (node (lf 117112149942421) (lf 138550008840288) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056879) (lf 1004411580903374904) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 117660831809622) (lf 134153572483108) (lf 5570453523)) (node (lf 100617327796375) (lf 981901273039798296) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 1135009369001033786) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408153) (lf 134154513014866) (lf 3408153) (lf 3408153))) (node (node (lf 51129505521677) (lf 105564055994432) (lf 118761215836202) (lf 51129505521677)) (node (lf 516151) (lf 8043645193033766928412) (lf 516151) (lf 516151)) (node (lf 1892519) (lf 945830694914506760) (lf 1892519) (lf 1892519)) (node (lf 3178821) (lf 882780298319101960) (lf 3178821) (lf 3178821))) (node (node (lf 1368227) (lf 102266124582928) (lf 1098999267303587890) (lf 1368227)) (node (lf 14832771269) (lf 9298113868637915480104) (lf 14832771269) (lf 14832771269)) (node (lf 16577880275) (lf 108858027065380) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 6789203536828359393292) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p36113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9295cc38925a14ab62b692b88a231444956429387120a4a14cc389053110d6294843484db08041364271840209c2137c20104dd138629284e087e30eac1f8461984061862217c529085d10b6294842c886714a42194305870e0c12184c38706110c2e1c3830a88b70eb422d435b870a0d6a116c1ff045908be0ff822e84e7080413942c984060b22166c2030599118e1d6846288bb0eb422e43cd87520f3225cc527097112de29384b6896b149c25a4303870e0c0a183c387060d0b4610182d08597080c16542cf84060b3a13ac20104e90f3e1d483ce87970ea41e543c787520f1a1e4c3a9079111861d684608963149c25844b38a4e12ca274c52509d1139629284e489c7149427144e78a4a139a9bfc3a927454dd61d69374a6cf08049b3455f8abe4dfa975c52725d54c661019318a5eb0e1c97a45bd83fe16f29d6c8131022199a9d5c56b0c214ea60aa87018fa60a564018700844f089c116858305294e9e08381348e2f1c5c0dd53a58a9e184239bc8030e6d1efe3ec87be8ebf200c3af428f8d5a0a3c0ec53a380de16241e753a181ba0364016539f8aa20084115539d8a3a1b0c297445f875a117a9cdc161030d4e6635d84fb271a4e5e0f193958fb6061c389c77d0e2540fe81f90f7207611a487d45338a3a14ca1dbc049076d4e4e2bf8594a723172c2e48560a71f1f4c400c80310014e3628e81e309f614ba9c5c57f0b214e26031936aa51f428c927846b251d4e1e349869b0cf1117e303845ea70b46d4834846b23a1117e088845e91c7238c44b807b10d54e0e362931b26e615829c0c3ab0b5615829bfc551004208b23a1c76f0e854df60838460a6f700640108084a6f3007404253778a4e12fa9bac5250a4e116a9b9c5870b061ab29b8c2a519454dbe1d6810708bd40fe9b7903f08ce410a9b7c46d08d6448a98dc6c526354db61d6845e8dc71f34371536b808e022a9b4c3a90afa0f2a114c1ff0afe08a22f9c0d105090bae2ba85f305d6150410b86df0fc54d9e2d580ab04e54d963588666852f0e2414b536385264d862eb85d30ac14d7e0fd809504b54d761f8841d081d4d6e8b886e4a6b31acc33352c3874616849619354a6af00f49a9535583f6027412d53538aca0ec239cc5650b3e0e7c0fd8095007a096c39c83b08f0b1f343c253518cee1214309534f8a9a153c32e534d8a8a151c32e52a98b124aa29a5c127030d4d263ea93478fee1fd42f353458b8a0e0415280d105054d0e35b838ea683147435f8530a67f027412c475190161d4299ec29f0552285a99dd0ff0ace4942855c241047642aa99cd0c3046e44da99bc11108c50bc61bf82f0a6430dec9905335875201a407083cea66700b495782c5060d05ae29392b1005a05ac0ec4745903a1d12998c51d0a620614997c7d10e17204c385464b8c9a192c2b05139a18e44e411b8f80a65b168c2ed422b83fe08aa954c1ff25510e6e1c1839aa65715ac2c85329836203c2268c16309a14c9e2e2829f0bcd10c629480e108614c96329845109c94c8e3bc87d78fb21f5a990c1ef07254c7e324816706914c761c286592637172435653198c0e044416653178bee1852981c541260616ea98ac7230dc3203437053138b9e17b2988c56b24614c3e025819f02594c3632886aca6171b1433c53098b724c1e3f38724a60b1ee440e86fca6071f9440587dca60316742db52ff8b3e16da97ec0cd031e065c0ec52fb86a6076297cc7810fcf1ff43f352f38336033239cd2f30e714bde3f285b6a5eb18c40a583068f331e64979c80b0efd4bc63cc880b0e414bbe00d8013010d4bb6302865b059d4bae318814b09694ba60f181bb0a5e1c5440e87cea5cf02ec972c79910161b92971c18101794b8609e862125bf056496ec63d25b71c0c3ec8806a5b3123409852d7886e4b562e685eca5a707040df82970d460c22968c5cf052d0bce1bf813b0c460bcc31e875b103a1ffa09bc64f09c904c609b80150261023e05180cc811b023c008808c8b7b15fc12582fb00d608b22dcc5bd0a6e16e2967d2cb02594b362ce85baa597040c08081d88863176421852c987120a52963c5290bb210d2494c20312511cd629484308dbf1b7c39a52bda57a1ce23c4c80b0f311b3e3678788a2e3202c39c4007800e000c2cf82588f6b0334011812c8f17167c2ce91708daf1b5c3da46d38da61e2a962c79b0ffa1eca961c3e10db71b6c3a052c18b764afe3cc92bd90161f923cfc5bb0b6e1acc2f3472f901a1cba148c38905211b6e36d879ea5771cbc406873aa573122c95b472d90161cb295bc3a7076d1cf63fe873ca56b041c23b8134a5671f5437bc7f70ded4ac60a2814900594abe0a3814300594ab6327816f09c94aae06882a101e54aa6037822c87230dec1c84619820a0b32309c6190a8e184a953d2a7064e0c3c1918bdea54f4a9c668831117e54a9e18a832b17b52b3695392a9065a0c5456652a9a54e33441898af4a54f0c9c187832515a9489690384672449402e80580e91f2924a608285fd0599219e233922a840f07dc1034845908a25ec42882a5123d211642289290542219a952c325064e225a422c2a3055a2112951c06700d60762950c2a3055a288a94fc6970d2205dc272529d809604d2795cf2b253a00c401a8fcaa53b3cac7a1803b1e513cae0198039007e3caa94dc1ef071d) (ReplayFast.packedGroup 6 0x28e212dc6b503c613f497487d10e161f5437b87f50f9e1d1499480b1016651946978ceb130225f49ff8ca301a217149a280f30be617942cf825b00aa51ae36c8740a80f0464a0353ff9a5e4ffca34c5d908714ffe0f192e90faa1fd435a93ff01c24fbc685546587360d74186833715ca50a466454618d6a13f49d89461188e1a6434b869503c64ba43ea87f50d6a3204a2f8c2928ca283c14b92c904320d4c61d81d902722ad4a33c313284d518632f86cb03c64ba43ea87f50fa21fbc35a84fd27620d74a30546581c210e2a31c11b15c9518668085e70d0a199aa2fc5c50bcd516e2b5945aa8bb011c99c802ca7db193c9f6470183c60474380938ca8b7125495b53d383de4f4aa2cc5450aaa18523e1c7c30fa1515e3888778a8ab034c07854538d8a4c4aa28c7cf0a6550de0b09436a89f04ec0ac544d87aa0ee421a47198dee1c62a25c7c30f494c6e03f931aa89314cc380c70102b5511e37787eca88b18a435654438b8e105a300c6010d590a0e2e38282a88300f405d543f80ca021aa1ec5a904e950ee3c983d4a8731ad49ce53278faa1fd499354378c8e0d2aa1ac56f256d19a61c8866928671fbc3b954318f2a1f52a17c7bb094d50b603e80f2a7bf033c0d893dea85705bc9f653c1a7821792a14c13b284f07b403e94258a661c040ac54238d221a5427384e526ce114c9d092c8a843031c09581a6a6c71afc9b19340a83f0f6420b541d85220a5c2e98272a8370a5437a54198e8a1bc2a0bc2610b595056a0893d8a8274abc18454118ef2503e3eb8532a81b035c20c540b856e0c12a04c65b09d1501e0af8186a80b0ab49e953d18b864f42a01c2a101a250061c893db01e10b1e32a8171058e0d6a9ffc25d2591206698c84e48e2f1c2c38b47138e2620629fec27504f1395e1298278810b395c03d80851f014fee031822aa7f303cc37b87d50a654ca69948188a7ef15fc11553f582de139a9f9c5c3082d4fc603f80f2a7df170c2f353ed87ca139a9f5d3070b754fa61f28430a7cf06d40a853e58ff2179a9f1c3e527c305dc32d84e6a7bf0d2c12992c8a7bb1b041c853db8df21de29ecc6c307214f5e3068678a7ab4cbc0c453d38d860e44991939ca7a3034c20b53cfa782179a9e6c56b0b294f2e32784e6a7931dec3fd53c78e161bfa9e0d3c10a654f163818778a7870eec1ea53c18fae1fe29dfc5cf25914ef62ec92c8a777171c14253b98ada15f42ca53b7815e09e298dc0f32636179a9dac6f70e1d4ece36b8782a70719142674085a67202140958045034d4d8e334935d8fde1f423a1d2b301e51c6e3c2871a8e3b1d0c38e53538fba1f3a9a1c48702614cfe36e87cea67b07c41cd533980be01840ec533382de4b44095812908ee0b3c27284e30d360fb49578306a66306ec3f0531b8df61fea97ec64509a14bce08882cea5d31ad427e939ca5c7173c149476d8eda1f6a969c1110c0e0b3a961c011003a04d2955c5cf04ee0a4a94dc1ff27050a3e1c4828ea157012c97e482787564d72412c3872665208e28e92e8844f07fc11342eb83f20baa410c38926c5207e0f19330903b42ac99c452f8d7614ba409c03925c50bce19082f29023193498d480d813a4b0a2f9c3810be5202e155933c90070dec9a147fd873e4d4a3fbc5a1267d1f6636485ec89a3147c26847cd83864b4a3e2c04525e50e4e1bd839285070e04141425783f6095a12dc1fb04b509660fd825887c307ac955421783f2085a109c1f9042508560fc8214842307e4108428587020a121a3c3a307c10bbe1bf82ee85db0dfc17642bf86fa0d1a143c381050d07f60fe82be8efb0dec94d438f86f60e3a1c6c37b07190ec61cf83b0888b0e9422243c187420f02220c3a5088111261d2844888870e9422144178a46105a266c51f09991c563be87148ef71df43bd476d8efa1db23b1c77d0ec51c163be87048df71df437d41bb8fb206ea388c7d90e211eae3ec87aa8edf1f643e246f98fb21be2381c7d90e05003e3b7800e8e9f1dbc3a7472b8ede1caa377c76f0ddd1b663e686d88ddb1f3437647f58fee1fd23d4c7f70f511e563fb87948f6f200c3db475790061d5a3ddc8030f751e4e40187928fdf204c40847c390261f0a3b3c8130ecd1d5640987548fbb20743ee46dd903a1b723e0c81d0f811ee640e87b88f4720743d14765903a1d923adc81d0eb51f2e3f787ca82d31ff40b447c98ffa1f223cdc7fd0f351d363fe874c8dd31ff4374474b901a1d2a38fc80b0e3d1b3640586cc8f5f202c3d7468f90461a3a40dc8270d1d1f8e40f868e8fc3209434747df90421a3a3eec81b0d1d15063ef85408e3f1f742a0471d8fc6150238dc7e10a8106ee38e81ba8e331c6c0dd47158e3e06ea383c71903751b7638a81ba82d31c1c0b4400f8dba003a36cc6d9001d1b5636a800e8da31b4400746cd8d9a003a9d8c1e30a63147429887d1102620449d7c6470ccd4e8e1f8841b081d0d161be834486930df41a4434b86fa0d2a267c51f099d129629084a4894f148425344158a46105220cc52308310f7e1d183de87c70e8c1f143dd87460f72223c3a5088d4e7628e852e8a571474295452d8a3a14b29c0c1ef27390ede1d383b6826f149409b537d84024e029aac3ad26f94d060f69340a6431b0c99053378b424d52992c607266d4bb610192eca63f0df498f52d18a4a)) (q (ReplayFast.packedGroup 6 0x472c20383b308fa184432984e0a3e7139c0e48734972b33cc5ca8cfca37b0cdc1cd86930d2a51da67cc713031133ce1ae8c7c99df1c443b54cc99a9633f409381610c8e23240c34b9582c2077c5ca818702362c425cac64711931acc38888170ccd17ce068837d0e8a1d943cf86dd0be60d241748cdc903305946b142e5a83603ba123c2950e0d05961728165170a0d745a4416585ca0594a268a4882cb13f417281650d6a23249a087d50fea091c40c8ca3119b0a94a2f481998aa13f49a087d10faa1fd438587d3052a078c35a825d26964ef468a8d0b0b86206466888cd276e179a466d3bd1a16170c12d8bf30556179a123c4fd26821f543fa86b5048e23341ae945f18512336152835d1851091e27e93410f9e1e8c32f835d048e1904342864518ee05dc9f48c5f01a6105c1ec84e70a0e184c63481270262425a464c2e5283e34ba312c04b01990b960b286b505ca33ac5c282e789fa4ec2172c6b505ca2eb44f18b750c8e4ca427584f909de2e545d1862516ba034415282e711922db415c9475231d0b9e2e282a501a22dd499484ef174613e45ca84eb0c8e0df40f686b50a3a0e6c8ce86930d2223343a287dd0be6082466482e716d933263cf815d25a213949798304919b07b435a94508c4b07b45ba93e91716034c31288c916da0ae446681af28ce2a22466c349281e1daa464c1ed066e2cc4544853305561d0e03d87428c4b4fa45c585c301a62dd40f6839b0d2223245b682b90c4a5142464c39b0d2a1a4ca3b8b31055651cc8ce480d84be4b22172c6b509fa0b949d88a3885cb13f435a82e5276234023cfc37d0eca1b741a481390e7b0adc18342e589fa1ad49a093b10f9e1f543a287c10fea0b949f78cef0e7a46f4218880d268a326239ec3d907ca4bf467c42e589fa4d043e8870b0fa60a5435a93b103c60aac5f4948109fa1ad49d882a519320aac5f4865f07361a4c34a947719920b943098cf3024e4a1c84b934325090b9627e93410fa21c2c0f194790f9e1ad49d8851d048e191467c8507243e0dfc32f92870ad618442fe92d123e6057417286dc848f13f4a41934082cb091c94f8b8516924ffc4f18bad054a0aac59886b502ca13e42778b95174651845ae947b073518963b287a30692105c0ae83d909cd0596323837d05562cc40f682a5119a232435a851d273a52249b187cf0fa21f742d885af0eca1fbc3218165066e2db415c8625057e150439e879f0691059630d8b5d119a23241cd93f10d2a0d2415f947702ca09645b6873d0c4a150294fc6b509fa4ec494f8a49147251361ae8a0ea7c74f8c21c529f8d6a13f49d8929f1a5e3404a0fc35d19014a7e12381e309fa4ba43e8870b0fa60a5435a93b105560a9494f8ceb17e63154651825d2696345440c8cd104b64ede1868af50236061c0c681af28f94d2e09393b70319096e10c829305221a8c12d48198d6a13f49d88ceb03c64ba43e887ef05c24d6432086451a4a05dc283881906b54a7e27e9489054a0aac0f192e90fa21c2ca3c87d3052a51341ae8bc518524a7c1868337156a51fc61d529f83c64ba43e8870b0fa61edc27e839b0d22507c6348127269611bc0ae816318ee10eca31929ea9131a142ef9362a83f1a440f192e90f9e1e8ca43864518ee05dc283946d09ce507c62f548789fa52160f192e929071f443f786b50ccd513615581e325d21f4438587d3052a1ad427e93b117d25134a40c30d066e2b94664947f823604ec0c6947d81d20542a26d44d073551eea368438a8f306c40728188a89b1ad427e93b10d2a078c97487d10e161f4c3c9944d28f151b628386950d2203841f28297086a138410e821b28d951363228cf9054a513464c546387ea13a2a26d44d01d2518c0c6544d887203841f2944ca8f313f40f192e90fa21fbc9ac547784320a5c12dc1cf0611091e1238b85175a278c12d8b48a8eb0b2c164810d25a151ce1948a88a8e3162403783cc84b707b435a835d16ea096c299546d88960f329f8c2b705722db410c83048f3f059412c425b8c8e1ad43e7876504b62cc49938b5d0f3e07b43ea86f727e1096e35a825b0736518619b8a8916da4f7e09d946684b71f543fa86f70f9e1d9432381ed119a232435a869528be2d749ef80f10e6e51b412d9460a8db1f443f78664a8c31b948b887d50fea1f3c3b286470b6216bc1248259057a0afa9ffc35d16e94ca60f685318d6a14c23cfc0d327be17645c547378faa1bdc3e7876501e603c401885c18176096e0b280950695092637286ed0e3e1fac2e0879e848f1ad40f184fd25d24ec43e987d10faa1cdc38586f70fea096c9948249141e32045e2932727de30a462f85d9048d09269ff82490faa1fd46978ceb17e64c9c9f78ca31a1609749dec0e1277909263ea87f50fa61cdc1cd835d061a34045f4932719324fbc67780e10bb20a5c03f82090491190e3219358a653078c27e92e90fa21c2c35a87d50dee1f4c39b86952652283c6408bc5264e518461453298cbe1b2c35a84fd276251b4994546f8dde1e1aa36c1e325d21f5437b87d10e1613f432f86cb0d2a1f4c39b86b527620d746808be9264e3264a30c439048f038414b807f041203cc124824703620b640c3425b83c613f497487d10e16501c35a93b128c2096c62a8a0f073651961868337156a50a461d425b84b64ffe524932986ba) (q (ReplayFast.packedGroup 6 0xe0c19e54a98ada4adaa53c5fb294b15ac30a54a3814609b2a50c4a926dd527e254949d8afa0f32a4dc107026552662b78489076d38ce1c28387059617f471954978cbe05ec1ba5495892a524e02792b6a92315bc1db548f8ada0eda9aac5fb26a952361be86470fb9522e36081eb055a500222cc54f07961162a44c20103fe0a4a22cc45909711806302860085df188c15c831505dd203601693a110190876964829704c208742b054858c4218d2a21d39d271e18fa3dec0d728851ee6277864529090bee0f680d305f614ca33fc0d30f7a1ee43d487cf083219fca39548382ee196c27254818d6a4a7aa3fc1e900fa51229edd3db072551f60b08647069151ee317830aa8f31ad4277939ca8eb1b0ca39545583da5152a39c1ed0a65519e27e8188a8cb1d7c3b454638ece1f8a5ffc4fd17fd042e085802c8e1f1fd4387546189ee13d46a653d583c6058c27893d5273950a61909428a8bf517463c84f11695517627784fd1685513e0a584b8951713bc545544d83d20562a17c6210c7150a609d94228217043c08581d8a84b012404554238d76507e0f49424a83713dc1f1540b849616529fcc1e70d6e0c941c753f18d924b5a9f3c515018e0ed420753d980fa513a9b1c5d901c210ca2f9c1410be54d2e0cc92caa67f07bc9ec45998bfa18522cbc5970a861662999d2b301e14ca606e8223052d1c6638c80f08e0f07b49fc41518a3a04f499f853281cb05841be81df2652060c07280e90e0e0a540a853298e1a1c2414a86dd01ce05424c0c98102e60b227fcc055042d353e2ec934a9a4b01f40ac4981a63226041654d158b5209ca677c187035e05423b0c11b03ba061a321c2a516b90926381876082cb33bc0c3408582ca021469786430491334616792ed0c0e13924c0c60509c909261248d150d6633ac3238af527c634aa4bec047010d1cde1488269255d0926124864386c631522e0d339010d15d616093a085f7105c12dc7a90fa909265248d2b18aa33ac57a825b06820cf41c382e104620c340f6851d0c8e0df428a86b312fa26044bf898302f6032c668824909de34940b79421034e045409482fb194603442e285330fa61f3c39b82950e8a1f74372815b050a1cb403a8575042d09260f6864726c64d047fc85b10b5e1f4c3e787d10faa0a543b287ef0fea190c12485c10e6e00c401c93e699a30e1c28a897f13060a94651932909de34940b79421034e04a417d425b98aa096c0658ceb0a2a4ca42778d2502de4b440d38129059e353c6688acd0572462a6a7c16f0a2a4b4409482cf12fe260c99991a123220b4c865425b81962bd467585150d66096c6688acd2851096e1528ca307120aac5f9897f1306086412d825304be09446a784ef1a4a14940b781a7025251726a7c51d0c8e0df4359934129121f3c3ee87650c36502c15f4085810a353c5358a5506be28e49f889c6a7ff0ae498f53f18c8e1acc53393e389f207a494f4d4f86be353a9d7c141275d353e0428d4f0d660da49f153ef820a0b229f4c14b096d353e6b186b51a9d4f8e63e8c69188e13e4323866726ba4d029e3c2a518514ec61558bc49a9f358c6808d4f03da191c27c929ea75f14841be86270572206e178876310351fc606980d11955021604287f0a5fb0a5c10d8223067d1fc61b48a0e810b4bf49d787f1010a4ec29dbd3a1052d02162778084a64f0eb41d584e2810b0d7c359838306d231dc9db9465178a14540b79421121a243c0f68ab5067e02149e382fb18524c9c29942fba7420bea9e3c16f0a2a04a422981a707ee138a17dc52503b24abc17d8d4b0d3a0a5a9dbc51502de5084486890f07060aac1528bc518520cdca3a93b70252114c27184e502264d9c34e81cf25914ede29293a103b24edc34e85d31a9600b4139806b05214ede964829726ce086c271844b02991fc69d783690fe231f29a5c0e1052d1fc61cd835f06d21acc27786910a2a243c4868c7702de4d2ca15942128461e8c62f8c290fe2170c15285e6a75f4ebc9d8c36918f94ebe9a087d10fde1acc1b4835f275e311a9a5c90d121e1a4428a816f2856139ca10942318be0f6461480d328854bf61b48c80a5e705640da80f2a53f4e7440cd3ad0fa117ce31382f082cb05945d4816514ce059440c85f31a55352e1f6817509cd33ce02380871993007409645f38be6077c6a584ff19e6332290fd3c703052e56a1787a68be717cc5ca84eb09ee35749f18b9509ee357427585f30d6633f4323843903be33f40b0929f134a268c1f2921f197a03442e2931b181e4bcc0ef839b061a0cdc5888cdd023601f409d80f328360542979ccfd06fa1a4c348839709ce13840e3817308a2112c1678d55060e148466e81410c4e4cc290fc3e507064ef407085d9052e10d40378589079a112c27084e30cae05d490f8272a53f26944d182a525e632f463e8cdd25fa34ec069929ea5fb0e0c90fc3e50a524ef407085d904be09dc14b8435081a01bc2c483b5079a00b4958817303b117ce5ca84ff1a9633cc5ca84f71aba13ac35981df19fa0584323921f1a76148c06985c3253e337497991cb25fa0cdc8de839b197a1a4c2f986f101e202bc0c0905f092a103a97eccfd01a6170c94f8cdd25e64c6c60752f385560a9460791bd19794a7e291837d05720d243b581bb02762c4290fc4eb0cbe4fa41f28cbd054a) (ReplayFast.packedGroup 6 0x56962a885490b1d567e329959eab4701b41e455a1838e06fc0d3559f82de115428784e488b300740a28458ab3b168c1f8559b849e0232accc5810795565e35586a30a4e052425b959580d20762ac9c21f061156468e2958f9f6603a4811558da12e0b5c8fa558ba3d60b5c8455315846e4c540414d738e3a08dc1198d72ab131804167558783ce0552a27d44f029611d425b558589e24e72446c88b111a1582ac1c1e103d6079c4d84b7b96f6049c08d8aea96f729ec0908b7aab0307940f48a66aaff32f40688a66a68f0ae416e45c38b864d1a2e8c5d10ac14cce15280d126664d02abec0d30b861062aa8c3470b3a1044aa885b6aaf7028c13955798d2a1a7433c557782c655c2abac1e3030d55ce0f69478aae3078c0c44ee18d7650ba724cee12a6639226f9c0fd1be555be0cf80a304ee1892ab6ce432a663b4aab5c5fd0c215446a888b90aad31aec9ea55038992540c9564df18a4e14a46f85567833e189273fc01d0599388e29385291cfe4dfc7114d9b8a4e14a46cd5565814609c294ec19f2539558e2469376aac3018ca12555f834604c2aaec0cb0261556e065929ca78b0c94981c1550dd34f141c74541807a0e7c2cf81fb0a821c7c98186e90efe52bc27f9356aab3008c09a555785ba1d5c3b45555820a04b2674cce9054a3252aa9c17b0cbe146a700c1a30a4a124ca974df19be24dfc700443f8d9a10fc38f55518bba10e2aa7c015256d553637e8158aa97034c38355158a4e1494a8a55498a4e130aaa3ce2f26fe3b029e0c6bf2781551626494e6aa8717f4aa0c105059d54fe057840ca8df52bca3787fcaa7b2a2c9ce553ba7524e723ccc7990ff954e62ce87b30dae1e6c3c183e300061ff2973d2e707c554de2ce84c907b954d623e9374972f14945cb8d4909e23532a99c5250a5254c605585ab07e154be33b851aaa5b17f4167552b80360332a94c34d06e5549e29385251b51549602194beaa470c2c19e5521809e122c0994a839506548458584fd1619548627884f716250a0e06b8282aa3f1afc9a49340aa3b1ba436a54638c92518c9ff551b835614ca9a3d3470eed54660f786c30c8a13bc40194330ccd022e031808aaa2f09f410a5515820e118a992c5270a4a4c929bac5fb26e94c96083845c9b530eb49924d9b9b524dfc6cd5513900218f2a88cb97171f13bc5c746698d6e1914334550f8b3a53ae2b294eaaa1b4e3c9ce550b8a3a13e42978a8ba71e18e2541ca8315162a12a84c47d076d4c36362930caa0f017410a481b8c46206aa82c7670691540e29f8446aa03193c27054ff8cbe16e2a7ec0e929f153ee2088346a9f3025c05b4347812e16741a354f78b3e4d7aa7ac2f5045953ce17a82cca9e318c4a2752c1812e167496083469e6b00ec01a8f349b470854159874d0e61367e6cf82d31b4553be1c3838304620ce29d9d3b3076153b61198206a9d30e141c181a329d1368ea568da29ce7010c2b483b09ccf1af46e7c38f1b9352e431c4d939b823a2c6c98e6905ae373a6c9cdc11d1637246cf82d71b25373636e87709b93399c6e68dc908da39cca768e769b9b0b5ca5682d31b99387e13b8e1e9ccf15a40218e671b920ec43c3872b29dd539e07f94e6a9df15a402183870706081c169823106763732733c2d70ad2010c1c3838307621e1c395820705b208c419d8e66a9db0e141c181a529d319dc1ba54e78bea111aa6ac59f0b7552e63bd88089b833a2c6e094ad1bf137ce26484469b8337dc6cb94b91b821c741718385070e0e241c1819f06e209dc6f98df504fa32241938c90a98715f4a6154b985aa37da99bc72d04293a2e7458385070e52c470c4e8b856e3a2c2b494d49d174cdca7194e729723a2c23594e51dfd3a2ea748385070e0b6474554eb87624be42db54e9870e0e0c19d8043046252faa73d4e51bd152fea5f82069d1752c474554e5870a0e1ca5854e3870a0e1c9f754d786360ccc55c54c988d60ec2a5fd4bf0e514cde15b94d4a55b025c26483e29bdf4c1c2db4d81854a0ab455e471d9bde0e1c1c48229049636049568df90e3a3702956cd811bde0e1c1c482290496535c9568dcd05ae399a956c2d9266d3ae62fd936c9d5315ac24492b69b1f17b42c74d81870e37bc1c4857f045e00446c092ad1e2200740088495026536066c08def070e0e24114824b1bf639ec754892905a639a26c0cdef070e0e242bf822f003a0044114824d1d72363c099848d1b013b1624684c49d73532475c83d11d893ae61c383890afe08bc00e801129920f4475c848d02654cde16994d71b911c7616a94d71bed16862d0871d266d53865d982a1176d537e09e942f25b74b6c0aa54dd855a0a9464d54db8aaa1842a6cc011003a04caa6bc385070e0e2416582c90a9e007411754d5870a0e1c75494b11cd1534e04a80b6a9a3153411754cf870a0e24a66c5ab015609d298ad315040d532e29180d7037553261c38389298f1624037822ea98b025ca5e54c3895201941e6409d813a16841f154c1812e02ea25ec4a9097952fe3c283b0a97b1ca437680baa97717ec30754b9870a0e1c088860705a152de02792aca96b1f9c2da54b38ace16daa51cd2f0642333a70fc3850712528a6f7ce1f1bdd52c62fe82caa95f025405d4e33804604ca710c6e90e49387e7198e1f05a652b4710545b809e516aa56c3872957)))) (q (q (ReplayFast.packedGroup 6 0x3de2b48cc2f055a27f2b47c10d0e6d5a2e3a58723040d534e35f968a9c4300ec71094d2ad1b00ec05c8e219c42081ab45d5d90a655a267e0924907a24982b43cf5305ae3e2a978d64509cd06a697883e28317062c0d4818cad0b1acc38687111002205cb41d3650c6f1a0c31b5681807e081ab3fc6bb289106ae08d944882b718fc403870302af056c0d58156acfb049c9cc4cef83be13f497496150fa61f4407482950e1633bab3dc1af030d59e615b82dcac2b13f4974932f03195736b0a8bc3141a0a7461342a985522f0cae68a0cacef1ad417356758a8a150c2ed96738796037414855cfa5f601bcae75671a5de10e42ec8270acdf13142618471097159b6b36832d062a26e2b36ca2f0626271ab35c32d182559a6b34832d062a2b4ab34cce106262c52b33c32d15795996035822c9eab091411c8f54ac830284b205661a5a60c2a2e0d2ef008a590497786ab0d5201143e285c0acab018425c564f889e00b2b15c50d0cf1587e0bb835aa5f701bc115408f8bb2023c97d52dd9ec208ec85851018c464b749ec47558eaa1d7287ac0d92c3d373e0f38dce83773d7c88090f4811f4da4008808e82d3048485040f9839258ac14840758d62034c29181e50c72201c3ff87030f5606eca4687dd02aa056420b80f90136191408d811f00ea05a436a564582ee05bc1bb564380da12bc1e64737869e0b3a2bac575039e1cda2bac6ab0d521a8c0ec857506154cd60f486232c514beeb2192fb0bb21aac35483cf266a006cb2256438bb2590a97dc5d90d561aa425795990036037497d560da7ae1312042c0852caa5984b2780730d2a1a8cb068c53073631ec0df8ab32cc73204a148c39049a0c22b06d6612c9e01cc3518c81049a2acc35e81e706660e3c3ba82952c195986046964f8a86593c128856d1902581c871963f21cd593e5e18a0d156601ec14e8c270bb2593ab2fc6b10c7159762de81d8acab0c3404296550b2e0cdc559965b9872320409d8a0d00fa508c63d4fdd9fba03a47af56598d76595e0f48532aa570044a955655861a0214b29cc5319022acc35e81e7071e1dd4400863eaca313ac33c564f88723d7a042c0850ad643c4b2385d90872447ab23d5f3065a58f2b11d62318760c3c62a50e3a1c2438c7ac564183260332b0ad641053e0aac4fd47b580961ed2042d615072a0c342cb8337010a1ae4b23964dac72188c31e88070e06592c15293d91541592e4da8a0b03d257c2b24c2a500fa2a82b23d4690ad6447ab22c06d25f7507497d8290ac8756641e3801b01ba565ca0e835305214aee95d8214ac83279c1528bb2ac1f01f4b07562d956a079cb16563f884201bc1e55615ac2a093c1545615861a15acb0b961500fa3d9ab0aca0103ce5852b1ec9b52c770a94550563998320a944fe5637939a282c9ea8a08ac6b50ec3d355e3abc63d9ab19cf6121f20f44882510187a24402b18c06f26d1438e1e890e2a86350c4299562f80663d6ab16d60318f958ae1a980a9283958a635d95f0ac4f079cb015625865a585ab11c315064e30bab10c6ab0d520b34165834f02120762b0fc0a3052158561569614811f07040cd808f0521587608d961ba75214cab0cc3bb094d585e55382ad13695856b018a0aac2704840aa561186c20b3ab07c08113cd4ec69d88a0eac1b056409c813b061230e2b05c155035e060ab04c1ef2c05581e1968ab2810b57cc2ec8084ac0b4e04991877cac071b0ca08877ca01b3e5c074900cac033154affc2ad141d57f61938a0eabf719249a955f3a78e283a042c38b141e2ad461d8c5f010a04ec291836d06c22d24af98c46a04f409c0748fb6810b021464247b5833e1ed2afcc023019957de2898678abeb57d415282a3140157d660d82ad13f557ce08d80e4abe32a2c29955ef84320c22af6c32d154d57ae0908b3eabd31bb4a7c55e788ca1312af2d5130a65578e1e8910aabc3188c31e55138fa602f63119512817302f400180b8abbf01949b442a9abbe280415489e6abbf0aac1568bb6a71f4e3c29955dd855a2842aedc335154d57663ea87f50bc5575e1508c26abab31541928ab4aba704f4a0f55d180ca0f2aae7c5d92b3153d601e950e9cff0bd473f94f48117011404555cd854e314aae5c7ff0c715726093881ea62b00d498a45a187461682406d489101908769b0821ca89307a4a24415183d2054297ec0dd25f950060f59400904f168c41348258ab620926cfce8b1b3d15062b28540a9930104a64550b8d62542aa33c1e328cd4f8e35a93e2a7b307949ec540383d6500aae3c8d5107d56160f19584a66707b4999557789e255daae2c03b040d37ce2348df2a61b0e1498655c3807a0ec2966c5652599532e1c094caa8c313c4a3054218a2a50829ebc51327ad50160f694048a5f147429755c18d760bcaadfc24d2b6956f6364839aab27051cac9544f8c62513aa84c56f2a113cd60218f34a94311dca5052e983c64ba29f6c50d27d950ae287942aa6af0e7c9ab47f783f61fda3bec6c30ef94d5624093548a23149428848d5853a2352addc0950b3e0962adcd41d04d956de0238132a7d318c49f455b58ad64e4aad9c5790af61ab2ad6c50b2b5956c631182f0ab5f028c04f92c8ab5b112cad5c16f09c9497692f925d0992494aad4c049010d513616c8f66863b020418e944cab4f1a8c34e86092721) (ReplayFast.packedGroup 6 0x170608681d88b6b131422584c28aeb010c10387290f0a0ec47e384671f750ef61e892628003152c00040998946130a047c5770781021613e87f6801b1aec96f4001810a165c000800d0bb2023c34a86a3141a309c1508c53156601f404c8213073631ec0df966284272acc18683372cb502660478a0d0d2a176461382a118a62acc03e80d1082208c42b186a3013215ac2b68f351902081c39087290f121e141098421083a0ef41cd8c7b037e1aec20696932cde0d1c7d643bd956601f47bd83471f61084eac88ab300fa131423287fd1f390266559807d0462158c04c8f3f040e1ca43c2856d1f4a570caf38fc0801b10e400640d582960c22006c0850b2e00040478c810ada15ac62e85450a86176c13d82310ac60034127824d2ba20354ae287210e4a1cb43a6920f056206361998ab281ab581c803400d810a165c000808f141a034c13d823103ee158c2df90271e6a081c39087250e9a1f9c15886bd001a5a6c1288fb701a900362cf800d0b6903567bd8574811f1a5404782310d4615ac1de85e101aa01cc127824d073606fc184818d0bb257ccb1c86232cea0a944da83212c95063634a839b03824bbc2a285630a86176cae8843904f60a44a0e834d20525714390872d241e0b4c8fa40d5877a15b434a808f071608c42b185bf0d463cd410387210e4a1e243a682130ff210442ec8421083a57cc0c683471ef209441cd85c1041206fc3e7840d0e8a59bc7d580d5055d3eaeb248fac9ef317647bc418d8bb257cc20e84210d2a1a8c7bc839b0b82076c0df81f10fa2103438584eb2cde3eac4da89cd031a3cec0a793109f57592479d4f798bc259323fcc4390427158c118856d1e6a081c392874d0e421e248b883bd0bc21a54047838b0a8a16fc3fc84110bb257cc10983472c9a09441cd820903b63de41578a0b0a661f3c3a280d5840e1ca43768e21016e03541434f79854a5924add8f791f560fa41384f37890e557a109cf3720220f44109901a8ff315ac1c582310a8a150c2ed827b055e1fe47dbc0e91f711fe62b59028877b15b42b58695011e15142df83bd049e09341cd81c1251259c421c8291083a57cc2e086b92bb10ef62b68695011e16fc1de84390bb21074af986b90bc61fe43eb964d0b831ae41cd940f03b61034505842789d614b21dec5630ada3cd411882070e4a1d34047838b0a8a150c7db902724820abc1e8827b24b2176c109c4270811023eafa85d9042609ec04782310ac6150cae8856b0ada093c1269601077a5714390872d1fd21704afa85d9087245527f4d5f50bb210e492d43bdabea1764109827b2c6e0efc1de8fe9042a1cb439082072c4a010c8014fe988723fa2b1bd5f50bb210e480d5337a66e1c82a34d5b71893007404345c1877e0ef410a4099806a00ec79f408fabea176421c808e801b45c429187f704b2095c006809906fa191c20b87a90d1e187430f871e811f023c2b182310ada3cd410387210e5a15acafa827b18925a6c12891550b823ee2624c2070e4245c4add9028811f57d42ec85bf2c021ae42f187f90f5615b421c808e8b8357d413d805504221056170833c842731241568a02811f5a5481384090772280c1ec84148003165c04282130b82023c1c580af0462158c5598a0d03ca01f40008c2701a231ec64090f58d765a4a7bdcab300fa0794186833718723dd609d82e502b11c8e37b80ee8003283405785bf04f617641588c5d0e921d3c3a580d322e21cb43f6872301de081c37880010f46106420b83bd0fee08549808f7b05163dd2047c08f0bc21a54057869d21ea100c1fb94692be659341cd81bd03e2139cb4b82a52c6d5a5e6128b352ad2308ab26c30d066e5932b3acaa128523092a34d46921e94fb6311813b00e945ce00385baa1eb023c05785450a8643d42ed95650ad615b4af991850bc24fb419b963922e626d44fd827d05e54fb62f086950736076c0de81f122e626d450589cd2c6e4fb41f28a11080e5854283811d140945ceb248fb8a1eb023c11885450ac617642b5856d2d2e010c10387210e4a45c43f396992d3643d48b9957b06be18941a6958ca2e759d48b9569b8bb20a2c10d959922e55a662b5827b0a8e158c2cf82570b760d0c32f969904a20cdc16587b52b195a6634a824b073607c41bb56978ada15ac921408f8b7e023ca3495f30d72178c3fc87d7281e26d4b2b8a0aa81f0a94a398c24811f151404795652be61ae4a07824b1f6e454c8c1964904fa27eaa07c6950b7e0e6c0ed8fb70bc659243fc940f1415023e2a1856d2d2e023cb4a56978bb2086cacc9695ad2a3edaa5ad4b50e49001e3f287ed22e21cac0038206ad2b49041e8925884271704109569383da14ccb48d2b301dd483e8a0920f2a0f15dca8342138426314c50682a1184e283405785758bb231746298ab301a607ac03e80ef0dee1f54a3a8c7a8427084ca3495f4842757d42cb821304a215ac10c96232445084e2cb80852d261514b00856b2d2215b4afa827b046215242b185430d561aa419e82e122aa1ed404780f92b1a0bdc0ec828d22e65a541a18575005e081c39091710e5a095c29e8212ad2b0dc41b981a52af15a4635c830d2bea076c0df81c1052255ecb4b96912d2a585ab4bc6a3069a0c2ab4ac6230c7a201c40487030ef64f641c78a00ad2757d48bbc219067945ce8b9917707a2)) (q (ReplayFast.packedGroup 6 0x19fc1cd81db08de283c55a8c6918fa2d2427d811d0a5a4e543e883610e1632140c58b3f81d2054a237c67f08de2ac46328b45023a2cfaa07c4ff2d312cfe19687b782622cfa237c6950cfe0e6c0de86bb20361a742df940f156626d45558a730b9a049c27d938d27322aa43e9816305f61edc55783d92d5611baa07c1312b160cb459fc4c520f119feb778337061a19fc5078ab518d231f45a48c3b03da046c27d96068cff5bbc19b830d2d8e19fc5058c2515622d1461b81e501a20e0408d96d902761a04358815518fe1bf436e816106c2310a33fc30d0d76503c5398b3f166e07a433f540f8d760c34a078aab1546544c9c6540f861a503cb0084caab1b563460f56efad8e573400085cb0b295bb6af38a8c868b1ac4b7642ef85721f4c3e7875f0eca0bbc13e8344addb078cb6f56eb879653c2a9dc1e9024213e4a9d56e9838e0d6aa9ec60b0cf1092608d82b902aa0924ad8502783d204ec35c811b186b409c0aa4c3383d2188c35c84fd2a7930b60f48533266a1f4c61688012b5a3b846194c2d987a30b461a864709de5202b73c04b02595b9663e8c69190a311c32393e2ab9707a4ae58c6b0cfe30f2ae5c51d2cc630c4ae58c40adb331945a296d9186d19fe09d867eadc707fc1018304adc307749ce87d30fa20a54385967bacf60552b6fc4fd2d075a0c9ce56dd8af216420b2d47d02c20592b6dd59929e1591e2bc858eac7317742cb561b8fa657ce400863a82d313140b45451a5a2282280dd6c72be61ae434a85dd2b9a57d4b1e920f0baa58e419b9451073607c480d964703d2534c08d8a07027a586a2eac321266917462ea85d0a8a35b1c34a85dd2b9a57d400086ab0d3a1aa4351833701aa4dcc2c7501b966a0a944e6467f8c465b5a33ec1e52035129e09e80d3077619fc20c84a70f4619f4a285087a102421c1e88f4cadb304ec31181dd2dad05060a09618a607079c98156d782424b6a0d8c69d0b7e06c40ae8163082e2abc1ec845509d1587635f813b03d20c4cb0e56d5875a0ea447f94f111d95b4e01c8c1cada31b9405d530382364c0ab67c2c306155b3625a84b102920f2ab65c3ad075212c2b64c203075a181c2b056c78b9e175c000858e8997283c99a89fc894b147434e85bf15522a8c4da8aad06fe050431181ed01a614cc17d87d30f9e0f643dd87dd0dba1294265815d087646f62748aae8f9b0cdc8de82190f995b1643a88770ac15b0e486890f0ac15b0648289070ac15afe18d95e0a75307a408e93a92719133e3248167099d5af62b38206ad77113426256b98242056ab5bd58b1556049c539463fa56212da31dc63f0cfa18eab5ac6770c255ace420883f0ac14ec69d88c80ad63283c1508c28ac93592450556af81c60762b56c6bb2d59572e31195caabd757ac5e056adad0614aaaebd5d716355a0e3e987d110021fbcb41558d940a0a745dd4bc7ab1a2f1a92cd2590a595aae21d84e89fd312dc7f484b0ad53029c13856a78242055ab52d15122ff09f48bf56a382362d24b50d335166d2dbe5d8933516dd5a7e27481c709715a760908b26863b04ec18e56078276581a5cac14117295a6e32281632d33199c3898186ad2f0cccb134b958776189c5ca56878ebe0bc2b38c4c32ce21312a0fc13b0d6a507aaf6c3272bd959d623984b8abcb078caf25671889653c2b31c1e92a161a0c9f1565b89fa13e427789d5147e56b4521564d8d7651fa80dc07d2035592e55082a1154d592662882a118493076a8e80ba800300042c68c1ca5b74b6c31c5637991a0ae464b562582365852b07c6bb0a65572ea4695ca857f1d6c15f481b865a206a9cacc69188e13ec0b093950a59206e63f82ed8d62316c6218c370a46191c15c813b10350afe3b282ed04fa0afab03d3a90a59580627d81e5065a1aec40f80e90e01207e08d832d0d76207cb0d4c1d8002173c60e94e1a9c25804500829b13f558064f394e1a9c20a9c14e8c1aaa7f052c18554498d62056a60ec6952c0207c41cd830d00020db41af85cf0b9a1a742df96072bce5634af586b503d230744ff960f283e191ca248533027a04843e88a07140a1fbcad695d9141213bc9b24c1d83d20a7403d8c1d01a651cca3f82fb0faa04841ec86f7183e54fc0775607861a0db454689e717662ee45e38bc12c1e034435a947f05f604841ec8bbb2d2654fe1d985152a7d580600085cf2c02579caeb83290236583caec967f2bd55806000808d151a583c2f4856b1f71054e08d92e909fa1f4c3e882950e16054c0d79574abd7282c14e8c24abcf26d414e8aa0abb32f14507829d1851575e4e6829d16695636508829d18552e4e08d81211725562e08d95eaaae331f41908c36a9a707a429987d10e16046cb0d9449035e03a40c1546386fe518a9cbd39727394cbe997939ca83b1aec6094f7b82c23deaa07cc31266a3192982d58d223d49669979570a4835a1c7b346378c6e199290fc11b02a9483e50582a51849409e38188072bc12e565ca841886330ccc18c8ce0a03704f47d5930502b1404627e96049fd305142304fab827a3eaa40fc1af103d3eee09d95b09f6f139c270817326d93eae1dd8621094d3e9635f85329f3b562c8854f7b83ba487c0aa4f79abea2834aeb8c529e7f010c1d84c5d8c460c8431e4c2783d2534a3fcc7ff285d091e12381548dd3079c08d86e902ad) (q (ReplayFast.packedGroup 6 0x5c2e5669310ae131aac35492ceae0f169413a57059f6648fc1e89254ae07053c84957018ad6591ab7fc56d2c8d4ff600993fcadfb1afcb7056fb8b020f1a5bfcb7f16295be600f801b0022087c957807096ff2bd41518ac696e31a8c25c96472b4a152c958418b8d764e743e787d10eca1c2c0c58b71263e2dfab7bc06f2b315bd65878af105462b0ab79c6a32d9a12dcb64959900de548c12856f1ab26209231fd6cb0c7d5bbe9528983065a221ab76c4c30a631a8c25c8531075a4e42b75c11b02c95ba613c836304e95b9657881dd17015a8609e9302a7ab17f4b504aef96a250345bc418b8d76062c9ea811b15dd5b661008278ac2b078cb0a45db8d561a7435486952b66591c2a285daadaf1df4af9d5f30ee95ace0f0945d28ae060ab0cc6ab0d3a1aa434a96b2aa3718841dd84190f4e1e8c3dd87cf2a365862050c0a1013e07621a7c10d069e0b22b63c06907955aee525948d14655ace9b9822ead632bdc1a28a7aad5b126425085fb0c215aae24b96a3820e04b2b50d6c90939507e5d88b6d283e2ea2b4cc02b020e04149c8860b2b4d59ee08d8ceeac3f080410189712c3e2512b03c50709c158061968344abf7047427f95f78d6a5b8280dc333203557ae37e93d8abb3046c0ee86b11859561628e95fb2b0933be32284f702c633ba0b4c16919a9575e35d9682ab3f05dcacf55cd8a0e520a997c4fd265e519aae5c13d0c420cb4b6b559f8a0e4b42298c531097156362fd860b098a5b329ccd3a9035e04749cc558bac1e1884545557389d6127aa9ec1e90d6a096aa9dc6a32b264bd40a595992d9212e2a65c2b915493dbe7b782412159096e1dd853304b650325cac0d7172905063118140a8bb07841c7545183fe09429d7c4550c114e561208f70a65b13e4b0252f182764d1c15c82bf0ea5372608d81dd1b920e3a8decc4b183e0a84502501b823a079c27f88031b931dd43bc82950e2259ea677c1870e271c4c9b24c35ab3212e2616c13b186930863ed877b27f123fe1d683a929e223fa5e3c5192af119963238161286e19940c185671c412efe305869d0d2a57da5a1c6b52a752ce635a811b09fa5b82123c13d048d241e823823320990b0e34e86a305865ba418548d58d3a112ca7884e10b02206e1f2932c8a635aec25b42ed866637249fc4001ad8e000417795ed2d8e0bb4265d64b13690bbeb588c5485db5b1cb2481b183d2586cb0741518d7619fa000d01b2d8e000434a86a305da06c4aec8c29190224344878a0f156a31f406885c90b9a172c9c881ed09960e6c0df81f11692054461d8ab506260bba0a8cc5f0702564c18382b72d920b0c62381612dd631c409e8151299619ec3b58348899731f455a96c718521a742df830d066e30ec09d82ef06da0d7c6428c470d6a191c15c93af057e31c43e795ad2ae631da177cab5187604ec63e851d2d462d240728c4706c233bc64241b1ad8e06c45058ab12bd6132c34a839b03e22d140df901b18f6173462d852303ca0cb408d8531186e04ec31182ee8a63406c63d85cd18b6148c0008905120e4e442e585c90d46564c18396c90586310c072813d2dd631b2265d6c7184a0e0480d8c7b0b9a2ac42df833709960db41af881a89970cdc61b8623156204ec186901b18f6173462d852303ca2d1408d82ef81ca310c1b08c7f0d624b6a0d8c2ed03620bba237c6bb2bc10bbe34a839b037e06f40ed86bb2036000434e85bf0d4611bc55989b510ea21dc2e485cd0b964e4455482fb0a660bbc1ec87cf062a1d945518307056e5b2416184e9154a4c7c55744a5889a12d2177d01b1566173455496c7154203442e585c90d2a0e6c0f88a73037e06f40ed86bb0a3a000434e85bf0d460bec29984cb07b21f3c55b8361154a05841778aa3060e1e7cb648649237911be34a839b03e206f435d901b00020cb425285c90b9614c44e696b3023611bcb704531a0361a541cd81db037a07c425285cb0b9a172419681bf0d76000434e85bf0d46132c298867f06c22cf459c82fb2c1e4cd41ec87cf166e1d9418382b72d924c7c2748b428a63534c5a544cb8d761a742df865f068a2cf417d96ad07b213ac978945c894b0cb435d8a0d29a62d1a237c4eb09e251420d8c2ed03620d7c1b6830d0d761474b63869d0b7e11bcb768ab7154a0cdc3238aa3275e188c55694632b5a2aba237c35f06da0c3435d869d08de129419b8c2c894b07a4b6380012b9a17242e584a513fe5acc3238515290213bc504816f25a11296b6395cd00021294298939103d2583cb5687d309de200477084cb053a2efcacf8bbc8997308cacf8c2083630bb426581b08a6323a414e88d6894b235447341b18d76147480d96c700021a7434a8ab3136a2a8443a887714e65bb42e681ed01a24e4419b8aa9094a11340d887cf25d24e7455b84eb2a7906c61c085bf0d461e8ca0681b107721b7409c84b889970c34b6384cb2bae0cdcb5044cb83d20c3435d82ed2dbe11bc2988337099619fe08d947e8a63046c18696c700021a7434a95cd0b92172cb7084eb29a654f4b59446f861a5b1c5e38337266a30f2176c46f06da0d7c17696e515690bb634a846f03e20e6c186835f06da406cb6385bf0a6231ec6128ab12bd631fc2e68381066e0bb2298c67f136a2aac55b8aa503da13e4298467f8d760c34ae583372b1a598c5e3446f8d2a) (ReplayFast.packedGroup 6 0x582a210c5790b1e152cb8095a50bb6042c125824f061a02bc000925f2d560cdc1b584c5098610845798b0f2e4e0a945b8cb59191a576465f4af3ad322bca212ccbd054a358a210c7bf000201f406180c91f724ac4212842100e2593c5b856ab861a2bec0c581412d331aec03e9427036a5a4a92fc30d0002497c19b969906d657c4b52ca69138628acaec89deabe35a6457981e90d7657c431189d1068a28c2b4cc7bf14d6278c533961d145d497e0c58afb061a1a7434a8141098a4f5c92f95e513aa0d1452555e5ab2e0a8c80889e082170004065810aab2f28941518a6ca6e301f47d952a183c2399a92fca171442273c360811b260606bcb594f7b942e288450997150c46399a6c0ca2f13c628e409d811b1ef5346e65b8a5b94b6286a0c5c18b1b0132de65b82a50542346a7dbc6bb03d2562a58aca8916222b94b3b8b1883172c54156818a996f32741568cb69b035aac5324a5b94820a8c52d4d2f95e20a845614d29997a0a846954b7f95ea0a845634b159a520a8465d4afb95f62c5469782a119812c56950937095f75a945354af38d7622240f685330fa62004af08ad395a60a9455c48898d7626c4af289b88f7f2c5456382a5138d05060a08d81137a0a8c4db442b948e51744f0418b854a327a0a0caf3138a0a84562410b8216093c186857900021a8c0c58337085616342f485cd018603245bf9705256e0504b66863f08fa3eda0a0c4050002032495b83fb0b9a17a42df8afb250a0e9c2f485790d3a11f431d84e1100e1efc0a08bbf15064a020a0c5cd0b924e444468889028221f27dbc02904065b9c9824b7f8b9a1a8c1e383cb2d9a0e541ae9596885715e400085db2dfe5c042c785470a96030c06492850d46108431f842a961f2b0c58782a5138510ae34e869507ee100c21086792d32128492f8fb71505062e1278579031616342e485cd085600042bc824f031616342f485cd0192042c1e39705074e4adc2c6824b061a000413b82c327222244b0488848317000406480c30af2163c2a597012b4a042c18680af0d3a1a54351833d255e2dfcb7a95232e220adcb5886790a1a0d9427596d703155ac6b7a8b7f2c125ac2b55ca1f05462912b52d2a11491042e35196a52d9615e4000810b0b1a17a42e485cd2d9a5b2406180c92d560e541ae836b2b2e0f2c071972b2e1215743089304ab2f1a8cb65801f003a565c9c8845502f15aae2bc824f0b1a17242e6842b867a052cb79410bad4a000421580c301920e54085442bad4a00040f980c30192042e35196cb0af21aac35485db0b1e152c958863f096a0f14215810aad4b093c03b5699ad5604c2ad3c107092d495696995430931368e0ff86a3009604b4011802b003a4e4441296188aeb0e6c0df830880ef10742e696fb0bd2130cb8283a70b1a1724000857506ba01dcb6c827927fa5334b8392b70816008c24784790922569c16483371b4501de20e85cd2df617a42619705074e16342ee80010d4609dc02680c300ee09440ff93912de2586400e812d1b473eccb81921c80ef130c03b4575883a17a42c680011b4615d4b6c85c90b9a130c2df8fb3243a2e540a7836521264ff40989699025915d613c96d90b9a5bec2f484c32e0a17242ba804f076a4ff41b2834d0c264c122bac58d074e4e4435192b7177e0dd413185749b4710742e696fb0bd2130cb8283a70b1a000413b804d01864adc6d1825103fe4e445df96cf06e9368e2f485dd00ef08c4125807685872efc16140779f6649548a896a500fa01dc2bb8da2ad9f5bec2619705074e16fc3518b95243a15d6125833d255e5b3a161c37505860cf220ed701083a130c942441dadfe15d421c8421083a104426182312c8e158cb4496331e6a081c39087892e1a5c3c1a38f3b07a24072b87cfad07a2494ab86d239068e404ab10cd631ad213f45d645c194ce29bc27e89e28aeb10e4210841d098608c4000869d0d2a1a8c20184010b820d74b10830d073606f40df96472e02139c2b185472e1a0c1c96995412c665cd40a78574ae1b0c34b2385470ac65c0412882312cda586400e84632c6601f42bac5751f41588600085c10802032421c842509865c3c1ca83372e1210e421084250986591cb8085472c425c32b9bd61b1f495cd67a683bd2101170600080c3019210e421286a303e62114b9a830d04a207fc5669593255e00b42e08306ae6b000442281f30186032421c842509865c3c19e96470496151c2a592af0e6d5cce52e8d5b054a32e2b4fcb11064e2bc2a9ec6bb064e2ba455e8aed01ae546a5cac32d064a342c6958ca31a3a54f46994b098d3a1a8cb4f4afb95aa2b1c57d8b9516115cc615c8164ae5f2da466f967b19b15cb63588d2cad7b00ecb5e572ba56214c239bc6ab0d521a8c18581d90b821cdab94c647057e1ffa2e0c6ab0d5204242e05727974e3594aec8cdaacf70774b3d54858c4252343ff9484ae4b5c4453d8af709fa18d43419480ae4702a4b835721898a4c42a18d43107a95c7e021803f21015c7635e838eae370a8c65f54d78546535ab8cc6bb0d7a34a2b8bcd63162a2eb459c8d68ae2b0a8c0f381e114e94cbe0b0932ea9470d8caa043198632528a6e7c6bd1b9d5c4e0359618a29b015c02a914cae2307bc0f181e914f55c3e9889646a4bf491c7df83d124bd5c367ce924107a2492aa91c24b2a45))))) (q (q (q (ReplayFast.packedGroup 6 0x79409d8321160e4dc408d81550dfa1d6c7dd82b919d14ed6a6e814115f60b0c0f293b5160e34c2a6ec14105862bec00094dd06ca34cc09d8321160e27541248a32a9bb0b0c7bd88250c460c8417695d913a94ed6358862306420bb4aec93709b470c84aec4b078c460c847334421960e28fa161c2c308412bde56482a115ed32d61508cbf1b4632d2978c6bd2e59450606980d11951333666682a119193dd66948a669b471ac40f58327100652e4a174d1380fa055a613d4dd184e344a699c1e703ba2752647cd310542330a613c2a119612e1608d9730962b28fc5298b0785462862579c1ed2c0522260f78532904b565c525481b83d21aecb6f902714611c3635d94d285870b0c1568c8e883b2e141508b5c86335a449ce42e5998a0a84699410b815e000434a85bf0af2042c172836907360d741b581db037e309c20e858d0b9a1c34412831911222b8458986b115e62c1c29896f72ba2094218cc0af0d2a0004172836902160d741cd81db184e107438688250bd2206c1968318904b55fc5888ba919fa046c0b0807d03064ed4077470d883a042c172800106d60d741b4870d0d762c544448315104a368c53b48258b9a17a42c6857900021a8cb71959316e230cc1e584c32e0a0e9c4124da395ae0b9c56548898d2a0b94085839b083a16343868b150bd2309c0ed800106d60d741b486a31b4621cc438921d2722030c06496f11111368e35d851d0bd21a8cb6f94732bca2b24573921d0f9e1a0c06881610f3e222258ac70d184e02bca24470d984e1a5408582e50736076c000836b06ba0da458a870d0626206c6728f7516d9206e20e810b05ca00041b486a32b262dc461980768e1b107408582e50d2a00041b5835d06d22c542f4858d184e0e6c0ed827722da1c3403e921d283e2dc4261470d815e046cb129077198a368c13e9140883b309c34a810b05ca0e6c0df81bd03b600041b5835d06d215e405786a3083a2c3c212832d103632ec67d8ba71aca058408d864703064bc43868cdb0eae59e4183481b865a1a741528b59192e32fc08d816119de060cb99968509d6206c273441d984e0b94000836b06ba0da4057841d28921aeca918a8715c62c5c0b084fd0c8e1c4ca335523854a29d455d82e715914cbe1528c90883b1a5417287bf184e042c1cd81bf00020dac1ae83690af21a8cb80858f0a8e01f499795232b260c1c1848c3325a6550420e944d29e258fc7a55523aa4659a2997d7170d7e0a94a698b5c984f1a5408582e50736076c000836b06ba0da405785bf184e54f499789c3146e29a419686b115e65a945b88a58a65f02bc34a800105ca0da4085836b0736076c613953d0bd216340df835d0d464cbcb0583072ad6488ab05c0af0d2a0004172836902160d741b5839b03b6309ca9e932f071608c42ee82b50e9e1fb413b888921d645bc91795f18ace4bfaa9ec9c714ce278cb128a6e984f1a5408582e5073606fc000836b06ba0da4613532f8d760cb44d889c9265e26ea613c5790b7e1a8cb7f97010b1e309ca9e832d138a270c4d889c913761ae4173553daa7a2c3c4ef811b2d4a41fc183958b820a5b9aa9ec547262257c426283072a824b4c24f84032445309e3df8a6b14ce278c51c8a6f184e1784173551b8d76562aa6bc2a3139d20969c896e3018603244124d8182221182667cf9907a24832172c10b0d460b94ac985bf199e17a42e68b7129ae30cc2618d81243a0cb4a9e969ea9af042c1728ccf16e217a4a6b4a3d9492285c51e8a451482035c35d951aa9af535cac0d58114920cb44de5581864a0c9c4e354d789864872667c0af15f6062c667814128930cb4b4c525ba486496c1e88fb8999f062c57d8141065a07a4b4b9737148d0b0e1618ccea7b317ec23a861485cb0b942f48acd02160c66444921c85cb2b34085857905ca0c6426253719706497e1528b509a6334c41528ca49f6f188c18d8e66811f01740474d81a6e22dfa619c045010d2dc62bc858d0b921734a9d43198316050457d80af2d320c62444c4c30af216342e6888904a24bbc02295d1010e008400f972a911317340ff96f72e265bb218cc57900022bec0c583190b1d1086513925f14590c6634e869501964f5c61942e595f605042c793110632535c1908a2705870a94644410b861a042c210858d05860cdc444800106d21734057836b1b020b945b88b6915a2337c08d807d28912dc6b4c8a77068a2b5a172c0010c4657943118369015e16fc1728b1315f21ac4b2f85230ffe52341ae8ae085cb079403e8b7127b203441724d8180020da46c08b6d15aa339466e81df1eeb01f40a94d818b9a1fc40008369015e0d7458a81e500fa3dd2444c30d00020da405784c51b0222244e88a2b068a0dac518488986d222247db8bbf2d49222699a88889b03271cac089e314ce3604b12836114dd0b0e00080cb058557960f696288e6f07acb8e42c38842042c00081f3098a130c13b85cd0b92163412585790d460cf4a42814b2d8e0b0c39b4fb790c2218c9c84dcf910e0a8443d4cb79b9e3edc65b4dcf8d76147452d86210c7a373cb5d87feaa470a9465e8b5d2c3a3242a42c33d029653c4b6495229ef71af435c8a4690cb2194151884e986705047bd95e5148e27545138c331495323e1508c8ea4bf0a8c50944218002032c2104af38a4252122edc1dd0236) (ReplayFast.packedGroup 6 0x5a940ee811b0d2a1a7419b839b25ea0d740de82b725a61da4212c16509d61392173c2df02aa000421284a70e6e1d5435a86950b9a1a742df86a305ce29f4a3982fb0e7a1f441ec830d062a1fbc1cd8a7706ba06f40df8a79060e191c969866709d22a0a39ec0d30d6a16fca3987d30f9e20043d18ee12cbe10645408623077229dc19b94f10e7a4bd2173c6b50d2a1a742df86a325d21f3c3d182e70f721efc069841707b20d14186831507360d740de81bf15be2b2c18392d309d11efe1ae8ada8eab1ad40008a8905ce0d745724737894e1a5400081550b9a1a742df86a316322bf435d947305f61cdc3e783d9061a0c543b2839b0eaa2b5a39bc6bb0d2a1a742df86a328e60bec3e783d90eca1cdc56b833707361d561ae81bd037e2b9c18382b725a64c7c2748b0c8e6f1aeca899472894f00044d889c713921aec173835d1375109616f8425094e1d5435d81e90d2a00040aa85cd02161a742df86a32c1e1f4c3e788010e8a1e8cb00832d266a50bc3df80d305f610641ec83b90e6e0cdc1cd835d037a06fcaeb830709d613bc96984e729e22e6239bc1e92c1e1f3c3d186bb0fa62004196942f16ca575cb3184ef16c61cdc5b347bfa85e16fc3518b5316c22e1c068833701aa082472b82868eab129c35d842503d21a5400082df02aa173434e85bf0d46583c3aa87cf171a1d9417d832d07b22dbc19b839b06ba06f40df8b77060e0adc969931f09d22e923aac4a70d761d54212473d86ba4b4a253c42503d21a5400082df02aa173434e85bf0d46129c35a866516ba2e2c29982fb0e7a1f3c1ec830d06261d941cd8b6d06ba06f40df8b75060e0adc969931f09d22e8a39ec6650d6a17345c581e90b7e01f412d941f173a0cdc5b8466583d21992253c5cd0fe21a5400086a30e7a0c34189839b19ca0d740df9593060e4b4c2e68d3f03d216fcacc94f1094e356239ecbb10236173469f81e90b7e01f40ab86fd052a1e8c3e984190a5a0eec27d84f11ab2354439b8d60884b10942e0c32d036110ae96994f0884b07a434a800105be1a8c4f18a6f0b82046cafb830d2cda0e6c1ae81bf0e7a10aa16fc2df084a34bc0aa85cd05be109469492f10c861efc5c0811b065a01f40ad47bf83ca45041508cb527f22d6465487792036046c3d58caf19de32e439bc44b0e1b16fc20c841707720f64584442585be1c3435d842515ee1cdc53d92e90fa62004b92477380ba085a39bc32705421cdc53a87790fae4ba2212c2df084a1c323aecacd061a17342df8b7117291c36b888b7f083a0b94332cb3f2c490b7e11895810e1a291453389c325e229a44ef95832e3a5a8408d901b0eea1de43b8877314b233bc52887570e221d943f78a5d05be112c33295cd146d1c36ac097110e1a2754525834514911c36361838f0eea1de440087d70c76278c9748a6e8c8734b41508cbe836f533413c4155800205541b48141036e2bec0c5842583ca583c3e9880108430cb431d41b7800205541b7800102aa0da4ac08afb03160da441281410d3a16fc0f4842506c6598caeb842109de06dcad68cb6836f06dc52144259ef6291c1769519265a188452f8a532b5a296a0dbc2a314390556000869d0d2a1a8c0aa81b7066e0e6c1ae836b03b606f40df8307056e4b4c3ae84250f7e2c3c35d9523150e2b8c1738b16884b1094321870d054a2ebc5b98ba70c8e520427584ef09ca2e82386cb5916be0cb4aeb84eb09de13945ab46438c862eb2212c4251036046c3868cfb1aca059467784eb09ca5cca386c32d0e19206e152832d0236206c65f8c972aae51f240dc32d0d72534a212c42502362354680881b1ad1235615286bf19320b9c662475d8eba26c44dd89c9161e191c27e94808ebb2354215875d14da28beb008a6491ab278c4f289df065a575c27584ef09ca27723aec42b0d720cb408d875d09d6139446a8a6919de297246acb3909e2298a3b4ca3b2c0228da3aed6e114d2059451b442b947229bc2e096ea836f06dc0a0875d08562bec9b8811b065a062cb8c947e8ebb10ac0a08afb036e0a845ad818b0d7a1d5619694d2885705040db82ad26e22bec196870d031506de57d8f7b2b0206dcaf9842a836f0554ac081411a6606dc08d875515f63dec0c593992dfa28fc27584f114862354a6f8d1a8eab560457d96d703150926b0d938c836f535c4ea4155800216fc0aa835d06d609243b4875515a60dfc31183150eba2a1c5718b170572191c35881b68ebb1ae4a918b0e8eab1d543ae8b6b19c6580466d475d854a2d34649960119191d562df837f0642188c3aa8a2f175e2dcc35882b90c8e3eec3ae875f0ece1f7c0d98348945f0c84516933519f528b608d813b064228b23aac321054a1d5499a8b588eab0a94190902702360c8464b9637268e1d547dd4a2d857205840728fbb0d0e54143ae47698f7e1da49978ce08ed307943b482a5175a34046b4811b0572206eb1081648ed304ec1898c9916ba331415c811b28fa03943b4868b2d0d09262df966d145e09244e289b9136226ec4e486b906fe188c15c8647036f51f43b487670ebe1f8c0db95b0849328bcb368249145a274440d8a2a849304ec51786232cda09244e789e513a6597c15c9728849357640ee813b049228ea517c7bf145e278c51c8a6f03ba046c15c85c102c905560008afb02820b0ca6e93b506ca)) (q (ReplayFast.packedGroup 6 0x23563f685b8918316742cf916a86372edc5e2831b176922f65db8a8d06662f1240dcbb517822a34a148bc48b934f749e485c8901f43ec81d81811fb11fc61218237228d1f8e198831f185d1efe1218f688f5b160c11547a9a1a215a48da47a7a41a11ac91547a5aa72539a39bd1ab0e6e3e023cfcf83227608dc865476da37246bc1e88f828ed353c4261476780aa4c523aed081029e481a3accfd907a23f6a3aac6071b011d4e01f8f468e7b159499d473787a246da347d19723320f447be4425884a1a3a386c6bf26911bf6262967509851ba61908c2c8d1f5c44b72467d83ce0ccc321c6211ccd18de35185812d9a5bea30fc1ef03ce224230ec16309e255d22f2c6c10725172636085e48a835044990453183de1b0ca0a44a7a7924f72212d71103ce078454243d3898a113c26143498222127216ed2e90eda50da15fcf9901d2403a143c7710eca055415f421787a2404a0b4c6ab0d52169413a9723014e07620b2d5b102ab06bc1a44151991e0ab4698411f8a1219e2085c4f9290101de000807706de000403b836902aa17342df84a702162bdc5bf84250d62054455e8af103da51cc12d87d315da200431d830d16e22b32085c4a70002055403b83690b9a16fc0f2816905ba042c8a0864325e2327c684832d0702148c03e816519ce191c08f83b908321e9c3d287ad0f520a543c988010ece1fbc37d868f02b20f4c333863701de187430f81af0a820d2a08fc2dd000201dc1b4810b02d2129c19681550b9a342433e8d1925e2000403b8369065a05542e685cb0b921a8c2c69485220254ec666410b82d20b7425381e50002055408596d900ee0da40bd85cd04621a742df960f0fa61f3c14a88010e8a1e8c19693350a62597c770861f0dd2034c20c86bb05f60e8c069832d2892344c1df8097023e045c05d86e50e5a1b3410b81fb050e246a374c32d03ca341468981211a0656b468384ef2bad14c60f2960f0f9e1e8c35d85cd0b7e343406984190cfa509c1dc85311a3d0b760b484a703ca000403b836906660b7432182e7abe6200a16ec16905ce129a0b4c4a703ca00040aa807702165b641b485cd0b7e3dd40b482dd0fe21ad429987cf0fb61e8c3bd841927f20ee4651875d04b6509c68e85318272163429844a7800201dc1b495810eaa000403b83692b0205542e6869d0b7e1c342538a4b148a07a451e965b2bad129e000807706d2560438684a714d219eeaf993f8894f000403b83692b02582220ed35d26c90b9e1998af282cb01dc1b1800080ef00040b2836b0e6e0004085816502aa5b642e585c900ee2dfc2538dcf0e7a0b9c3a981610ac210740a8c32702a11076578967d177e2baa0a8c2a12c122b0a03bc077065a00040aa875300ee1cdc0f2810b2db217342df81510cf62e045bc960f0d7619f43e7942716fa1e8c09c841d15dd19ee150960916b105460aa800102165b6439b80770e7a1d4c2e685bf02361ba40a88ce722823424291867d1a26039468c86fd02721e8c20c841d877214c203bc7370002042c0aa85c90d463dd420e873d27fa19ec1868acd2b26021c5b880768cf7046cb048ceb00fa51fc0b081570cf61bf43b28e5706951cdeac087370eab270cb0489bc8e6f560439b89df2c4e275239bc1550b9a000408581652b021c34b6c85cb0b921a7434a811b0ea61ba452287370d765944b7046e982aa000408581652db217342e5869d0d2a1a8c35e93030dd2372409c807309d601dc33c958d0a620ea49c847538b1a055239ec00106ca059239bc5bf0d4628f4428958d0ac11c367ba96271491176ea5c965e894f29ec1508a74884b2afc1508ae885cf2b641508aba85cb401c0748f9085bf04ec6e642dd949a32ac1508d0a82d30b94537416582aa173400082df05ce059458889c3150a2be4561914103be148c1c0835d16262a1434e86950b7e1a8c57081610c8e05a4568833707361e7c0de81bf101e0c1c9b292d309d6139454141698c8e1ac431182b90fc61d9ca3e416582aa0b7c17384a70b9a450439b81650d2a00042df86a302d22e245ac88c1117a0e0416e8b69066e564c1cd835d037e0c1c9698075186a2e6a03ac32d0c4204f403a42dd865a17345c488bd118216fc9f6416982aa0b7c17384a70b9a450439b8165065a055416f82e7094e1cdc2e6914102ca1ac40f28695000216fc35184250236537c0b4833707360d740df8307056e4b4c16e87590ea61eac3b2841928fa0ee4a788cf482d3055416f82e7094e1cdc2e6914102ca1ac400081e5084a046ca6f95d92e5e335c0b4870d0f4e1e9414a870b0bb603a40ab4169889604c43098168884b1ac40f286950d3a046ca6f8cef1a6e34e4aec8cd3066e0e6c97a835d037a0adc969842519d905960f28ba90e7a046c000869d0d2a1a8c1868313073633741ae81bd037e33f418382b725a6059427584f709ca357239ec5cd1a76148c34a800102360794351873d066e0e6c1ae81bf19fa0c1c0b0864701ca0adc9698349027a05943b58d5509ee1eac3868d5c8e7b173469d85230236000466e813b01ca0d7467e4737800217346b38bab1a7a0cb4291873702360cb466f813b01ca0d7467f47379a7a148c5d5869502361a8c19b959307360d740df8cff060e0394969813d2db6355a253c2e700020b7c5338a6913be1ac4196811b03ba33bca6f8a5d14b2) (q (ReplayFast.packedGroup 6 0x8346434e9387120e14a668ecf012e00f41cf871d03f23072643c4eb070a0e1c1c48383190e324c6448647191a07bca404e8d870a0e0c1ba47a59d9e3c4435081cb29d2139c78293551de6132423387a49d17149ca224e878a9e151c2ca4e858896573273dc60105a1246e2328131123539a60a5863125ea0c2c6b6c219068105ce0b9845309c5309e96581328e370e7ca6485f50e352d860238c268eef1ae43ba877710021fd431ecb610c791c561bf813b0e292b7638e8d6d047637d253fcaab06d62c1453f835d15b929fe7348a7f2cee2c0230bc5430a9e185a734c3691555397611a82371ef91efe3df91349c9b0a942e286bf1c8f4d245b14d9f8f4e41fa6cbcd9f1b2d38ee34d84b89bf7154c2a5858e9b73479416b90849aef15342a2859084af15342a2858e8417393438e8e471aee08ec02a8e8b1cd23a941058e3b0b3e36e46fd8567006a081c39091710e5a095c15c82109c8f391c726820b1b720e141c48e7b049e39745e54e7b9bf63a2c73482d31cf539761058e8b1cd239346dc838707120ae45e44e118836577a6d2c0e9016d082e6fd8e4d1c3e369470880e91aee391c1058389070a53347498ea50e3a5af4390872d0f12541c1a38e8d0822577a708ce111c8f393438e82331bf5082e726871d070e0e0c723829d0536082c5134e4787120e14a668e931d4a387c6d2859d1c9a38441528dfb1c5f159c6f796bc9c23387c6d28389070a53347498ea51bf65af401d8de3abd21ca26e7c023002604b26dcc71d04fa38ea6c4c1e703d6270a29ac1fb012a1b32045ce110a6a022c75184011dd9360629385291aa9022e0458dcf1b11022e2b480430a6a14a477683f708723b642ee8e5d1e3616742db87ed0e56081c5e68231011638ba29ac5351d4636042b485291dda10e42ee8ea31b723c6c20693572a661e0472387e725fd14d629a8d891bc608c40248e5d011208cc0318e2e9bc714d46c48de31d463c84a4c8f089ceb0934ab04de39b7200ec2b482070e521e141d88d8188ca131478445359e4236e401d81f71cba090407485351d820e842b58e851db2025c6e78ea3016e39d437286cd1b0252546f14e85aa66391c71085671e3514d61208e750076149c294937f1c5e3a1476c95331c8e09f429a4e85812e03a401d80b70dda1ca453d8f1a9ceb149c294805500ae551a6e7c5270a520f446aa8ec09b0303f407d8e752a4e3bea29ac0950a69044e0b981128a6b360429b85351b9b4aec12c4d81840e1d6c390853d22e209623add337040d059618a82b90c46191c0b287ff2cbd05963ad876502c935a62c480e12c612d9e5b1932316cd35660df839a8baf0e242eb86ac9aab15f41e34d518bf611f43074d1f82ea347a67cccf90ccd34fe2b5858e9a67199ca19971c9a63151c56d4d2f87ca47ca694c5f90bf656aa692c56b0c1d347e0b9802c88ab194c22a856107d6138222ac4550c525b3268ec3eb2c0d3466362858e9a2b0c848804d13839213a2686c1772811194e32986570ac1342e2e687349a0f147c290851d1aa5341629185210a3a0f9469b4d038e565af2680d6470b1e15f42194cff8b9a591a67ac0132ab133b62bd86290ac133ae36285ec99d30124a1f4ce7809e11fc95b4ce58f96140a671c04d256d33860bd968c99bb167465a92bf0b6510a621496c699af167c9f54ccf833e562a1efc5230a3e0f7a666c231011932e60328c32996f027c0528734996b148c28f8cab8b3a0f721efc09707bd32a60c08502991f147c29080fd088530d61ef87890f8d309e083802c97ab16741f14bcd8ad253b25dfc72d1ff12ed627e9404975f4a8c1174bad8c5a12da5d3c3551a292e862e792b9170f2e1c1494b9d8a9a15142ca4b9b8c020b2a5ccd65d25712e5600d80d9045a4ae25c6c07b248117fe30185ff0d592e2e31486ad0c0612e25c3c0d904e5045e08b808297034da42be96c700de4ae25bfd68b05612df62bf822c96f317e42fb86ac96ef092c9c94b75825204ac9d048198d6a13e432388190a552dce06b93ba96e33a1c74281d896df0e4c0da8775052a2d925b5c1eb16d52db6a7c92e5068d2dae9ed80f296cf0ab42f24b6583ca34925b1c6bf28e52d8634485e696a7069c0578d92967f5c1458cc04d29512bde57b8bd513ea0a845f84b15984e2c5258bc5850d592c3ead9858e96132b8c2cb41b7836e10321ded24b077a3f0a583cccf242d2bf61e891b495ef2bdc15682a313d12bde5e682a513dd2bcea3882970bb25bea577d489005a4e8403182968b9307ac2e44aed87560e9c2064ae983d60e422e1c1eb0d82170c1c84ae78d72179a572c56b0b1e153ca524ae384a22b7e2bf858e95b7153c2c74ad9940a312c1568c6695af153cb63491b92364762569c46d23592b2e044805f00ca10ca3afc3c7079a01a439a42f1a362473c235906482ab1dd43b8875f0eca055417841ab8d7606aa55fc6b9279d2a260a593e925d61624b30454183de1502542c69d0d2217b2540c58b0b1a192a53ec24b0b2d29ee12096bc94f356f40e092b8894b18a42524a778d725c62532c3211f75297e2e3940c88b318a422c40d58c6203522c4c58925f510fe1d2843e94b70194b2a470d8e1a3e92529c0412a1d160e2c195ce949b01940308a3d8972130a50ec01526f11eb603187ac8f930ec428087c90f01246e834846d2369) (ReplayFast.packedGroup 6 0x21560f495d682bb04d40ae885506d2210242ac86b10aa20dc3e6883d066a0ea41d694f110b604f443186bb00560e9c00c883b2752215c09684c309312156424888710d6188c43186bb25762154291855b00560ea41d5836d11ba20ec42f84f12c220d8442682b928c647a420991ec910f21bc43588630ab600ac2a483ab075a208c686835f10be221c41d82cd0c22078c677913105ae47fa411c84902ca21320aec13502ba0db4411855b0a920e9c1d583ad0c22127c0cf840c90470da42ad854906da183c8f9802b003204cc1d383ad11f64a3c48984f31205207e1258ba082bb04d4013801915da0334459815d0e1315242a8859482bb077c1ae80af0e12208c0ae896511ba207c278895682bb4ba43e8870b28ce55dc0ae481f9106207c4b0482386ba00ac2ad87cd05a259dc28e836b1156250a384c7cd03be0d74057895b127a0dac4d4882303121c243b282b928f922ce45987cd114e40ce46188cf0baa21ca459d2bb1166034c57680af07520eb444e88c303da01fc43980ef0dea0a543c9831d2786395e45394f1116d24d60158021004e155c2a88ba104e605e411693bf0382075c0e7839b05fa0a3a46ec3ab075a54020aec95702ba4c9a45dc52311570ae4469802b0032226c096813b02360c4c072905690470d744114887910e13dc27e899a910f230c27788ba90471f3441188ab114e0594467482389fa256c49e816513491d268198fc701d24762268d3f3289613421eac3a9075a188c310893529e225ba09ac97707560e9c09a8851081a02bc95d896901a64b1c87a89828563067c24f415fa3e625ca09ac1350a32261c4bb885103da143c4b986450a2a042c4b5413f819623d209ac4eb10a24bc44bb81ed115e04d498994530d5e261c981939c826b13ac47a88af10a225dc20192fb027e03a409a89871cae057a09ac55b005615241d38019075a144c09a8615270a25aa0afc55b0a92197c16e894704ba18448b1413fa5e225dc42881ed257625a445784270faa1bdc3e98793052a13ac97d80b301621774069882b04f60e741d483ad01e6221c11882b113061d2435d83d527860efc4b786cd29e2057c49a837f027e208a443c97711ba4aec4b483a9075a4f0c4b794f1126a0c7444352fb915e21444bb81ed07560eb44c186bb273a1f4438592faa62b049ca0752f190a225dc0f692f1115e4c54991898725d24c0e3e8870b09fa0e9c1d583ad26061022991c97b0d7e0e9c1d58407081213ac2868513015e25cc4b581632b914c5695d8438a60702bc97dc189128e3434abb8972a5e307b44bd88f5074e0eac06592f109d61032978c0cb0d7e0e9c1d5939d0fa21fbc20685190a1e261c4b9864526b14b1e03e8886a577176495d52bd928e19146868972a5770ea41d580e108694a8e065840ca457173421651f382de4c9a8e7c437085946e6a2a9419050546de07092c6a35754b4969810d026d466629f85b6a2e710dcb18516f89ba05e41b7934ca2d743fc90682d92109451e289849ea283353cacc8296a26b1ab426c9006a2034b5caef501baa1e380a803c5ff08c13f6ea66840c9f772f4c1508bee9f4b0c9cb044f1b9e3630327c0d63514bd2c7e5908b3302ca2c7a621cc4302ca30da7bdc1e309e24e5a7bad09708d649fa7b4c5a906aa09d2790c4d9093d3c6e4f982a517a53c4605096ae9e1758144f94a879726049c5434f098d221822782c54529b53bee5d383970d593bce4f082a116b533ee97f92bd0fed336e6b18cdb1aca059467d4c9186263242776cc552bfe3202772cbd7054a27da770c631067d3b663f385b89d9f144c2504a3f9d9e0a7414d8a3e9d9f326c1538a189bbb124caaf4a478aaa3772405c80b1d9e0a7414d8a469d9f28841538ca09d83450c13e916e9d4b173c03b4aeb94fe2baa751c58925524ef497a937e9d274b4c97a4e8d9f4a50ec3e94e6d83da583a72cce5913ce02044da4e5980fe01f45464e418c6254fa70fd19505ae41a26dccdb921fd382626987549bbb098441045f385724ffca3285f28e771cec3a582b29b63106cb184cd7845a08a403392c88f4b106c1e5442b84320a5a0c4c16103110f162e683c50865083e21592f4841b083c6d8820d04161004772420f9cb23c2c704803b041e1c741c2838904665af4390872922e21bb415e8e41299a5304767420f9e160e0c1c2817b06ea197c38e820f1c12159c3d28db11c3e390472c827d046645ca3d2ce090ace1e941c1838502f60dd41078f050cbe07440ea81c303960e1c0c085bb1bba1fb49f7872b1cda5af416994ef16e1321e24a81308f4b0e0c1c2817b06ea19dc78842bd84fa56ea107c3850712167c2ce8e41299a3b3a106cf0b070a0e1c788820d296239b2106ce09041a02bc1d78d93041e3904021856503a20e140ea81c303960e0c1698b71033e0dd4a77865f19ae081a106c20f1c82167c2b2839f0e3a36c401e8095057a05eca57820d0dc90af61078e411b62025401e859f0aca0e7c38e87a5041b45c4a7b95bb03f20af415d871f041a1b323d2c38507061f94a6a865f06e9083e1c48385299a3c441d78e1f041e3a3438dc6770819083e7888389070a5334767871d03f2387c3d28ddd0b3a1594107871b1de6070c0e581a708f711ecb5a420f87120e14a6687a51bba03ec70f8db11e220ebc38e840d0cee3a340bd8e93041e)))) (q (q (ReplayFast.packedGroup 6 0x1abc01388772d86240c0f484ef065a5a0a140c5490aae0e2c006881f0ab618442a8830d06be1c24b6188e9120623c4358851f02ca059c476833711fe4e7c310942f0ffe1d94a46834b04fe0a0489e42b1874e0eb40d282b084b7171c12d482385564c6a40fc50b23e5124e06980d10925205e1d583ad103d205631086232da9057e261815e8ee70ea41d6891729e224823a1c3a9075a2384a7888d88e2f0ea41d686210c46395a38ac3a9075a537c616899329e224e2384c6470c8a255a1bdc37b0702003449346c18776297a013c55b0a92155c2a896c1004e155c2f3c27906ba09d22afc6c10546179a249c98d2576249a213c76128ae4fe220cc9611a1a267220bc1cd0d59104e02185692766551211ac235047e08e48584235a19608d489d43db8a42147c224402182be008400c808687ab15a4a9243bfa5da13820afc3a70756057c91c8551249216742a4858f0bba1c241188fa121f20e7601a85671bde081a1bfc2d921010c762bb875a82bf0ea41d3855b06fe0eac7d6815f0a92154418e8fc286ff0ea41e8855b0756494c01b83a70a921544931831d8b1e18542ee84652a1e5a22168c49d0cee12620c2c4930819057e01b80431ec1057696e8233272904fe2b48206824b15dc3b940f7a4964284235928c801f25dc0af8987024a23744b980f7015e0034007897b123e214499984f1027e22ba092c0f7015e003c4bd8851001a247c275933312ed03de4bb8aed10a2003c4bd800d123e171442284eb2a3d003e006891f10a203440af898707020e9c1d483ab075a05741bf85190a1a22bc4b9897703be058c28f800f081210dc4b484270f9e1e8c36e841902720eec4b784b90c36260c35d9585128e0d9447a400f90a20dfc168896b0bba02bc201831d12d2057c4c389770a1a25cc28f8519115e058c0ef84eb02ba003448f80d1070220ac1ce83a70752109c3e787d10faa1e8c36e870b0dee106420b818501de0efc1ed80f7024a01cc00788d52d290dfe168896b02be261c42888dd15da25cc057897703da13b409f88af02c64962168c15f130e214428988dd15da25cc057897703da04fc457816309e249620afc15f05a1061e21b831c82bf25dc0c388af09d613bc0af42d192ee1ad4168885103da4a7a18ec3a9075648aa0c3c18712ed0b461d583ad0c8e4af20c3c15d13061ac41ea800d123e0e041d583ad0a3a078c27e939d0f9e1f5c3f0948d25790576006891f07520eac2df85c50b8e25ec8e7896882b305843239314826b1c2c3b0400d826a05740c3800d02b20da41b68913121e05941af88f082b3208c0ac88c711861afc46193df10e5056617090330aae07c41b4835f2b7a2e84125855e801b061c09a815d001a0564439424785fa08b20acc36910ed0036006815906da233a0acc00d1046079427583a9075a091ca7887cd06da22dc44e832d027a01ec0ac82950fa614bc461424786da229a006c8232576156c2a4800d048e184448982d10f9a23b2168d37b11da0b4403d88d685a30ea41d58d8d1f623ea47b381f7073a23e447f841300e9091e487800d86ba208c12387cd07520eb4a7881e505a2254c46d8961027a188403d8329001a256a168c2d106330da446742d1848e0ea41d694f105a20da446942d1865a13ac32386b126ca20544008369285e22da123c369114d061e09a815d104613ac2ad802b003205ec0ef874306320d7418e82d1059e04b41bf82471262046c0b08647030e1c4440b93651281091e2ad81df257615241d483ad29e21f349bd86110e2a01ec47188df11b62384196852301a60df40b0811b048d1c5600c817b005604b42ad82cf24810dfe2ad854912861f349bd88e50c222e32168c31d06320d7441192bb0056156c17082d102f60dfc4c888bb12c90dfe0ef84eb0e2a252c29180d306260dfc0b189570a0e256cafd894e86ff04ec1bf87170ec11c560ef84eb17090c7618c835d104613ac18e887f0f9a4dec44181611136191c0ef817b0ab600ac2a48019059e04b444b86110d62490467c80e90e03387c868431d86ba226c4418165112d0c6641181df2576156c2a485570aa223e4489852301a60c643e688ed2d824ba43ed831d0e2a21da18ec3ab075a058c0b089031a1a23c218cc823122613ac2ad85490aae154418c831d2d82235c95d88f901a6077c97487d50dee20ec079431d9046235c95d88f901a6148c0ef855b0a92155c2a880e92d821ad497487d30fb60a549bd96c5063a08fc38088fb0a0e240c0b1871511da574c47f431d87523d741dd831d2da90c6646b92bb11f2034c48981df0ab615242ab85512d821ad418c883b80f621da40fc88f1a1a220a3a1c13502ba20ec411817b103e20f418692bb0ab615242ab85512d821d0c3e688ed2d864cd4b6247438aa2155c2a4855b2d82242c0ef84eb11ae0aac3a1483d82f6207c41e47438ab615242ab855111f2242cb6288d701a61d0c9a0483d8d8e156c2a485570aa20eac1d6839b037a19bc274890b12065b04b6286bf02c6046c7bd481f804e155c40f95bd03820d8413993be903f155c41e8361103d20f636380270aae0eac1d683610cde09cc49a8d13277d20ee1b581349047218c411883b108220f41ae9677109920f61b5886e904713ac41e886b06da0d7c411886e907b21ac1d483ad29e2216c31086bb0f9a20f41958a8b0a55) (q (ReplayFast.packedGroup 6 0xdac1ae89ab057759dc4ae418982c2077c29183a901a20e040fa80f10e321bc437987450eca1e8c385828316e651f43de81890306095402c82bb09ee048c36ac6d50f3602720e1c1cb03862d4a46fc06d2b29237605585ab04e1236e06f802c821707b408548d98b1210c4b1848d781d200d46f18a7a91ab1204a5348d389624fa431482cc8e771cecadd48cfa1f23d8401b912b2a1e4442463d48307fa3432461c20f2c62035245dc5611022163a401c04f020e11fc09941678afe059a2c0c581162d176e19385db1005003600693b69173003452348b7801a2d8222ac00d08a9194e00686529167003467648af801a347a455c00d15dd229e0068b749147003454048a1801a504a44ec00d2df1174600685d0901b0034406421d801a087244dc00d26c1225e00693909127003494d4821801a20820b5c00d02d5192e006864a911f0034957488d801a4ac2016c00d00591586006856091134c0491e488786ca0dbc454488383fe413243fc13706e920de41b8408882f072c20b48578a8e215a40ac1eb1029170e15685c28827119c209455f8b8a157a04cc623013121ee1198e5c823f193c08f487983de2d9a43bc0431799210e2ae8842827f010c09f48738d862222437cd7315b90f1606f83c490d7173c21548658d924c4a431c1ef1b11217eae383a8830f028c0c3485b801a09ec1d493a090af153c9ea485189ee5a6a426c32d204d02f618a80bc82a7078c0a94849865a5ae2422c3272541210e31596f090830c946e4483d83ba5892003c567000d16860fd85a090771af4b5f4837881e143c1f8482b82be429c860823d1ead207e2b285b2902f0ea440b82a1054a25e240bc8650751205615083928f7f00a400b812c8ee71af44d14709928a058445646a98d521c2445c46418c821914323961e8e87190432286472b5a255238bd33f15d22182249c1ff0926094230fc61f12ea07a44424715807a52ba384c4ef117d1aa627e84f71331196e486816511dd187606596d887530ea42c9d489040207fc34e86a90d2a4b8c1c4854b161d156e0ff820125c515460698b6a8a83435487382d5207913d627e93d287530ea44734427823601ec0ab43a9adb2109c49680af0a82228c1b2891902c20ea448e81e10aa21de438884f5030515462a883a9123a1df449244278a82197c49688a307520dd421381771245150649283a9123a1b0c421836f125a15043bc85578fae51ca213c3a9123a058c27b842710f115461d4891d064a21e22a0c3a9123a4fe443c4517815e5b621d4c8e707520dac49643a991ce0ea41b488a2875321e40ee8541122a0ea448c8517170915062a083370a93152c2a985948a83080c0ff852b860a0c0c3498d588a2f13f449244f5823621e21d4c35d11cd05de0bb83a88927005c00f8086804f009ca3a4419895251c21d6c97d25de018402f90aa875713d427f84fb1abd0ea610182010cb60d6a1d3c1e103be213a1bdc80b15ed0c7e0a586312cde4fa218cc7af1be50ac63618540830f09dc5d34167849a164a0afce5d0f7d009e95983e0804307a4374400f8d723452006c00d098a0082006c027121e00340af836b001d057e01389a507165bbcb04402b82361872013c02b004e057c0b396590fa620041d483ad29e21aec62e807d1091059e006802b07520eb401394f12b4a057ca14818710921aec1d383ab126e144c20680d3015e5a4a0afc02b07520eb401394f1106e0ac443f83152bc9026618f95e4804f057c2ab8551004e15242ad888d005600341d383ad00e659643e982950986144c24c8115065a055a015c027001a265c44983a9075a53c449e8321027600ac4cd886303ca57ac43184930a3e0dec36e809902ce0d9c4ad42ed8a2e127a140c1ef064e546a04cc8c306f6218c0b184930db900ae28488dc804f0264010400d801a26bc010889b09860cb41d483ad29e2250c99a89a880330c9c3be400d804e0a04006889711260ac4b2f88070fae1ac41a28873103e223c277852a801b009c140855b0a9218441d383ad001a0bb400783190d6210640f48019103e145424f81150e2a13bca2140198d6200ac1d38019075a04b438b849f2cbe13aca864419801a230c01382ed06d2003a176c00d004e0a042ad85490c220bb43b988ce801b009c140855b0a921844006800f0d6e1c22006c55b0a92184400c802b02f604b401382811672046c006827b08324e7c4d2907f003200ac0bd812d0236077419f82e10d6241a4a6f89070e85106659c811b20fe0cdc4d295d912790a061d583ad2dde0a0444b8369134a233c35a81e909fa046c9ce87d10e1618749cd841885030cb4449836910e6521c3238645102d003614092a5001a21ec196892a8503156c2a486110502225c495800d0d6e20523b9c81f133a54644d24281804e156c2a4861105020bb4b04889285db1ac41d383ab05da1c240f386830e2e34cc27592a285030034493800d10f6008426184a3266a1dca013c0270502003a40ad3f90ef21f5c38488cf103e26944ce84ef27011c2601583a700320eb40bd8dc9025a55ca357c13d2b0d0ac62ad85490aae15441d483ad0c42188c44694f110fd0a0635b855b0a92155c2a888772d86205417640278ab615242ab8551004e21dcb6188a12c025b02013c2810a9207c440f855b0c220ac42ab838b001a15242ad85510736) (ReplayFast.packedGroup 6 0x9603e8493004a0ea40148201002e02c408c812d1072046c82a827d110504661af836d0231016601282030052005c02c4183802e007c0438025040600a444a818310d101d603a81ff040639040bb801f002e021c0128189109e21a441a867d10b106260c4807d110a225444581eb0c8506261d48f85054225fc4b6861f2a3625d203ac01f002e0cdc03a40f1804a080c014801f002e211c078887d010e060e03e8059a482016409640f1875224fc49982a1067a03c20bbc01f002e0c3403a41638c9e58aa091c6e5295d02ce09e93c481630cdc42380b1016621b2058c025040600a400b8165109643441af80b0823321b40b2884a81e7390419e40f1a34e0c9c196888480b30db41b4835f0cb500960128dfb0b9a10dc02c4075810e514202dc1ed01e101662ae854b19d61842012c05b004a016472683a880b7016c4368075109e02ce1b5883e80eb01641d480750049016e0128059075202cc02d8075854614c202dc84f00ea20e441f805b2cee212a059c05903da00941d480b301e60a942e293c081e703cc1d484fd054a1714a8f40f387520a942e280d10d7e04649f285af03da1f5c37c87ab28f203cc078803127a2025c97341199162259c1b488f681af1f5c5b140b387520094152853100b30ea4012886101a201644ba948b015e5b64482405980b222fc1b4890480eb0da441f405990c22414059836b07520094152805902f6080c00f81ff0aa601d44a289670f7e035c82b82b9126639041e7896d0776417206bc11b110901d61d480d100e902ce01280591316269c1d482a512b220c40c440b1825a387a03ac51729150166012805900ea02c41ae8365130a170c4c740b1804a016403a88f712220d842e188f280eb21b41b2883e80b300941a180590232058c32284f710ea23243b04059804a1acc0bb8343075217142ee838106ba205c1d3805910a62174427852301ae058c32284f70cd20e4426885b10ef21dc43b787ab0e8a1f749c18a5f050615cc03a405982ee016427b89710b86262202cc177068601644b8864102c623243b0888480eb17c42d040598752034435985c503ea1724a458ae90b5e02c405987790ee21c4437c87ab0e8a501c1f09345050a01549af87410db20e84abe882e804b0ea415d802500b201d4143812312b222fc1ae836503be25d44d382a1071a1b02091c1ed0246060c12a836b06ba258c27e895f11020cb4aeb4255928a05dc1b289710f7226120c1c3a905421b0c9e9933f280613ac27e84f109f61de405787ab030625244b18955129a1ef4362864f023e0f64206847d09c1060e0bb8365133d048e1d488a9110e05dc1ae88d1115a1aa415093d2823323bc0bb890080eb0164012883910c2212c41f805b82ee21741b287b910d90166012828700ea016441c88610aae217a02cc075050e00941d4838103ea0344140851d03da01641b596d9015e03c437886f30dee1d143d1870b0faa18740b092e92aee1b740c1898f1066048c08c87bd14be0a0c02d82550da918761b581ed11a2156635a853280b30a040f6851d0752034403a8287068600941c081f50ab21c24456882d12ce5b6405780f10e3246e437886f304aa1d143d1870b16e61ef40c1957700b2048c08c86d48ab30ea4361851728050a0603a8287004a262c45f828112ea15643b987168ab307fc10183a903be0e3449d8e410c390e361d480d1061e0e343bc86f90a2e03c2140c83106d6269c0c4c517031101d6143802507520e0410181f503fe156415087430502262c41889750b8e0dac4d18891134e059403a893b1c8226523a1c3a90702080c0fa81ff116220a445685c706d62344465887102ca01d44528e4111690a062ac82870e860dacb3b89ad050222623a1c559050e0ea415096d9015e2214a24897e8ab30a1c012883910c2155c4278fa510d1155e1b5967710d90a1e41f8905004a227c486887505031aec08d832d28fd0096140836906da24441408369004a0ea413d801f01c620fc482836d06be0da40f88383040607fc14389490ab22544720892f0e86155c311895e8e8707fc1018e41125e149c322874312aa25340b781d9110204e41898b428ab30d7c1b4836d050e252435a83a903da096a2abc3a90b8e1ad428e83810fba1f3ca39428791ee191c35a851d07520e0410181ff0b8e0a1c3f0855711fa390432d45578aba152c2ac85530c425b0a143c6b50aad0a06140828710c2217e298884e850f0a1c42f8531134e0dbc482485f930a0dbc47942878752080c0ff82870d8207b435a853112ce24cc720825b12d91b061d4820303fe25d44c5893b0d6e3904574861d932a1de43d586c0850f0ea4143897513161adc29185c715d21dc430e895906c6241230ed48d0c46268a143c531050e25141b188f2850f0d0c32f861d06e50a061d4885f05020a844b388f312ea148c2e3836306de25144c286470d6a0a1c499816512fd0a1e1d48381040607fc720896d12fe18849a98e6c8503080c0ff8861109e20fc1b1836f109621b43238287108e390442c828110d10a1e1d4830f05720a1c3be485f857607c41b4835f06da1b2442f839b066e196e488865b11d50aee15d88c511c2238c40b48e191c225e4471c3691211238629889a08577268447082bb1356238c298897891c70dac48442bb89fa4f4c484897906ba0aea470c8171212))) (q (ReplayFast.packedGroup 6 0x14de26485370a724ab4962844080171e243d78bd50016110a419c489212d20c644684b2905f00eca7c482da91e0124416882f0916475a417d069105b3aa424a90629053167471741a98b3a06a240bd2b900be021a408d1a121d608cc8a14711a91e15b4388859508e615ec25c47e1a99a520ca9847bf8b860b3226ec5a707e1105e26e841689cf194c27347bd853a0a9c64e47b9a196418c16b91908f574b4c9f08da88f47149c33c838506e91df685082d723f91dce3b982d905a641b23b9d07705ae47723b8cfd721da060481c43ed87da138a3b7d09322320b5c8f840898ada1dbc0248acb07e610d406f80888edf1734b6e4711975a1c423b0c0311b491d162e282a515cd1d0e06d84388e831aec0f6807f28611c7e34986a30af6363a09ac1350fa11c669be84088e2f112c68e47118ada1652384c34d25a50a6642d82988de701ac03381d88db3044430394f28dab063c0ec46c1a146426c23390848d5f223409595a08d5b02a40ec428b85165c1a354c60f02321a962fb85f90bd217ac293411995b6183a045c08b02311a7e04588de8b03022c2c04697811622ea1d6c08b075919f60458b9a8cf7022c7884669811644d232dc08b200d19260458efa8c87022c6134641811639ea2ebc08b0bad189e0458b8a8c3f022cac4461d81162c3a300c08b1731028604580a08bff022c2ff45f381162de22f8c08b175d176e04595b28b93022c98645c3811618022d8c08b269516be0459338851f022c14745a1811620422b9c08b1125155e04593728a97022c98e454981164b3a294c08b2595149e04586ac83b3022c0ec452585360a7452045178116063c96745018116237c1e544d58016001405b44d18f961402031c063049a4fda249c5dd271510f698393008507153c2a3859084cb0da41a041d7956602ce2ea8c388117552478a80b3011619dc02c81d726a239c20fdc09503f601541324281869a0dda0ebc1d7022a0adc059808b05024d4414141d7856e02cc04581d705024d446ef4265a8d60af212ac0111991075e059808b034638049a18f1483a7121cadb41cd8f121ebca8140b3aa9202ca0e2c27904ca0dd2059c0b30d2e071412a839b0d4a074c1848acd039a075c0e981c516e102ce059857f087a09342c782310bba3c3c6c28e0b073a16742cf956c887b02cc9c9439184820e72059c56b016509561c883a72a923c52059c0b309d6151c2b68254874f15fc2b5940a87230e9c1c89549016611947168e9f0ad23cfc02187870e5610f41034391872207dc0598489092a54d46c08e2d1bbe3bdc75e805d007e0e9407e84931da654cc1fd8e431b6a02540c08c1c8927360475e84c9087a124c1278d851cb63ba42008db511ae3c3a249c5270a4a14a45fb83bb180110f61198e5a87c313bc59543918a4e14a41c88d551d910e461c883a707c20e840fb80b308ca13ac71b8f271d5a15dc39e8f3f0efe552412a85ef0e3e16742cf8e4887c302cc78a848b1bd90e9e29384c31c150e4608a83912a4e0a021c8c115016613ac29382bb8986126a143c72b027d05564f289dd09de277a059d37702aa15ac2cc80b302620a0c6ef41558d2e1a7c275867901660a1c0aa8b96850f14941d5828709da13cc5d542878a4a0eac5d284f9173d0556059852502aa2e3c5c841558a4a13f427b8d4681670a1c0aa80b309e60e44275869f0d2e07140e681a7018e032c63f82bb0cf24dd46ed846d1dee3aa474d428787224c94143836f05763bdcab18f02850f4c940aa80b309e60e442938287097e3bda059c39109d607140e6852518e6032c1b4836f034e34842928d5f0d6e045429285271aa62c2c0f380b28723055429284f909da0e441d38c7906d2349a1d3c36f06da313a1c8c15509da0e441b796090a4a0c94557439182aa13b427c85252c120c94586415589d607140e6852502aa318c0658369034e343c08a839083df07bc31085da872314946a386c303de149c6a080b315fd055627581c5039a0e441d3815518d6032c1b481a71a2e0f841928b0487c3345c2938d45022a1df43ba82950d5e2c120aac391074e13ac0eb8527038a0734294836706de0db46208c5918c2312c32481ef0d86055461883e1034e02bc50280d32916500ca008c67183e0a9c4358bba87c30dbc1b68c4b0a4e31841c883a70d860d9c620864903de055461884eb0d3e074c34b86a5022a0f8418395430cf10f862938c61061a1df43ba82950d5e2aaa1d3cc6506de35321c8c17b09d6149c0e281cd09de31946a180cb06c60da40d38cf11a220e442f98cd507c20e9c293852926fe0824992843d1d6e366c75984c91d5e092ca9983f317f637c471f8e911d860814a37443d8a4e350c29483bb1a690f860e986a506160adc98f87650ee24fe458043cf84960d021d3c5271a8614a469a81d30d4a0c2410483bb1c450e461928b00871f31ac2778c62871b13e42768c788577149c2928c6d18e610f463242878a4e14946ab8d5f087a3532142ca4f09f2298a0aac627061e0ae40aa838e850739c416b8e0a850337b473c82d71c3909562509515092d07d626a8f2083130cb433d41838b1a225c2f641778d6a509a08cc3830d9217fa078c2a1054e2f4a058c58927d101d64698145096501662b5956a804b152403a80f102ee007c00b8493067a021c0c1862300b2009441a95e51121) (q (ReplayFast.packedGroup 6 0x2240434919809e4adc248840a81134ee40444917ac62390248aca95064e2a72489ca9f065a305a488c57b0c65243e00d9368921b2e54137490b82ca2b42484c041206d241e1cc8306920b18c4261484f909e425a481ccf52acd2406315830691ff15ec2bf88ff0bad022e1c1808b0be6127a47fc18725c523f60e785bd052d23ee315830a910f17cc44348f983e256f2470c8e1065a3242470c8e1158d23de2d6856091eb239c12848f3848208ec85948f18242049c53a473d8ad21cf489948ef8ad619b430e48ed8ad617cc30848eb893a03dc53f48e99f3a36e41e8924091cf15fc2f846558be617fc24e42179e76085c80e454b870a149c2a58654896f1a9c0e884b691cb16b445948df8d36237a471d20b1f2e0f4490a48e1862a2ae246fc5ad0c55225626188950989053600d814c91a7138c32e48d1a5ea51c2465c5ff26d923261f48734918f1b141bc48c597262a1c58148bf9d264baa11cc24504723dc243ec66f10f922ee3158526916b1a6c1a883069163019c1164833803620ca456c07d13e922a617e852680eb4c6403a48a588da1b0232ac6550ac120ce00888328c5b3a2c31685609133478c16b90828efb1df489648958956127a449c465098a196c07b410b83da042c341950a9123295c52a8a2902ca28d2142c28509da13bc52b488b83d226f2443c5ff093d1966163835b0cb21582442d3670819220e32993ae910354c4286840e90fb19d429348758a261032438c19d03e521b691a846d241921ae2c083ca8c5718bc31585608b4f169c293414d80460532434c0e91fcd21865378a671672278a1a9c27b07520e24139888d06a6076242fc6050cb9214e21b83ca90a34bd4261484b9e66400c1e8900481c7029c071484781aa130a421c483081520fe1e98a3c848f161c1234833803a22aa22bc4570a3520b605185ab26ce231c1f848179a9e10e2397c0871a9e1b46126808c8c97041401645538aa6048409389b08aa726fc08d89d8887f54b41658143107d0aee325867881eb0b6486840bb8ca61372043c0bb087e0c3473a8553010e03d4136d5bd25de1f1207ac0490ada0c34200962325de0e82075c5550595021e2a980bb087e0c3473a80eb0ada021cade92ef038209b415d95b9069a0d8407a42bb8ada10fc18680bb011a154c2c58025010e1b2413688970bda0fcc2b095bd03e216b4326865906ed09b62a9843f061a021cade81bf037a03ac08a92ef0d92523c1c195df0aaa217c96883f1081617a404585f30c4e0aea043ce750aa6012440b8e75087e02ec0468553004a162c186856d00921b441f985e925de021c56680612b260c0c421869b0ac216b41a6826c8da339d421f830d0ada012497783a1159903d630880f48aa710e42b6858f0af615c42a9854d2dfe023411880bb1cea03ac368948e8e3f22bc27246d180924bbc043884700a6007494191c522a244640068567007e09c48bf875a89b7030c20580ab04f1136641684c288a3194c270411385b244b205dc43f01d602ec200811310950e86012888f061221641ccc6930d4617b2089c0bb080210fc42980ea817710fc1868e7501d6523c2b6804904f25b6405d83f307f254c438f80ab11420e64428811287330d344c0411384f202eca9883f92db239d40758115291e15b4024839908fa20e4a418579299a0a5c00681cf02250e6605d83f30ada09e438f9531291e10fc1868049015639d4b6c88a1299e0fe407581150936114426d845309b24df401685db0b5e0e6456640bb84f210fc73a80eb2bbe023411880bb2a121c2407ac2d905aa437a05dd48f10be02ec24482d9222e44c4893910b216a3f9c1d18097030203f402e81f92da502ee08a948f08ca126c16c82d50da2448c7ef9103215e443c86b818100720e8402e81f9012e0d342fe80bb059e1b9407a86cc8da33f84888803901fa0e9404b8833220e42cc86d805d03f20d342fe86d105961cbc170812490bf123c1ff884e90bb05e40ec4859907e01840434853a91e2146244884f85b2447a425c2d92231211e02484730986296c043483f861215ec2c74711943e0a6c522443fab36577c21f8231284a018438884c3087e39d4408482d8e3e12e221fce75087e0fcc4169222907354c49be948325a253342c781c9257120b60248ea907e648722f0c1810ace5a3221fc0eb291e1194aef80490bc220b4754847d243a100490c90eb2012025c01f843f245248cc07e883383020734b68443f812e00fc0fb85670b3a5af439087290f121bb45ea80bb0302484c8a2922700ba15dc21f482da1e2488c90d9235007e10048079237012e5af40c094bc8bc3123c1ff92228b771e243958bd50006081a075c83f1072523c4198495091620b40468231252e125424580eb0076211a075c59d0ace081c39087290e4a1e2442386ed0fce025c71794f90b762f5405d85e101d62142423d03108024a1241fd48f10661254245927507e64a1241cd48f10661254245912c906720b4046824d0462577c024883308020ffc1f98839208e3aa4820483990724244754908c907320e47ea8ea91fa120e641c8567107e20d241cc0970076081c39087290e4a1cb43c486ed0fce20bc05d88470b3a4c045ea85bb054a13dc41c4847a14a20fe754909e90734224a83904a906b159c85244478a7e166c22384c707e120ce8498833291d) (ReplayFast.packedGroup 6 0x10c03c8f588e7703a439d48159512130c06a825110f62052544c2510939206e01e94ea8aa3167ca75405b80b627cc6078a9917f22fbc35e807d0aa1205672c881a80b70ac45f989ef00b639b23bac323151227cc6078bd317de2f7435e877510292a2619182b117e62a542ea8bda950f57f45004a818382229c0d34a7f8ca20dc2536c129031e1a7c016445388a656aa491c025299a248c9be498783be270a49bc1ed03c626c2188c311130d207e97c881e925713dc6ae48eb8b5602ac05d862c87c313f41f045e58c1618342b0405ba566016ca2a80d1179d161e53b89b28aeb17cc69245638ada4e4a295cf8b05a63d9a24ec5dd133e2e74743893706460e2c1b586c92b7a0d749d581c104724e4c2bf85630ada08fc4c3849d0a565a243b696330aea09ec9df8b7f04ee3cd22bac3690bba08ac00d82550bce5c7c53682068a5758c4a3885890b0e179497a449d90ca1624b8242399d0e267c191836b275615d411c857b0b2a15b44c380d50a565504969892b11d6127452fc32d17f924de49b815f041a46849888f93245e450c8758595006a01542b385710afa1d6c13d8ec112a248742f584010bb6402452f8f6894db1c943f38a6c94ef2a541508a8e94db0fdc980927494d710dc49f4a5f91ae02ac90c4575864615d411c8986847b2fcc1508bd6847308e411e4a5b8192014252bc129101929562e7800c949f15b4a494a478b3a0e72520d4b5040d061624a8184934715f421a4939886e5642122cb7d02bd08f68d08f83047a44ea11fc939047e24e412289a2947f132436d482b8866037c9fb415f905621ec0af8f5485cb0b948ce4a358bb61582514c62b0611214ea958852935f15fc66b49ad87de23da319c9190811160629385810c6526ae3158304935315b49c549a780264ada3aad3e10ea926962838d2e930f261c54e83151521261e196898693473e0c12190ca8fe31fc487849a189ee29724cfc9831cb23e4a2c3d2eb255212c425985872cc908fe11f8f609307260c194832b1569179638493bc86230ca41958310872717941c98a771ac513b61d584f909d9267684090f905ae47824c2d4831309266e895909f05ae47ea440d1210bea43620cec881081106560ce819503b1196633685da82e305c432c49998ca613920c9c19b0326076246fc6a311bd25562a193a4821b042408646c1a51e2554360499393262a624cbd3190ef926563d5849e932729c44c8ca932cee2a7a216c42d04f1263e82d846720c12636450837493174f8496949898bfa1ee2188c31115a9261e194831317bd21761c1839506ba217242bc85722b12616ad5837493072f141968a8c81eb03d48d3491584f20d94a6648e5a182416416b918a8b4f1b1c47245a391ba0d74a6644d38b46169a0abc11b02ad10be269845c81eb03d4834432386462454192832d17e510b612e8374869304141a44169885e10b49b181c1039e05a24bfc8a1059d22ee021897e896f12dc31644df870e22ea26bc4df09ad0b7616e8be289af135c206431ba77a4d9c8db4317862e0c6a38cc54d0a8a1c62492c03d124925fe01d803f1f9d25de233928c92eb25dc4ba497b92f60a7c1558a2492f729b414e8cc292f32cc46078c1705ba2fa24bbc977053e0aac511497799820a7453549759dca304a4b9c89b052d25c6994880c9257119449547f78f5e539a36dc7f70db602724b6c1e92c250d5e1ab896c92df0cb4b53493d8ace5352006d489001922e62a288b88ab7156c4514857807a51ba410c55510ad08762c9821c8e2f164c41046058c0a24f21f6c6570e2d05d60ba83ec8aaf08242ab496d821e45ba324c3830c9118061c4860092d700ec5bf49698aca33ea4b3c3292cd525963188a8892c711d4a5d48bd98962eec1538a04865f0cbc45e4961a0b6430c16b918c91ef009447b495f84ee10224aeca3f12b91c662aa87188e7347548d791610e723fda4aec95d17d9213e427922292bb27c41508bd092b710241f88507081d256618396e3111d240648081ff0605255e13c88a104e9255623488a5248908fe11f8f8291430d3413c43d389860f4ca7844e9adc6228223cc4e908f2139a168c36525a60b424a9d20924260f447ca4951a40e3e4c1e89210929f2b3490e490b96222b844858b12929b0d9413a410d821a07624a5d4f9288e4c024a4cbdd1822303c0b28be48e7709f439d4459859211641654947997e323465e8165192d251644684b491ef225c47b40a9815209d2038c88d095201c24a1c8a30a4d2506af695d48eeb02f43ba493fac6215f406a83c68c5b18b4293487b82be43047ac823b2151057e0af887b048208fc7b5493d86a20b2a49cc939234124ee2c1873691e723cc7b982331ec51e7e0ae879e9023130c262847729e108d611a881092733e4c12090ea926f4c449c942498d76092249ac5f32949239632785268fc70ac463e43318d36239218bc7e318aa0c5c61d432f866231541978ab486630cc4aed45578e3a155a498d5a3126124ce720858929e124c62c4947b078d02c60588e40925f13cc63948af915e138a496cbff164d24ae22f80f6829b05340ec492789f613e4599460f8be6183a492c0411f950c8e194832306562bd2491c6290a951eb62e787ac8827465c8cd91a32316467c20990c0924320747bf44ed89da2e9248fc4890c25247672084c28113)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15063b9854090ff520c43f465799be2da427b8cd889c3520c9b382730cae1382075c8a101d6255a445d45f1761218e431888a948b218c57881e51489301e27b84fd180d236e46d8a66930f07744c34be797ce2f2c15289ec98e7152c54a42c5858a1582578c86311162bc2630ca43148a13bc5254921989e0a84611481d924220747ad82331ed93166011844f128901d69f48074885700042158f78989308646a74c419882283a621d4cb154531069e38c809723310c63e488b83da222a3dfcb910f7d30b68e191d909924742613c46723a1307e0c8812c983b4efc45882928c07282450584ef1421175e31785d6896f22cc30184b69793147429085231a6d2b862838d4a924f249c5708c1095eb0a746514a1b9f7240a407491ca92e7079407745258a4a286a45cc81f235d229645291d2829b0a845e440a984ea02a4053814c914b3efc074902c8a2f0a2407141cb8396145a42ac32d10a9142e2c9897282e3142c57a4029805205c2285c4eb1149114e28584528b4f0e0c2d345a58b2622e2146c5a50519306e01a8031006e3f640398f2b149e12547f3464b8406192a449c693112520e62b5883898131ac431a443f8bfa10fa038c01100e10d4e1a9827086631a8c19844798ca611e2477c67311dd022e364808a8d5315ac3544517837a145a0fdc03103f52bd61d7928e914b0ebc45244edaa2213b457a4bf9981213c46074bb198fe31cc27b8b44975301bc1284ba397f22ada495c92b17522ec42778ba29827315caee8c82980324dc2974bff854a31ea5fecc2b14220a9464140ad838e073c0564a7794ee405212cc095295e4d6c12c42b198360ac46124bfb81d20a125fccc85187a175463f412b825604a4016492b925613f42788d6097ef2cd41528b4690cf219c9064bed91c259a4152966c97bf00041498f7897bb282c63d82ad18a12f5e50582ad18f524de0f48936851b0a34b5444e9a652088c35184e897a71ae42f14bcf95f60cb40a04bcd8f56126a3aac75525a52ebe3038111175d2eee156925e975f036c2e88734975b425c93f8469250d2d8610d880c850b0a145b04bab901a08ba418c10710611da623b8768974b06640c885ae9737005462446038c0612c25ccc2f906a2149a5cbc0db08652e56311813b25bd2e4e86683d523612e461c282c8971f097c5b948c9805a036c4644afda3762bf47c24b8d872e1b2a5c5cf8923c20f448f349eb95ae531a4cac99509751956106865492f725ec5ec8c15054a27e2498ce41126120964f589ed02ca27e2231c49716f2118a0a8c15110492b5e9de8ad695e72bcc06e80e107910b1e38b82c716e52b5e56b96310a8659ca536d0d1227a08dc7c24a39832e29b24dcc9b91472299a5c2c23b04663d7a0b4d4cd02d12de6ad384a0963f2c7c5984a3993c629bcb3b8a38937326e45a985d513a258045184b7596a6299a493c92712592dce42d829090c321844e34b6196c22942495c92b1acd2cae1558b2a96e3078c2994b67982e303c27e8b3096c329a42798a5c96b7116c07b4b5394d228ac0b28a36937326e44e389bb02ca27225a1d1c7204a03a47da4b2b96b60a7459746398d7618e2581c2ab053a32ea4dfcb03137e0ab45754ad385e211a45694a57806e01047a140c58256295a05fc0bf018a00b258bd71b1ac92b5e9de96310e2e2b5c14844bf81e612fa589cf0511f60cf2588c85b25911266494931909312c3e303849693bb13bc4ee48db89fa29ba06dc0db11b52c360338432960b004c71940ad815a2232580c88f06152bb68988aed21fd2bfe2ff936e95ef4a544bbc977249524b64968bfa95df1a4c5774af5975613cc5cf4aef8d361a8c3164aed88ce449a574d667194521ee43d8313065a30ea573c1a3270d2b8627f8b2c95bb03a45b64adb8d764e3c35d863495ab1234a5246598cb24f32568c69f03b2140406d802c8d5b029c3564acb802a57e255cc57b0b912a56082861e95172ae42f64a8991464c2a334c4ab0cd129de0748fa28eeb12142ba449d8b3a0e4202dc25100b508e603e90f480b708e402d92a701aa130c24e42398eea016c364835d04a208e2347c07d150508e634782388eeb09443ba49ef9e5a09f4797487b95460c5455a481f9f4203a48094815903e1ff23bac05b133e1a3e26180d50621054e4f7960913e501e62cd881a80b7205402d8a8909860354262846500f210dc0a985dd10f6094413c8b9d14ee1a3c806877507ea02aca9885b51d0a09d495c8b810392073c71d84e48eeb2a54545468f8d1e2e043ba4a7793de218c568405b80f210dc40a8153015e09dc0658a8910f6094497184250986035402d8ad114ee08f4b4c8fba80f3054c03c82e5081e13ac43d8251159501e690e84c301aa1314232881502a6177413b80cb10f60944971919d084a48848b6859f15a229dc902807929d52b464f789f71f6e27aa565cf0b13dd2ae696a959c952b2a548708a4724052a562b280370762543c3c3828721c921b6436907e952326d45078a0b0baa27f2545cf8d1e6653d47c74153902a054c54486c90736070495c92d704a20e6c0f881bf03b62e7426180d506ba0dac43d82790bce252412985a3003625e420693692c52186cb374153902a0d741b586c9073607c4057825110f612744c984c301aa25240a989f70baa27aa0a9d69900fa305c0a98b3080f3) (ReplayFast.packedGroup 6 0x363621b80869b13429483485dd011a3844823824d2122053c826488385a60272013cc571856009c50841d39736074a314c6291105195e49586571505361609584c49b0322cc261490f921e02ea4eec9dd13c935ce261888d1761089e9df82270b1608ba67ed24d1f8a0f4493249a189fa26824d1d6471346163a663ccfd0642331a433c867246935a68d784672399193602581cb8392072a2e9c5d30c992e0e5c18bbb13a9359e1fb85ac9a67083479b8d671cc6359c78e8d69041621bc0578dc11ace1c7443b87290f0a012c6998d1508ca526c77f486f846202344374d69a96e08326b3cec504193596a688274925f122c098438d871a24bc63f4d63ae0215ac2fd88969ac3029c1464c979fae3ccc1208ff2983f040c60f4b1782365a72586c4c72aa52bbea389363161926a657784b0918f15fc0af48b78ade12246714649849626a22c1c489098907de2cb939300b5027604e91f4822f0e8c01f81f7012e20bc37286e70d9a1b8408b409d813a4652123c57d2942151c2c7414f8ace10f443b409da402437c0a7913f0b06479443b87250fce1ca43c286ed0e421cb48b8823307aa010c04e83f707ea40048ff82bd1a2a11b48b391f923fa41bc10080ab048e16e466485dd0a7a192427d88b7016e002410a827b0b46237464b8b16916f053c89f90df046603a41528f8b2a0e530c8f5464990ee1ca437680430ad208cc05c9441054a00243ad42479cee13fc05c80e91f16011c45b8ba52569027686f814f227e160c8f288770e4a1f9c390878904660f548f792cd048e100c8ff846d09fe13cc837809d033e459c13b8420848f437c0a7913f10ee1c943f3856923de4c0439486ed0e421e2439682332002091c46b8347054a3e2c20895072bbe47aa2c1c14f227e437c119840107e60ffc800920123de47fc0c3d6bd0ace167404b893d0e4233243c4941a829f46540c390010da2053c7c54247a002358486f41879aca39dc6b191eb00de58c46b385bd0496091c2c492a91ad2160c96481932b5e061c13b86491152231c2cb4d679ac647ac037857f079a437c8ef92f513d6028c13b82d92ace41ba6b1c3d11ac535963688f8a9ac7479420091f4829f053c9004d61905e47ba0a7c0e921be090401a856711ae29ecb4691ef0e521c940bd86e30dda1e143a680b70012020c0a791df0496358c13d82b30bba29f20a7d0df006a053c837813108ca1ff46b091e49ac716248f583d123ca0fcc8fa4d61949e122c8fe4d5980020a4a6abc25500be00440e581970b5d35360c0893c98bb1b1c36282a8984f4b4c7204459a5a653c422c4bf7943a1efa5c2c6f316f92dbe197960895d31234adb4a3581aa1624107464d8c9a505a338cae9064e0c94563466b8ce219ac2f98a3496b73fa45ad4b6ba7262d2e046805a9483159c5204b498a9a1514a2c82ba913b0cf444e8340968b157c1d84b41a36a309c8ec4857a34a3fcc42b9196967b25048d34b3b927e53c249ec03b298a5712003c00712790a365d3828d0a4d2cdea57944729a9195e1908656966b011ca3445438a8e150c73f4b1b8ad6149c451860e93034c64a41898094e7353c5c049cd970a44e244fc2ad16791c1e12582468ae70004acc876c884329cc5a2857316961ad4b2b87d3100210845a441778d6a05dc0da87068b7f1ad40f4853316d61f4a2b9cb450ae62c6c5a48335036115ce5b78b3b168a07a42b98b490d7659643e987d510021bdc62e8b370f9a27346ab8b348ae72d243638383168a07a42df889f1a9a17541968b372a3627343e68b4117ee4bd406a8631114616342e1857296df0c94b048b4496d70a5409e8b64968f02347c14b3d83ca01f435e833316de2daa2dfca73168a27342df8b3d168d16fe35f80010b7e391a6abc0d128592cf65a280010b9a2cf45a489cd0d7601f4aa54d4d866e29cc2ea8b369a971aec35a8c849a8b351435f941c9a8b303435c8c0e9a8711dca4d492592aa34fa2afc8bb1249129e28c837085470a8c253855e99db02546764d418ad2483269bc9411a3d34ce10583d51b8134be79b840e9a5b0cb468f4d27aae22ac2692d19707aa430268fd20707aa43aa68ed0ed07aa4822676c57719d904662b58118981746d41ea90d0925b48949164927924e24b2603cc0b165a3044601844b180d302e68e84fd09e230142258c0a9a3b2ca4599844b07c1345e2f489348f4b02344cf46a58afa1e921d3d59b235e432c10683a707aa471423291d715ca1a94a5243a78f3e0e9c8eb4d1588ce39ca33ec52705f219f2586d4c7161a08ba689c46507a9132e17796491a2650a42654d13983230bc01389fc987b003c61e42dd96460b745fa44af895e130a454cd4f0bb222a2498c5891261344608287be9a1f1a4c7844cf98d7633e2686c5e7067933ee243848b081933e635f8c8099eb2d145588c7d1b4630da344c6892c51210e421840899e33f940c0904491271a8c44947e38fc63152677c4a1093e12a43d54b17962e34b2676c27d00ba373266fc87519af058c26e867899ab0a0ca524b85970a3dba664c56727d65af264ed3690ed92fe65fc8b30992f24542064c8d991a13ec27c8b4a8e7b1cf499d4c9183fe01bc0164c8d98fe13fc5a24c7987e21554aa0484598fa31444228b4494ff29fc33c4bb1916612e25b4d49d2e092bc6a4e876c8ee742e4856827d218d)) (q (ReplayFast.packedGroup 6 0x46430e40a1823202822ffc1190bfd17ce08c85f28be304642f845db8232176a2e1c1190b8516c608c85b08b5f04642d745a1823216820b5c11902d5152608c85488a53046429445278232149a0ecc11903b113b608c8025261616842f243ab89da51841d58d4909fa351a38ac46d01251c3e09380928d570f5416982d920d51a9e03e963b15651a66abd88848d13046435682748c8b0794a16462b976e58145e0450b970e142a2c9c3e5236d14d61538a10894f1a2455f438580260e121c4c3332e390b8e10c85a50b26173c171858d0c550e1e1718374870b008c5c7438396c20032146c1190d924ae406c828c824714d409142e382321b144a142c782320e64012858b0ada2c4c244945b0bfa182c08c8cc90edd0b0e1fb88f6841b17349b1882a8417097416341d58b9a191491541c3a3923fd4863915d0076159c59b41b7865a50ba08cc1190e3a082435581d5036e070ca56825119d2021c0e8c3f30869070e35586990bda083408c81d10d4e15b42c7857d0df906de106811903a21a9c9dc86fc829f093c0444119836e1c3c0e18d93015e082c1c2838707120e0c13c94cd029e0dec40582c3081a129ca7286770e2a093c17183d508ca046238ac71d04120e1ca558250894f1cf4253873d1b2602bc2068e191e463b7438e820b10ee1c943f387210f1211941c483831016025c2ce893d07c62c3496644a79b2602bc1c483830812202c1058b4507aa1dfc7098e030f1253ec21c414f829e0e1c1c1833b0e3a08245a5414f8bba0e241c281c31b2602bc13c94cd041600f411884a70e2a1194309814e8e2b0f5480d8e12829f1c7470c8f23029e3b72253c5dd07120e140e18d93015e09e4a66820b0cbe1c6c70c871d10ee4c2479141c39b2602bc0e1840d070a0e0c1b983850706129a0e1c38907063de435586990bda0e141fa81c306e11c3e0db8dc70e1e5394731470f9c960b5c6fa41b7836e397c10581b71bea15a44378d331b3a00f410387250fce04541c2838907061a8471c94cd1ca224f4a4b92cc8d4315a401e82070e521e149ab87250fce1bb439091711c421c3c38a41b79a661a841c2869907120e0c46687a309d619e40db8372966b119459a42e38e3a37dc1718df88f4723346998dbd041623344378d330e7a1e8c70c88d587aa1194aaf47a38d420e1435586990d4e0e241c187a30cf238340bd8373127a09e4a668ed4919b538c699820b0e3a0e141c48ddd119a235470688770e4245c478b82bd1fb6391246ac20b119a00f44378d33070e0e0c46a83d51bee0cf438e8df905c637e41058385070e0e241c182c30bba588c70982792a1e533470148d584160e1c1c18467295a23545668e82919b365c6998d928e1f077c97f95bb29ee1c54a6a84ff0d664e6c38788cc9ac312a475c4d5786d60d02664c5eb0bd223b205ac0e901691fde26387f6991b03a44a54c59881e103421b953097db32945fa829d14952ebe925846d252905c60b8903d00663d7a595c5fd040615ac589c6970c21007e00d801e948b07546b04a399a66355a4c3c565260118a600a8c588abb157431443ad9a660eb22afc3af0abd218e4318a448dab078c4c3451780ce145a066c04b019a065c69986d491d755ac5894201840223aa1c9d321072521761b4885c887f15ac21f4669809628e232cc669119501c63398658803f007c03847c384622caa213c329084d1d7e1018bae8c53153c31446458afa1d7a266c1ed28f21f0c32284ef0999268e2b68d8d010e0fcc4d1426f84de09cc47e86ac929b475c41ac0e920611d46027847f274d16161a0899e89ef052c26142df8a2a1312138cb01067907f625a84b30b0a0f2a0d4cdcf0c9505f62108c8d18d613f46324171806a00fc7a54125805e033479540b7929a09e2049d0a1212e002682381712122024c84281251ea600dc852800907a2422c2be80b71faa100c851817d02ff08c42cb417d8b3a159410383d50e421c943c487e7259a1b0427984a907ba10441e340b7a14a049405b4171824a3d4c049908507a2422c2be8db1083641341e3823707ea12a40b883d48127411c84b83f321220ffc85190a508023f540be8835012505f60928f530ada002411882372716413205bcf5311ae41a2049c0972d7a06a42ce893d09ee3322004c1251ea641a45f68fd5214a0024851904711ae42441fa909680131774852906917da3f540928f5300124214823856501d2090453d968d07aa1c9427f8ed8801304947a9906917da3f540748031214a17746f58de7208e090441a8a7b0e421ca439287510dc61bb43a687e7056a0acc13d8d8921460e44710968d09aa02dc2dc853f0b3641540be817f00120244049827504e2020c1a188a1013a07f416f93f89b1341a48528bed1faa04947a9904711ae0fe48484beda08e04947a99069048220d401a82070e4a1f9c85285dd2602425c1fb9090824b425c09290850802021c04483f31faa4294208823121220d1c8238d030f4104966c4808d04620934127904720d2413483f88770e421cb46c7908b2a0e049413d82e117d9363e046904720d2093482688770e421e240328e112bbe30cc84884111faa0d1c8524d898da217ac2f49069214a36348428d8921164134046857700ba17746f48231049e162c2c6904720fe04fc0a7872121221cb4092951705c6415404e85c326f9) (q (ReplayFast.packedGroup 6 0x3bbc0a78eeb08da2e1c3fe414f8076053c23d8ee2829f0f6c04a846b191e1b5c3c193571ddd025601d8095029e15bca2d83db07e60fe46eb8e551dd63bbc0c082bd02ce163c2cb857d0afe08c47588e27011e1e4436f86ef2a0e0a9405c42bd87e63bbc1fc8eeb0bba059e01d856f0a3e14740b385030a0a1194234865f050f52ec7714167807615bc3e387cb0f5e1fa43e485b91dc6197c6a8414f812a0f6c0b38e531db600eca2d8dd51d960ffc76b8181029e35ec07480b90dda1ca453d8e04829f00eca2d8dd5029e381416c8e8082cf00eca2d82871bae0ffc0b38de4850f00ec29182bd07fe0a1c232847d17323be464787b30f360d1c78c428780760ffca2d949102ce362c1438e60857b00ec72a82bd29222db215ec03b08ca123c5cc8eea82cf00ec291851f0a3a0d1c268879d1b86383c3e5818117321414097c4650cbe1aa204ac5ef07b602540b38e251c9e3a9c15e8d791bfa3894727823b01d23a9c53d85670e421ca471086cf0dda04bc71e42bd9d2e3844747808f0f221cac6fe82332d79059e2f7840c812b0f6c2f780950dae393c750840d0afe00ec2b5859500763a5c7538db11d1e09346bc8dfd00620af474e872119361b3c354865f07810256727803b0ad61bac393878f0f3a0f7c74a80951c7a04bc2bf937d0bf23a9c01d856b1d2e0af46bc824d0bea059a15eca7b1bf904be2d580ab1c9e00ec2b58ea11d2e38940478e8f0d4a38442be841b002200746bc937d07e203a42fd8d29102620e40978dd0812b1cfc72780951c4a0af47534095812a1bac72786d10ec235e205ac0310169326e01d848d08ea37443e48e9895ab12b429347c988d2323a2f7c5ef1d4d17d62b585eb0bb616522f7c3db0bea17bc6fe45f587ea3a5a2f7ce9509a3148c1a387890fca1e8439586ef0d1a06b40dc86810ace5af441788232601112623a84c487b700ec3e48d950892516c6d340ff8bea03fc1ed44499b6600ec3e48d95091a36b4354865f0892366428f851d008639cc64d878309a236da224cdbb15aa36b401d851f0a4217bc2fd85fd1b5e368423380ff1b6e11241fa87b3195236aa56ac7c91b2a2b5401d47c99b76329c6d380410f92119401d87fd0efe1ebc6478daf08ea36ca653c7c908ca00ec23e8daf191e1ecc3cd8ca71b5632d46dd4ca787e636b23e4cdad0076329c6db86a90cbe36ec3e48da707e636646d5856719ba177457247c98a3e147423680410aca1f22654c79b1969329e6d6803b0cee1aa264dcdad07ea36ac3cc8dba99170fdc76847998f3232d2639c3fd1d9530d6291851d1792112c69a408f8a46148404743c18a46148402b8241078214f45a24b99812e148c28f8c3517312f46254841b17912e9623b84bc9733147c28e8ca8970f1e0c0c08ce496db35f4143c09707be4b943b040f181e22fbc14e8c9e807700ec792407f996a4afc4c3403b9c3600ec1438eab00fe0f44763407f970e36fc01d80350a462e6476f834716da1e8403f8d02973300ec1438eab0afa3c4c778841b1b620fd41e38e351e3e12a411b83d508ce3c025c3cef117321c843c48cb5170d2e6601d80350ace39945c2c241040d0a1e1438dbf08023bc2143c03b1de20fcc76f88d71cc900ee6c88b851b7e00ec2b38ef10d0e148c0d981ad0d022e64755828707ea3b7c1a392c10f421e24377877f29824c54ae1428797323aac5c28ef1081a38447638ccd050d2e665c28dbf1de20fcc1ff80891dbe3c7c1188186970b3bc45c284011d552e167788b85170f0fdc76f4b858a46147c2ce83dd0f421cac666813e850f148c29086d11c6a01742bb83c1050e1e42560d5e321fd266e4cd8612943301f40f287d30faa0a5437b92f28f773a942f645338236024a00cccb31582286403e81e5170a329c65784c5170e1aec299942917a21f4c3ed8c8b0f761dec7d58cad27d224fc19b801919352e3e34f9368970b2e146588cb3195e28640f68ac1098a01f474683b9171e003c65693e919152e3e50c81ed065a546a5c2c43717092e1e6598caf14321d041dc8099191601fc0f686bb1582131419a92e127d232b25c2ccaf170a1b2496a4b8599663e9464d4acf864a0c3c5674b618ef21f5c439499b99aa220636288848633266c2dc8a410fca4104888888122520c648904b458ace4fac1034b37a19647547fb91d3030e46fa595cf431e923d4479481871e9d2c6e8788b1381262c3616b809c95ff159c8784ad198aa2a9c629800f185d078621081e103be2802137c6ad174d046608c826e952b046466449a982322caa113c119044d250e08c8ba48d5b0464356466b823219aa49ac119135123d608c8b1a91df04645c2467d823219f2454c119115123b608c8d1691cf046447a48cd82322e62465c11918e502a608c80a88cd30464334489382322bfa32cc1190cb1221e08c8a94910b046449a4071823201c22bac1190ae91dd608c877490fb04645684201823208022c0c1190b0121be08c88ca821b04640864195823206520c9c1190325134e08c84d28c5b0464316460f8232183a435c11910f920ae08c88ee9017046444347a3823223b23b7c11911251c7608c88e68e37046443546f382321bca354c1190d51140608c85008d3f046434f469782321a5a33dc1190cf5196e08c865a8c870464321464182321902313c1190c4d187e08c861e8c3b) (ReplayFast.packedGroup 6 0x14e254859d0746014c7b190bd2246433485990431fc603f40fd40539c5e0e7479e403b8ad617cc2b04009803e15f42f485eb0bba4b5c9b495d11aaa58c45c0801b095a149c004840123523e6c8a4823b21e60e747b4878a801317a42f592d71aaa12b429384a926d2006c0298011170258c42be95d1003e00942ee840d0ada52dc75493b90a9608c4a1e803b001249bc810917d00720e9407e8181024500ee01d8fae80ff284403e8ab68077407c8e0914f0e7645ea00fc57d077217a42f5802507e61a94708841b1b62006c0348d551702007c256852709a6207405d84dd0b1a520c1fb827504f239645dc8f811765001601d80950ad600142be807f02da22dc74b858f021e061407f407f811e3c34002808f1dce15f401d856b012a163c2ee807f1915023e0478185029d023e0478005007615ac2be858f0bba02547778eeb00fe31ca047c08f000a15f401d93cd046215ac2c784eb029e39543dd83d50d8a11942338286829f001401d856b0afa163c08780ff8bd60094002857d007615ac04a85230a3e14741fb92d708a234e2047c005007615ac2be858f0bba02547038e1500fe06ca002c0051bfe001404a8eb1011e001475d803b0ad603fc9ec8eb481ff001475d8eb1012a1004747803b0ad634543bf87af029e03fc6e98e6b091a1662087c185007617ec23a84a91ac22f4422d801d021e4f2c30b83cc82df23444f5416d812a3b9c2008e9c811f100c75f406d80da0074025818f032e21f2002c00502de3a7404a81b907ee0014047878d0f363c3465a8ed0811f00141e8808f02d906e60028ee6835b00d411b8206800b00ec22481ad02de001404a803b1d320f446bf95bf1dfa38a4047878d0f3632d41fb8ecc83670fdc70241ad807600142248ee282df001401d856f012a338c200847d1dc5001604a800502de1004773416f812a00140268ea900750016002803b1d3a06b46e8848d02dd06b60d68005191e1ec4369808f1c4a00ec2b58b771cfa0b646fe41ad88ca05ba0c2c403012905be00284c51d39001604a800508ce05bc77384031e0d05be002846708d60f440c2809502de2e6c0d64185812a35f42018d8682df375c2018de0800b00143bf86cf0f5e0f440478c8f0309001628f852102de110c22080050a720ec20d6cae9007505be3d886d307a2023c0b7818582da023c01d81852b7e3b146e2418587a20f046b5416f8f621b4c04783d1007605bc6b8856b16ee35d416c8d6e82df01043d886d3011e1b443fe8e3082db360c3688e2a829f11ac6474095807605b40b781ad08ca54bc0a78095075e10320a7c16f0a3e14740d6816d173e053c08e8b0a829f06b40b7851f0a3a053c1fa818502da148c69c843708ca00ec6f0882b075506b628f851d02de05b45cf85231a7206140a7809507b61a340d681b90d02351c21b8a5d1ab6208c1ea81b3038e06046e141b3812a05bc28f851d029e148c69c8a5d035a06e43468681086e356c41183d5030a06cc6e141c7829e147c28e852302de34e420d809507ea147c28e85211aa600eca278cd91d7e0f446c3959b1aba2c2c1908e888367147c28e816d02de2e7c1ed81811a8e02541d786870d0221d40d98d5f275a1fca0d9c51f0a3a05bc2918d39029e0f6c04a803d0d1a06b40dc8681086e29746ad88230bc60f543cc8e0482df05bc2868507038d05be12c85dd02da06140a7809507b6148c28f85210a3a10dc5c4816f057a06cc9ab881b0efe14fc3d784411bb2060477c41b3857a148c28e816d04b2053c21b8b8902de17740c280950d0e06cc0d68681069634f4a0784ff08d63be21a5d4830076197c2dc91ab0fca049c6e587af01fe376215ec2590a46053c21b851d179200ec61a844b057a34f436288ec857b148c28e816d17121a1c0d981ad0d024c5212cc14f012a0ebc21c83e5081905be0c283db1bca060478c416d829e00ec0b685190a2a1aa20b6c095075e103428f814f02de14741f28a5d086e356c0bd83db012a00f4346868b0d0e06cc34082bd02da33dc6ae86350ffe20143b287f506962f4c3a2859f04b10af628f814f02de147452e84371ab606140d381f11616348444f8d5c838f053c354803a82df071c28f851d0a4634e40b78185029e1a2c0d683f5034e2be40f88d091a760ccc73341c78a3e14742918d39012a0ebc287840c830b071c04a83af081a0af4286803b030a1aa40a74185838e061401d42bd8a3e14742908d5300764d540e383db07824bac7688ef512520af21e0cec500750af673783df258a03fa0e3c1c70a3a148c15e8cd30a46147457c81150a3a148c69d81ad0d021ba215ec47b00760af476293e8857b11ec0e382bd122d071e23d814f0076147c28e841b038e0f949aa94f119b1071e01d81c707ca4d520e3c14f08360f0423d8115038e115426241c78a3e06b4340851d096212cc34d81c709ca123a22ac3c1022a053c01d851f035a1a0428e8481091a11ec9758455083612c4259869b038e139466c848f9aba1ba45854455829e10e422a847b9a0a341a22ac0250076123424083c1029e148c28f851d086e34e41f6856b08aa15f449a43c187ea053a15ec14f07ea0af40b3803a857b00ecaa189290a3e148428e84810579059e2fe94a4829f059c01d814f1bba375a15ec48d25d6520c6a94167812a0ebc207414f87b6025401e851f0a3a)))) (q (q (ReplayFast.packedGroup 6 0xd342b7820305310b8e0b385fd059a0d342b78203112e0a6612b83f311bd059e2fe856f0ce619b41018167112e176c44282c70b29059e33b814f0bfa102c0b383652d1e037c14c8001064204dc3a8847d07250a6633b85fd059a0d941b0834d0ade19cc336820304ae137c5a4830109120ed414c8f792389059e339866d0bb617f42b7814f0cee080c2b0816707de102a0b3c2030bfa19b42b7834d02ce15841f783670b59059e4d68560829f053c1a682e302ce19cc33685fd0406183444b85db058617b2171c56b05c616621c9d6b720bd0b8e306822b8ce619b430e414f85c6037c2fe82cf029e0fdc2008acb0bfa0b2c339866d072608ac33e85e92e010e4e339866d0bfa080c2e985d70ad61582115c5fd059e287400e822b00b610fa115c55704550b8e06f85fd059e2b2c1b582cb02860074b478673074a4b5c1718392874b037c2fe82cf029e0fdc56582770596080c2b588df04ae0d9e2e88438829f037c2fe82cf15960dac13b82cb02860074b47820306ce15bc1fd88df04ae17440a7839383e619ea1b3c5fd059e008c00a867723560b2c339866d080e2a2c1b382570cfa0c04317932b04a215ac42c43678bfa0b3c33b84072356008c101959d0ad617421a5c5d107ce137a190c5fd0406209cace856f0ba10bc66268c512a3631520fdc025112d053e13d83a91135037e0fd836d06de02342c2836d01be07ec1a0836f029e00041548c5d110a15ac2448b6a829f0db40fd8341011a0dbc191814e85db464c86782d720cd0af6261863104ad0016002933081cb001407242b7800a1f7a143c0050db9096600287dc84af19cc336852683f7070c0d3836d10c60dbc4a081fb07261de43eb88730fc61ddc63d41fb9282218c6288c53094e31520e1c36d06de25040d38eed0386071e62881b1154d070e1b781a706da3bb44a096d717ad069e06f81a70c1618341b6886306de00942c586970c3625040e18e672c59070e6288adb18a906e64a08d24834f069c06f888115ca037a0d3c1a7037217a421c41b9837214641b3836f02f6000432f81c2837314642bc80df0ad61a7434a86a3037213b430e41b98a32069c2bc80df0ad61a543518025018206e40e3840709a656746948560838f15ac67141b991da10e20d3c0df0ad633fa07fc5af186503e607c8909218503e6021803f20b5037e1b7851901be03e41b680ff1ef22cf20d2c64b12b106160cc81911286564c47340ff81fe009454440f98a3255e428c80ff030a03e42ad930a830b146406f80ff270e51da07cc0df06de14641b68367159a095c07c8439233a2a44b2982ad15a103e69de8d4f0d3215b456f40df830a0dbc0d280df01fe0db428c957901f207048bb829681f3069c8bb80f8830b14640dc818506de0d9c0d2836d1ef2197c0bd81c388164d9c0e141b986da0cf40c2836f1ef20d9c06f870125a60be417b91d7030a037c26282ed08721bf426183b30786163a0c2c18501fe00945e3886b1511069606f80ff06da06e41b78367034a55e40e392d303f6096456c86c108022eb212ccf79093e0ecc1258d3104ae142a0fdc367038e4b4c06f81fb05da13148eb41fb8802472a0e3c0df0e02071c1b781b901be0db47bc80e108724c120e3c36f0372037c07f836d03260cf417b842b0e0106e607f8025034a2a220c2c519270d037e06f83670a320dbc0cf80ff06da061420693672af200941258a8905263de41d341858a320db406f836f06ce03fcabc802504962a242b682571a62142c7bc91d681bf52dc28c836d067a06440cc836715ce067c012840d030a06e4008801b0d3e1bcc44e8d431602037c2888c78837314640cf840f081a0db419e81b38d4a20420c2c94312f905b672c8f84829f39647be40ff829e0dbc1b680ff18ba0cbc8d340ff86de0db4197836d06de03fc0cf836703464e1c33c816d2af202344cf8185296e469ca70840d277a036466b4185a59253848d3416d834606649b38a45174e14a400d936b133e5484206414f86da0d02087c70105ea03d207fc10f06de03fc1b68b6f0247282c1538bc0821f0dbc1b6836718a2280461f810f056e4b4c2888c4f263e1dac3eb8e6d18a9043e1b6836f065e0d0458d40ff86da0d0407a409595a6263c178408fa4962ebc38a909c80630fb4459401f8d7626d40f4813b0642188c00f80310fa6023c508836d0842046c96d408fa5d210841af816513fd00c635d80bc803f280435d80bd0fa621ca005c1fd079100267d08fbf08da3d32001c5eb003e00242ce8031000643ec8d885dd072244047d14003803e0024018859d0afa17a42f585dd00064b5cae88d552c62128c254881d00a643dc264808f00161f942db85b90e7a197c3d1408fa07e3b1457640538b3a159c1c885b71f3e1f943f684c90b75000e2ce80530fca1fb43c4872b2186159c2be808f235a1324a9b8bd50822000cae89631103a081a047c419298644dc0d68f7e80a71774a5990c2806315f42f485eb004a17742b694b7080236349dc823125ae4da46aa96311702004400d84a3095212b475492b70a4e152c232943d00a6025407f808f012e167401886e522e21e241f191872b7630b413e9156806300c43b0915e806300c4a5787610302418207fd02b09923ff47f68ff104fa1b6a04ac0951e623cbc4f78a3f1e7102567de808f8b3a132429b800b25ed) (q (ReplayFast.packedGroup 6 0x1032066cccf2ade4bd411340c18366103204fc06f04f21314752806f296e16342c58487091a10342078c5926fa17ac2e1855d098501be066809f0b1a2ddc126823108ca01bc0d281fd043a56446d880c0843b283c4da8465046234b20fec2310bba072cb188d1f12724fc454341a580de16341268b77013e162c118802528b6339c2488a89034a059c2288919018a10dcb1881fd05c623e44a041fd94122a44501925d25d60eec50341a5809e08241f983992b2226d45078a0b2b82352c0f489fd0432087c97581a513f6281c1f4825b140501be2c6824d16ee027c232858b046209e40379471043a0b0c36488f92b7a0dac1ae8dcf037a06fc14588870fb20e1c2d5890103fa59b21c3c465004a17740e58479092203141c39271205a44a494988d723a50e1e541832d12550b8e34788a4858716341268b77013e01bca38821d08ca08c4ac095910182516c24883f3129a031679d8fad1ec23f040c38fbe80df09e416180c500de2b3410ed22f234240247c990eb2422235c1e89219243a0fcc90340c5858623e4ade835d037e07046e78255094a08746b2406f804a51c4b18806f0b9a0b0ca6380c504c20974459838685874bac38492f483fb0fcc060d63307aa22e204fc0c104aa027a0e5c76d2d1258cc1ea8fa1093a48e204fc09f28e203042c68b77049a072c0fe827187ee0fecb8241fd8c4a08c42ee81fd04ee089c0e095bd159a48bc7c990eb11820e720fec04b004a18940d2827711bd072e01180c12dcd027e025858d16ee162c012809f037e07040e581fd01460294113833127d24bac97a893f0ebe17342f588ca83fb012c012802d020e07f44a282e3086e342a0e5c0c100961634012801b00de54ac31f839907ee09dc198409f809616345bb858b0396012c01286f304e2027c05180a10296089a138c6f3111a192c01681d925ea041c2f880e103f903060cb818f0de60094060812b019b293c126858b046200942ee83931d4a0e942f584372c62033412f859b00760ef2066c3a5058609c41268a4f07263a942f58893086e58c4b19858d0b1608c401283f708a203341e495672b5e028c060822f0782237c12b8a888793162c2c6802507ee11442f5823101960f044428a8887831aa41d58af707aa491a161c3a5086e58c41268a4f07263a942c5802505860f04066c01b003a01ac033955b01990f0602593e9045e56bc418802c874b093452783931d4a00941cc970528e258c403782c3196e012c4a2810700590e4e8e291730ed90b0e527824d05864714b8284090f7658c436283e5081e068c28d42c3849a16342c58231004a17742f585e9086e58c4b4496330ace3cd410387250fce16dc2cd84b70ac109c62f592d72c62100c2f48a4f0b1a093411880250bba12ec12f83bd0b3619ac307425f842e5a247179632830706440cc81830de61ab412f84f7045d060e0c881990de6361207ccec50496162c1cc89a9046200942ee891d067a1b249f885ed1ac64d4426284650912101c3dd80f910722584176855107aa42da063c39901fe016c2c5856b26a226a42078407018e168478240c7814a4d441cc80250ac217ec0c180c704e1060e1bc83710d8a520c54540ff8726162c26280250ad603fc1d2827707821b1430588a30586060a1e1cd2b0542299a1e0c56b098a11d41d286110bee293461943a5898a1214a4c840d0726131424280ff293209e42c5856b26fa182c1d243a9886e103a15ec5f326f903feadf959b108e03fc43d82bc874b2a5420740ff808a4bbcb2087c501fd0af61c9858b046213142468475090a1194adf959b293201cc0128d251a3a3a94206840f0bd610dc01d88390b360fac97184cb11f2108444587710cbe22ec15e4393a932566c2b58b6a86cf220433b8231004a15ac75288970bd217346b190c12346467c2fe918b06ce2c642099197014a3454233959d0fee1dfa1b3d0c10ace468c2078ff32b8a52dc1db872920b20b9437688128697220430943218bd62212187cbbb29ad08f611e82a715e90be69b483d285a3008c160827484070be41808250826f10846188c631896319418784f12c09042611585fd026e52c41b081090c2a0cf4b854109826e08ac33b8109093104de2b58109026e095c33b822b0bfa185492a836105a2119417c8203046234da101c22b0bfa1854168813704ae0be43d24137869619cc33685fd040604dc44b861c826f04240a7822b0bfa5a3c33b860d08be04dc1b385fd059e008c190840c86cf0d941a680010686117c8e98d690e710b4611583652a860b421a5c22b25d618c412b82031ac50af6210877107aa2d149054299895a1602115c22b0c1a1312115c2030bfa19b43398677029e0424206822b0696103c14c889708710a6615e822b8212053c33b840d0bfa19cc33682030cbe24a4a5882cd13020d84011882704ae08ac1f38d8084571034011801d081e1c6c1f8859b0a9a0cf45cd8acd0872016c79585dd045a438c47182311481059e875922d245e40240c39218821308ac2fe81090ade19cc3368203112e095c165862f0602080c44b867d059e16545cd82508213059c00a943502ce0b0411585fd0ade080c44b82570222042400e834d0ce619b424485db0076244414c88f6845715bc11542e391660a661f381fc82cf0b8c2fe856f04060a642e8843902cd0a660b385fd059a) (ReplayFast.packedGroup 6 0x177414585eb0bd2100410f9035148e4082145c4892512122413382310bba0a2c52391c285170e442ce926c84cf52dc03082310bba160c13383fb1f92024c7b38fb10ace10f4b4042678b0601847e480610b063d041188f67030e3ee41f98fb0839b073437294c08403160c1d28a8500c2080413384eb004a2a242c6858b1f0a0a2c3dd82c50d922612162c20104ce00942758a89074a102c16283310b16163417186b1075e0e1a1d2c3310b161634100802509d62a2413382e30d620ebc1f9843708a20e1e1eb828102aa1e5c3ca877b0faa20141c38c6110e620ec51583931676130a1c9c30d10c65c721c3c36911f20c3419b95e113f90cc601284eb1512099c1d78a6f14d21aec1eb87950faa595c4e4431f85020552171c4eb004a236c53389e309de298432995aa85870b142054267840213aca5b858d0b1608c401285dd04ce1314232848915120b0c14582e30f760fcc049831f1fce1274810431f90261b9437687292d7a449c88b80fd03990b8e2628489296e08c40498ffd0bc24342161c02509d613142448a89040216342c5828b0bd613141da8489040213aca5b840b05860b161f481da858717ac36486950d221a4c01284eb151216342c582c3058a1c7c14081552b421362162c01b003a087413c838301fd0b0e36486910d2601842c6858b26d22e04b18801b01fe094413c830d1416582450042678402099a136c65910de196c27384ab082d099e13382c3091222dc1368ffa858713ac2c6858b004a2a2481a828b89d600941fd84510502055406586028503268453184f114d1099ea5b858d0b1608c42ee80af04ce0a048ed828b012603f40c080b90dca1b9c0e6874b05660ad4161827b0716087413c8363299a49e2161c9e31f4a277a145c46901250a06a5b848904da419c0c084690c26037c4ec426d9d4a0d2a133d4b7224a4264948848905ae4c5c4d491f6843f00942ee80e923b638bc2cd821f0e01097e43490d084b73f8c07490cc844f170c4bf41db83b6080623984c483b74b5436480610b1a162c10081db04f20874113824b067a009448e84c50986210c1da83c507ce0b14016422792820b9210eca0f14023e945054201a5aa1b1448f41dba96e16340ed8d4f16ee213a0edc58d0b162a141cc80ff1086131207fc8dd26fa16ac4ab860881df52dc697406197360184032c04712fa250c096406180c203fc127884e80c3130c2f585e91736093412780d50f7e018407f806504da0eb40774065898a1194126824f01aa01842f485eb1b1a03fc11881db159a019469241db9736035447c887b043901862f485eb1b1a03fc126824f0b1a162c11892ef1736018413c84c50986119406a8227086e080467d80ef14f2179c2cd81db04b634920edc5dd015a36e47f3881b226503be5668b1a80c3130c6198061004a03fc2018a890bd22e6c0228383197217ac6c6824d049e16342c586270ac2032c5cd80d50f7e30cc51c805f00c202bc9778073004a131444a849f07da152c21d817903b2076c58d88e12cda034407786f10dee1f043ea825f04ce195c736892a84cf14b4663832d099e357212fca830a5a242a12dc2791d4a2e6c26180d5044e2c6c0238f370706248c206422791421902032c24f0bd603fc1268ea500ca23e45cd84c301aa087667987bf163501961278d8d0bd603fc1268ea50b1a162c032821c843f170c2b0421d80e64bbc5cd84c50986035426582931a9e4ae4455820103920704a10887503790196039897d00ca20cc2628769099502b616c8092801302b400441b98b3653aa004c09f2c6217ac7528029049a162c11880250bba0fdcb4496330396023c00480eb8076166c1c840ad8806027e04f96310bd63a94014858d049a162c11880250bba097c2cd85610076170c3be409fac6217ac752858d16ee09342c58231004a1774056840d01d600ec2cd84d30b5609e4482887b013d03ae05696310bd600a42c68b77049a162c75280eb004a130c44a854b041d03ae2068ea5098603ac100827881d721ec58340ad8052093402896310bd63a942c68b770b1600940dc84c509860c7c1fa88750a2a03ac34d966f00d602b40a28bab037903ae262851507ea21d4232963109860c7c75285eb037200a42c68b77049a0094293862d066203ac0dec87b05022c6a075c59b04621774130826701d6027cb3692410d5621a209bc1372c46367a0dcc48511021dd20d2c0e90eb1033688490fd07a23d9204fc84b11c638bc87140798bd21234190402980521ed403784c5005201bca5b858d16ee09342c58025090e123454484c3091a11dc243809f081a01e42078db1160d01e6243847708ca045420680250bba103c21b8db11676588c6938ba3152223e4ade8421037e13f4b0a8bb114ee01e467e409f88ca08c40128b93013e23e4ade888b037a266204fc465046206e2014c06f296e16345bb858b046200940d28f37098a130c2328477091a2a240668029013e3492014c4650462032c0f980a101863494752802903fb095411740298196012c10d880d0c9609dc0148374834b01bca5b858d16ee162c0128f37098a130c23b848d151203340d280cb03e62b34050c04b043e052c97a80a10c950696261802504f2060c566898d25e9033601286c911f256f41ae81bf0382373c12a80cd04f20a2c3ec888725ea08bc1308bb11b62))) (q (ReplayFast.packedGroup 6 0x22e1ba88a106f1016602c8061800601bc12883a728b6475a02cc0030b1a093c86591a105a6475c8c88053821255aa014cfe11fd640bc79d901d0ace015418e40098012000e118800301d600a40458053004a016405183d508ca02546b1834a80b3018400180c700b60164075840f0752027a051c08b018e014c2c680a2818f1314029824b0052000c04580590abe03ac2c58231004a1774232847507aa103c1d4840d0bd617a454a88390076037c13c859b084253ac678912e80b3014c02c8a9501f2033202cc0cd0052016402180c700a6162c01285dd0cbe1b1407c85e911da00ec232859b1029033601480590086031c029858b0462033416c812501fe0d9a092c08b00a6163409240cd80b2014c0148231019a344c30940cd8052016402180c70116014c2c58231029e033475280ff0695033682c82d320ad0166063808b00a600a4030858d0b1600942ee8a5700b2028c752834b08ca0334029858d01160164092ca952ad61502066c1b90bc9028e860903705aa033485f405980a601641a585e901f1016603081250052022c52b903700a6016485f80c70aca03ac866846d07621dfc3d784752192551486283f70145049603080290116295c06380530b1600942ee8ea506961194a75859b0bca05c2063c19b0116014c014858d0462031c68981248337022c029834b0c263a940a782ec824b43bc82282d521ba0336115956a818f022c0298029046201641768ea5069611941ea80f90006014c030858b152a037c092827710a60332051c0f900a5022e762805380a644cc2ee80030052014c86880a31d4a1cf407580c7006e066c3c087e7130e445c885808b223d066e1d8846515da12f488540c780c2014c7b340a380c200a402983d11ecd022e2c6858b004a17ac21b83c7121e2b5203cc71507a9014e0ed80298052000c02990fd00f2016444c4079800600a49284053800600a47629250805303ac00180610462177410f80790e7a022c014805b098a11dc87f924f1f4e452c0298035073a01540d6923d0a7a167c390875b22ea1cb413d8ff90b461052045c00300f20094075821f1d4a16342c5808b014617ac06385610b52225429340c790161312051c08b000601e40758407081e09dc9b3834d1b71022e001823100c201e439e85dd01164bfc8ba408b8fda1cac05190fe80f3087c75280eb000601842c58231004a022c207840d0bd601e401d8f2b0b5609e41a58f0501be03fc40784208117087c04581250c26123406341259d4a162c01286c511461eec6b3803a818f000c2ee82310b1a018404580c72ad6434c81d800305aa2a5407c90e0818f159c05187250fce4bfc2dc90510cbe55ac16b91648147081cb4080351e8d022e051821f1d4a03ac00180610b1a162c11880250bba55bc13b808b0cbe1b1406f814f0b721eec01d8acb024a1f941fb87af018e166c52090f7207e43ec869954521e5031e23a826c8117087c7528f050c2616344b182772ade028c07580030b1600942b0803b2aca022c2f58379080e031c9f3819b105a0864144835315dd087e00180610b1a162c11885dd21863dfc2b38035043e46d41ce82070b3e456cab790c30ace00942ee87250fce096c2d9865f2ad6258212dc59b0ac217f44b0421f8006430c0308f7f01d6162c11880250bba103c1ce85eb0bd2166c01d91b4840317fc4c24171849603ac001858d004a184404588eb09ee0cf207fc0250bba197c2f2859b14810166115805881d7000c03082310bba1314243848501d603fc0b8873d08060fd479582070e521c9437687e71f4e22248d99017247603a441741db898a119411883d482e303fc262848508ca000c11880430e7a52fa07fc4c5090a434407583f501d6000c26284850e7a121c23280610bba100c79580ff07621e1c37781711fca4454a7e8f6482e33caca87911681ff3d6c87e90f3191a3f62075c003098a121407590ff01d61314243800300c203fc08ec0350ea503fe0758003098a121439e8471090e119411885dd040e1c8439287af0fce4944049924501fa130c2519199088903ae262846504620f542c580eb00062a141cc84c5090a1cf4238848708ca01842c682310bba05c488e950f221a154408e83fd217209ec05580fe823b0ec41fe87871fba1d3c15940eb898a12148e540038b1a000c21b80eb080a120c4d381da81d703ac1fd88b704020184171929881d7000c21b82c280070804a5b83af00c216342c58231004a17741458267023a17ac2f4840107e6000c10f8f2b01d63d8c79e88291f5d03ae07590651fa6423c46b904281d7162c11885dd01d60e8c2ce8331073a14ec12d8fe32246441ca7c809701fa015ca8e40eb804a177493b911301d64702198c59d26020e743f5825b2bd23f8a08ec26705160804030811d116e0fec171cfc723b2177489883910b3a49da08ec267040201847da80610402099c14594b7023a4da40088ea9250d04767958b43081608c42ee91c7204a425488d92570ace0e44b5e80571c425a34390872923021ebc37186ed2a6202ac04184d5023a111c2da927c858b163401288f50d8a52ea145c201098a1224241929884cf120c262421f88e6553c1364201898a099c100806109120a2c10f82c50802097a162c06104021224145821f223d0a2e1fd83f31435087e2448267040252dc2c6858b0462) (q (ReplayFast.packedGroup 6 0xef2030c5dd019e031c05190f92c663f8401e855114e6237485d405780060024037825111f233ca022c0590011009e00487b5004e1b24004800300b21eec1fb8401009617741188369026204b42328b9b018d009e0048059004e032c004804517365b9a022c0270196030c004804b000601bc2c5802504620944022846500ae10041cc833d2aaa2c0202bc1f300961774063827108521522022d55d0011009e004858d0b16000c01285dd04620eb40308ea5004e293c02280c71206070c0c781a109ce101c1c68321252644a407f8fbe808b012c01280a504e218940368429032e05ac1e64027804a17742328027018e029413886690c49009e2ee8401092a0fec941911901fe3eca004c0f9004e01141da80090f761b14752858d0b16000c012823100ae03ac08480cd2b1e2e6c6748b96819b015c00180f90462162c2c68ea5004e00243dd86c5008a03ac1cc83b5021203341fc928100ae045c2b3858d0b1603e411880031d4a009c00487bb0d8a01140758109150a2694140968d058e40c208bc00300124a0a084c0871e564a0c043958f004a17742b382070e4a1f9c98085b70b36158493485dd0ace081c392874d056609ec3f392ff0e521bb41fc92810212204cb4690530502567ca664109a0623fbc23e87e081d70ed41cc85dd07f6033404392830ace49a4980859d0fda0e7439596811e990336012873503aa18a406d40578006002488c40458012009c232858d0b16000c1188045019e446423280250bba0f548098e2f0b361584410899c808b03e400487bb0d8a009c2c68003046211942ee804507fa5ab2022c0c701d6045cacd908105b2347a004c02708ca03e4752858d0b16000c01285dd046217ac21b80450caa00242b0859b00ae016cae8817102120fdc0668d1e82131034084937d217644148588ced1fc105c6232823107ea100c084811781d643e2084c3d5249238bc7e782d92005015e127858d0b16009407c8ea50bd6000c01380450caa15842cd84650bba08c402b83f71e56033c05194eb21f1015e0228003004e093c07c84650bba08c4063404587fe000c013804509360fcc21b8057021224fc9f487ab0ef9042602b858d0b16009407c8ea50bd60ffc0018027008a126c2ff85610b360fcc6c684010bba08c419b80c5021203a410e82790e121df2084d02f073a3f8202bc3ff008a000c013899709350116013847d0bd60fcc1ff8d8d0802162c07c8ea5004a00ec7958f050b1603e475280250076166c00185dd0462197c0848318804f03e4752858d0b16000c0128231004e17ac02b88a30a4e01141ff834b1511011602b834b0089033e89583d5249101162f585dd008a058c067876f01ee04443be40578bd600942ee86a9008a045c02b873d01ee17fc2b0859b252e16dc3f6872b02e204fc8964171a0265af487c40578bba011421b8056822f17740228437019e015e6c683ff07e64adc0628011079644b407f902f213e49cc93080e900ae045a07fc39d0b3a49d2067c5eb014644b2022cce308060fdc04780eb2495009e07c8ea50b16000c1cc8045004e07540bc8170804f08c4001858b01f23a941cc87bb0d8a0114013858d19c6033c0be83fd07ca0a1407f417d82fa2812067c58d004e338c057804501f21eec36486c507323a942c580030462033c0be8c4b1556319463483332d3105f606580c902fa0ff41f283ab248e0f5489440cf8b1a009c671804501f21eec36283991d4a162c001819b019e03240be83fd07ca0eac07f417d804a1cd420381d502e2115c06d40cf8336009c057804501f21eec36486c51d4a05f4067419b804e02bc02280f90f761b243628a851d4a032ca15838d019f03fc1fe87350862033c17796490472592a07fc58d004e338c07c83991d4a000c84e9247011e11ac162928a804f011407c87bb0d921b142c6800301fe424cac78073076e4bbc1268409081e353c1ec83e507ce146cb749649237a248491f802708d6133207fc04501f21eec3628ea50b1a000c0cd84090e6a0edc07f419b84620f9414292832232408c940856719c2146a07fc00301f23a941cc819b0b1a162c2ee8231039e12d416280ff2d921df20cdc04501f21eec362858d0b16000c0ea83e5050a066cb8283f92501066e11883cd0022007495b845d0371011607c819b07323a9402282c508be000c3be404583b603e411880030b16066c1e3808722324a0c2b385dd008a3cac10387250fce4c0493483f90b1a4adc00985b70b360fc43dd86c90d8a2a144c241db8b16066c1e380032e0a162c0cd83c7008a103c204800304622e6c21781b9a232424c91f927b08d60f52022c0f90f761b242c68003167e4bbcacd824d008a0e844a7419b81f20e64752858b00065b340bcc2c5250903fe2cd80fe82e35b3425a81cf1a15053e0f9812582f2076207fd283223238bc81140f98006475c2ee800323aa08c42c5858d01f203fc8658ff7004a38bc2cd89890ac103fe6718401080a2a141cc84ed23ae55ac3dc40f98006418c8ea91af219615a400185dd04625a041ea872508ca475c3f394ff0c25033606680eb87aa44448958a53208103361bf90f8818f233c1ea9239249212747d040a3804a17741ea9013249238bc2cd803b2495027e309873d022a05ec04a924b20624a5c89686a1127a462446e9274812b09e41b181a31fb5) (ReplayFast.packedGroup 6 0x24c45b9078822f163c00185948217346415d41098afa03c207fc231011103e6838824107aa41e41e890730afa038c078cd3f00064f32071c465097a367a069c5670359030600185f4813304c40494009ac720022015c35f084100260048bc3151a00ac21080cf178a06c45e0402b80122a3408d89e717822f144c1964c801300242cb80f10d920d7c046800106c200ac19f815f16fa26bc3d18255037900ae078808d0d920004015839b133e06fc45a89050a4d00ae07886c900020d843d1835f119a17b40468e5924823f0c3da8255296e4d0c0604009804a0024210859701e21b2400088f9067e037c067838b00562ad44da95e7156e2ac497e810b03da546c07c8aeb155a4da477094f10a4e038c225934d272500ae07886c9000223e419f80df0bda2a5404680cf03e200ac5078c4718fa321414e807b1032352cae98c2918d231c447e8ee10a4e038c13782f52592229c920402b819e00ac0d88a0a805703c4364800101be17b454a808d053a01ec01584c31f8500ae07886c911f20cfc04680cf03e20004770814b0a4e09bc0d888f901be000463f8c250d624bf407192c910920bd406c8c6502564902004c0090b2e02bc04c80f11cb200ac36480af25ae042462d80d301fd042607f81b501a6317c19a942281ff25cc37a8295084d026655a89b52bce077c55886bb01f22aa406994730faa3964391400980122ad44da8aa51562579c35d80f9155251cc3e987cf0f261f0455889b5156a39643a0809927860ee45518aad27d253c4b38843b155e13c426740f9863600ee1dc8740801303e400493f101e100ae50789ff14160cd401d4009804a03e40158335001227fc505803b8d76058407886c900022ce408d967d14225b8450284f11412047c32785f50bd9002603d800901e21b240468b9d0212130c77084c5053a000407f85130b4e00ec5d088f3184a13c4611403b898a2e7419f808d000215fcb1882f500761da49204109800205742bf803b1f8503fe0bd8376801302340af899f2c62130c046815f0002083c46389af173a0022015c0f10daa02343648001141e311c63e8c5f053a01ec0698c290056057c1cd899f03824efc9b389830236158c7a28f37081900ae0b0837d061a03fc09d813d187631c43188b3902ae321437f85a70e1600ac63b40f9956628349d8833500f603e207fc2872a9903e60d58c7a81e3042415494e100022e7407885630ada2e8455c859481e3000401294e1055203c40848c5d173a03e401d85f50afe19445d040f98212317406f8a7f173a03e418b82a90212037c2108c5d29c2000427581630a2622f408b8b7d1742172430d884501fe18aa08bce8701f2042406f801d08c20cec961813681f303e408481170247144c26240f9821203e4000802518ba53845ce82250076037c53f4117811a03e40008025055203c40848c5d29c24ca41128b9d0076158c21b9369077903e65ce82a929c2042406f842118ba00940008ba10ca2172426f861b0c620cbc9eb80f9117a211407fc24901fd04261978109176e58240914109865e03fc08481c7054e06244da41098a6a315a07fca0f054e315207ccbb713ce2f145e08bbd03d6546a078c08d1cb20cbc1a08f9081d703ac0568f9881d73d64a268f4281c70a349714027887258c401340cf80060c3447c8322819b000c2b68b4a818f0774196921e818b000c5a340bb81e21c444f9409f88be035498c408382620142037c0e90ecd01b6698954080c31c3462882a31849016658b8a71024e2a5a02bca552879011624b85ff08c500a6001808c804f577c02d4009921a09ca001c029004e000c004806f0b1608c402280571282016412783a71d4a01b4232821d2b1e17ac030406d800600240148027008a015c037894100b20e9c752824f046204c41a581c3013e29cc1de40598462094459a8d1e803f007c4fe4057804e09e402280090b1a162c02c8ea500ae069c36281311b9e4b5c43a8513057a335a02bc00900b23a940138279008a00a4001806f0b1a162c0128057012a068c1c28d4f04c2103c2068c590ac217ac05d820080af002402c802704f20114014800300de16342c580250bba08c40e2813104aa022c1ba856108ca25f4acf80c704a2316419e83f51c822da2022c029004e00240128a4f092212540278a8900b23a94022827900ae0e0c12e812906e9015e013804504f200940048a4f09221254544858d009e11fc014858b00ae07cc0e282552aaa15242b080e31a1e4b5a02bc027008a00240278c1f04f216340018a4f00b200942488495151200a4037858b046205ec1b18199299a18cc21b8d8d0a020944062914d061a306c81885dd01d202e437386e10e96020c15a82b32c120f0c0c48a68808b00240018059009e009c014821d008a1a4c2f5958f1736566c4be872f030a04b2022c009149e124424a80030052009c10e805904624b5c3dd808707e620d40624029804e000c004806f0b1a162c01282310d924fc402287bb00ae093c19b806d149e0ed4248849507e60aec0628c1b005240c40748a9080530da413c835d04aa04b41ca83cb0a52038c13d8029014703a44dc406d80ae093c36480451d4a4fc401380090b16000c118806d06d204c412a84650796028cb19406d80ae093c36480451d4a4fc40018027001201bc2c5823100c21194a6c834b0796))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc39287e71a3e1194917819724324b3432f86a92461065e988818f1f2606ac87581a7240e04fc390872d032e347c23283f707ea245449694bb246106b60c7808d1f2506ae118823500524e2a0d3c18f1f26487409b82312ac208d20cdc17b274d065e8a1818f1f2609ec6a795072bbe48420c7d0eb031e481c917921d033601cc11f813f0e4a1f9c39087891a3e0fdc201819707a24864916825124221674966963109e610441ee418f831e066e039819b032e08c409b921c834315f408b419ba45e468490390eb201201cc46b83d12432065c90e921117521a920cbd21d033648bc1f992191f26065c80491a111ae43aa0cdd31103ed065e98881f7031f100490e41858006060e07e93f682d305d4019c1690066488a0b4d0f1003a2df4118816907aa48320bcc56d022d05a6232972102ea11940138015256e05a20bac57f01e105a63d381111635050e2bf8116810f164c21c405980b2050c17f857f037e073c08682cd0a8e021a0a1c14300ba01620a1c5bd00b209347cc8b1b020215fc91895212c8648341e89216817f154c5bd82ad118901762bf856b010d01662de80590afe01ac11682ff2b6a2c6a02cc05d00b216f40b490f080bb01642de805d02f243c202ec57f00d608b417f93f70b7a2c6c4cd85cf19a9016602e857f00d608b417f81430b7a07fc046817502f2009c47282d700123e1c1208183017e01620c1c08d1f0e3ffc07489f1024226ca0bcc13101be184a0bac57f011a0174035822d05fe050c2de81cf037e469c58d8f99261e190c0988241009e05ec6a082bf2d1a403a02ec57f00d608b417f814327ee16f423295b5234e2c6c004805d241a122c2b6804f01fa5b744b8405d80ba15a4021857f271201ac1168143029616f40b491a7261e3e645c2872907a21e14a3895c3200905a603593f70b7a15fc246856b01fa164202ec57f00d608b40a193f70b7a4a7409893890b2e03f40bd8e7307aa1e1c64b86ef017201741724153832206640ec40b58086295a020c041007e58ba04bc54d0a8a045a02bd34f0bb500f655989b5154239345584039800615b49c981170bd605c46c694b707e60ffc200816902f2131413c83550ae2177423283b5091211cc02b934f0cbe037c1b58175007a42d48988bf900723d9c7fc87330e621bb43f385b9206a44548228181012e02d201cc2e1062a0cfc01c403d815a054c3a48f2b007a03a481a8a410b3a408201ecf411f922cac7d88181007905d60ba823304823dda0bad0b504763d9a02bc17302ea015a0bcc40102d215b42f485eb02e209e4a5b81791ed2004c0118ea9044e1c020bcc56d0bd217ac0b8800327264ee434d816b052d05a6a5b8003001215b42f485eb02e21a6c0bc8ea90306008c0b48700830715b40018179256e11cc5ce93b902fb00946b94179876a13120b8c5db022d002e211800a82d7073c37e41698a4e0d4430f4167803a4db20b0c38d071e3192043c0030b1d012601280491736021a07fd36302d1021e2b68089010e000c06d8d0081fb000c07e86c90bd60c8c90e40fd8006023400180ff01fa04a62b5945b03ed03f6001899f01fe03f498985cf0bba04a49718ea304f2158c025840307ee2c4411f810715ee072a094c00301fa4c4c09481c1039e038428b95bd0606016c0af92a7026f10041ff83f302cd04a600192b90ac61cf49c9899f01fe03f413b8129262104be0f98548825309ec2ee80cf06220c8c12a92f507162bcc5789633042e08fc4b540ff81fa1df4001808d01fe15ac00181f681ff03f498980030b9e0094044856d0802158c4cf8b9d1d0e165413c8297135615ec2ed825d039207041f995bd254e2c6c12b857507fe11f446940fd8006173c2e180fd01fe267c3df8015003a2df4066820b059503fe00185cf17ed03f6001808d0006173c0128b9d01fa0a5c02d81cf0ada28a207ec0030b9e4e4c2b182ff060215ac29388b5110e187c96980f7069208fc9888a5f152d017616f8003004a130c26280e325724efc9c9857f0ac601742b5840d18b256b40c181f481c70724540405d886e2e0402e936705be10340018b9d0ac62e8202ec02504d609a426184c50a2a3a143578c590dfa15b46c0403d8ace24f201cd0e9004e03f48768fd70ee2439401c81cc806700cc7cc9237004e0ffc91a8aff21e203fc01e4033a1e2009c01983ff246a10042b6900f03020fcc90d94c10dde1fb491b8aff030e4c0411884930fe100f61f9921b08023534807402780ba41dc01383ff20e1009e83e805d20ee009c2018fcc804f00f42b283af00ba41dc01385dd000617a42f5905907ea41d404b894b2602543c07487e50fd611947a287890dda28745ea94c1098e05ec32d952f1b3d009e0948f45075e017483b83d120e641e42be83f51a7e41d407193570efe1e241a38411004d04a6046824d2092416481c88770e421e2402e9077087210441fa834720e903e61ac827280bb41f402e8f4520b240e40948fcd20ee235c07c83f320e90176046812f20e641640948fcd20f641f481c856720ee08c412695c5030e4124390907500ba15dc39683f3042a545c838827b209e0f5403c88dd122a1194354412fa0fa40e40948fcd20f641dc0468e110462061c83a4129825241ec83e9059207241c4021907707ee41d42ce80f91e8a1b44824823307aa01e40978b448253) (ReplayFast.packedGroup 6 0x1746a780f880bb00bc041806d1ada0172036c01701b2012c017805d002a004c0088115024a01b49fb808300ba0454009804b01b200bc00b8015024a092c036ce4100d904964bf80b18aaa255a036c097016e01b2017c08300ba0cdc2cb808300ba0cdc1c580b101b2011c027804b005e005400985dd06d204c413c836b152a17a45ce873d0bce09ec0958a730ed20574092412b91fa0e5436482fd0512149c30084d710b904965bf96328163011c025808300ba03640278013002209e420787191e6e068c0588337072e179c9898596816309e409288a104ba02c45b4824b1c8102c60588b68824b1c64207837504ea067433786751151020e04180d9009600540928e8712fd04960418597024a017497a804f008e016ca3880830096004c5ce820d12b608aa092c05d024a29ac06c805d008e013c0088155025604c42608363041d05560c2805a82571da402e41258b2e020e023805d04a208642bf80d9009e012c00980f1012e255c97a9471027e130c441963280db2bec0a08d1b084a05445e786b129bd0176025804f0106036402e800304960494009833d06d201b40984125812e0364041804b00263432036c5a51a9e01b2043c88303a1020e02e8047000609442bf8231009e012c00b80f11a621864092812b0872055420683e5032e020c23280871a3a0afc14041978256012c0278155081a0044352966d008e0174128857f0096000c698861901e2013c44181a50a55055602e8047000604ac1fa843908220044128857f045e0364025827904ba005c0928375071634c430c804f01e21cf413d8231005e04c479b846502aa44ac0cb966d03a3097c2954197a1ca3f5c56e8f5882ab081c1ea87250e9a207c157412b8096011c02e82510afe013c20780031a621864078812a824b017400180d906d60492095cf3704664462043c21f1506055403e852b057d017606c80470096004402e833f048a09e41ae825306d60da41888949132625e458f85d516722f82036c43912b5017619c8011009e011c2cb8b7d00b5005e06c836900ba03641b4806d002e004c008812b01b2013c025955f012a103c624843880db0d0400b8013002204ac06f80d900da184c023804f160e2b0414194a3110501b61bd80d915ae2bcc12e806d25e90176027804b00ba068c207405d81b2013c0258095102e06640c881a3009e012c38e8087051210340ec8db100b9021e06c804b04f101760cc81910e3a037c06c8363039e021c1ba8199032207640d18017002600440958047009e012c00a82c911de016402e88830a56065c5fd8758839b0dec128814f8afe08ba092c12501be04c2092c0df0022011c128857f045e0364027804b002a004c56680f100b20d9413c828901f2049408f814e824b037c0f9946d024903e621c819c81b3002400181d11ef2011c07c821901b2094207cc1d10012000c77681cd03aa011c19e80f904a20824179426181b23de212dcc13047f056c0ea41d1847e0744023800904a2000c12d86c704322ff40ad803c84b700040e88009008e08fc128821900060e6c0df8c4103ea149c318803d065a0926261813683eb1a6c45a8887060d0746008800903a21b1c0fa8003002e004c1bb93ef0256184c11d41f58012000c1af887b1746076c0fa8cf483a300440238009047e09442bf822f00060004025801307364cf40e08421259209240e887a310f60afa124c361012e09ca11fc0090006071a11cca1104722ada11dc13106be0274621815b142208e66418c3d190900ae01589b4838f0024007c337061a003a00fcc41038e483c00f82a5154208d62ea8c188467220c911422b82622c1441b422594fe0de206dc02501b610e210fc1972469087602d857f01e23e6209fc4c3027d085650c947282b708742e0821d065a1ac40048a0b03ca01f45ca92e1186e31b4318814b02b6108410f9649184a08545ff421f8012082caf7415b941601f410e832d0d62046c0ad421d8012087410f822518761f34620422585c2076a015c9fd02ca368c01589fe843f08747764099ad6e026210eca0f043a10843328c7c843b283c004865f18fa352c9ef947318761f6c3bd93f918aa085619b88f8841700240018201861a002406c81f7866e003e0e381db03ea282c61b800f156107d600f95e50c4606c455141db941e31f461d8ab519f24f7a0e3cc7b03ae320206cceed17ba0c340e680d91826037c21081d502362dc4a3f87db14021dec1c940f9838e27f206cc65f0d960c340ed800900020cf421582191cd218c406c82930a4e16a407c41db97ba076c0f78a07055a31ba0edca0103da0bc20ead6171565074650789b5141a282c42689fc839b1af435c8c528397255407841c7985e0ab461c41c58c8e1c4c9cd410f821e44f20e1c009021106f621c83e90869036e06d81d082e705cc1df4109821247120dcc491292506b62b58b08821306e48e5848d0912417c08481ac8373472c0dc8ec520bd06e62b590c705ae16648c741ad8e6e431cacd82d9233906aeb5b87b6834f184c0494197910644c20c7c313199504de0c78f930da2487491790eb228604fc8d08235001204dc001920710ee1c843c484390822347c0cb922d125a11b4918802726aa131c1f28cab2431065e90e840307ea40241a39218827f48740c78f93035a093487581a7240e4c440c78f930356)) (q (ReplayFast.packedGroup 6 0x30400986c5272615b42f680030f5a24ea062c0cf00b103060098ceb01821a74362960d02e103060098003018247146ab8008818303040018e87019a07ea060cceb0027000c06080390026023402d8d570009004e06080390006037c2bf80f1018a0024009808d10a62bf2009c0c1000615fc07880390bd21b1421b8163098a144c66f8c590026006c0118b1127ed03160628279018215fc07880390d8a10dc0b1953110ea1312062c0c10afe03c41b28003007217a401286c5080610dc1fb80c901864c2c9c3827706d626bc447834112b2230c0fa89948183000c062840103c203045bb808d0ad610dcb1883bc8183031420080df000600a406080092a5610dc64e40c1833a19b4060419d800617a4062827705260d940f0833f12ca0dac01484011d0e037c3628403086e058c9c384631aaa04c40ce895d0ed90786062840100062d2c062840101fa17a436280030afe02342c493f7045203c44a8814708064c2c0fa81aa818b025c00180c501fa07842bf93fb27ee267c00d80b683c3078406280031695031600180c483c3000c0f080c59aae000c00480c483c31b142b681710d36000c2b18d8d012e17a44cf836b01fa02dc0118227060a4a9c09b41d780fa0cb40bb41d1919a34420d8d3e127ea0dc20d7c0050ed9069e32f81a6834315b40d041ab815a2b020d4c0a7015610d200cc2a50031063613c8bde82cf10cc1fb843482af4a24814911f105249b208aca9b181a045460a81670252055c1968a9a82af055c08a8c150012303435a89f5042a2a6a0abca9b165e0da40948bf12d2e303208aca9b181a35144fa811528e61f4c14a8bc312ce055c1b78b2e82cf5804094413997060c3c77941358952059ca4f40c59cb2031208cc66d02e101965cd806481672dd44a382a519b502860a9825480632acc08c8a0d18f6008467c8214804331ec559802118a60c94b044021814200c421080df19060084004802503e24cf4640835f0d261a4442a8c4509de059463a8c392c8a2b842299593284200b2050c009061a58240d440319566028405984f118ea009427e8c830002169c010864f0d8e4f5c0188c6f0236078c6408cf9065a537a08cc32d190102ce05981af02f6320409a8c00816705ec6408c010fa60a5406340a1831a314a010cc67023200246408cf901420c34b028c53066e2acc61c8121004102865068c81156602cc6338c8102322acc0f4852f0fa6200414a81d10362314c67c8009065a25b409095cb12de06ac09b86390272009c637807303e23cdc30d83090142402a0e8cc810012063462987cd03ad0636640818d2c1106c61c58f78823313ec27c842101be320a07dc10904f2002207cc233223d0066478801881db0cb409440e7861a085204dc0f112aa15ec2bc82568133200415b407fa5ea12ea038d267249e0f447e3406f81961ed2030c19f04f100de2a292b68057106c206400d805a086c006400580e229f42cb800501be0c3421c8d4f03ee0784b298f7900c21714158400580e206cc53e85971bf6025cacd8037000a15b4a5b84012dfe01bc1cb833702e208e4302924100562c4c12f406f8d960dcc112833d2b42233447d403780e229f421c8d4f0b2e0c34262803d0a2a0de419b823919ea06c40ed4005800a01bc03881b30b2e08c4698959b15fa4764868807907aa52845a0400580de01c453e85972b3601fc11f81b300fe00041188d31012e0e5419b81d1005600141ea846501320d7c08c82930d4d001607680e7006e01fc1cf873d0462097c85a8e17226244cc3da81f900aa198c330871501f2024c3fe809d07ee1dfc07d91170e5a1b342ce950f01360bac2ef82a5000a0ba4108402b8056283a0e8cfc71ece0f5403c84650c3208ea03fcc13066e08e2037c07103661cf453e85972b3646d40e887b51f4e01fc87f914b2032056c03741d19b7203e60e8833726321b0424f80f9137d0746a948bde836720ac4924071800606cc0388a948367566c001816d801205b2007c5970402003c7bc40f381e6130a0d4c21318a504764419230802300442744035806a2e12021c043023906960f38388833b11945ad4197980e249a0c2c5cf1839060e3de852482bb0ddca41888a82ab024c04e82d5163504ae80788831fcd04a66078bc502aa2cc40958be9025259dc60b412b82aa04a41ae812a825305745f986c3153a27dc0aa8323025251fa0aec36b178905565e2836917e614c460789f700120da45f980df182e1adca3987db0ef64fe454e412b953a305c5f98b310d6e2d9c4204129953a046c598412584aa011c0d44115915a2a6a07cc613140a01f407c959b1f0903e60ad8c6a81b30dcc06f8370810b159c944406da2a6460c042926a808f013c00b804b008e0364036801501f208c412580031a6225fc08a84bf08ca302a08ac0f9046201b4027801701b23cdc1b4891b181503e602380970096036400980110682165c19f8265072e179c0989313036633ea06cc047002e013c1d340b188720422036c1cb008e037c1b5866d0ce604c41a0860d00061872023c0d9008e01b4128804b002a004c45082c912fe086405840d9808e01b4128857f002e03c402e40838306016a036c04b002e011c00a81291d0e25fc02ed1a711064342017c40f0d4a103200bc017000600bc1a08082802f00bc06c804f009609e400b806d085a) (q (ReplayFast.packedGroup 6 0x39600480e5027a0dec08a836903fd04f60728009027a053406f8363027d053658e8b230542272a09fc129027a086c19183410012084c0b2813f146a2f6c0a68824827b039400480c10d920da41ae8b1f166629c45908647165a04a41968b330d62272c58e93e310aa2c9c27583e125ae2c942e385bf05f62ca40cb83d902e624ca072c12900120834107821d01820d740ef80e5027a1ac454c8949065a046ca6f8a35180504f60949601132103960948a9f13f2244c5f58a2d01ca2f8409e8a3518090876107820d02f604a400480bb011a161c1919601023604dc10d8027125e4b64003805a841f083c1a0421b97ea2f6415089f884272f8c5e582a113d9083e106830d025203041078a9f13f2046cb268c10841f00241ae8129041e2a4cb008be4841f0834004835d018205ec107811b1325083e09486b1041a077c004835d01820cfc186817b038a13ac27e8a9929be300c0cb8965126602942c181250125077e0ee81df13650836004837b06d60d744bd8be72cee3c6a0ffcb1d054a272a0fbc6d902222dca0f5c0172d4507a61f991b708710696082835a82773dd4091405f937a0a7455e4049ab52017c4d18048818f01bc09240b5816e092cabc8292808702d44048a31008629bc2378a68816b29bc3bd80b5149606944e440b5939229bc3828763146204ec53280b5018e279205ac35f057228ea021c31514dd010605a80430081072e0a085330271009601281e881c7009407141c3804a2c020cec0251269065601288ae831f00945cb4181804a23220b5c025111d055e012888c805b0094016413588e204d2052c4c3098a055c203840f10ca02940b584a9013624cc667849e82d71b24261863109a659c496a83f082af1b24261814b0c6210dc2f480971d0e03042938157000a24fc97a88b52ce2217a0abc4c3029618c4262835d02ae197418596312ce1055e092845925a64da424f801d2a59042e20e943881f70b340aa40f9959e063c57540c58aca1e843f69550817304146484085832a1032036c09b223e03e404d802903fe042c04281cb2b8a1ca4376806d018a060450d80b880db026c036928681f307ac0fb81c3021209dc01480f90136461207cc5dd0b3e0e4407d40c58112024a036c15701f2070c0ab810904ee03140148569033a00d4390872522e21f9c1fe8569075e000c2ee816b2d2a2364036419d805203ee04d8fb881f3101409140c5841a070c001903d01120ebc10780c5013603ec204819d299a0d341a080f881f7000c07d420f841a40f4044911d0052070c13b83fd21720ebc00185dd041e4432106c0290386000c2ee815704ee042420283fd0246083488e910d2172083e4b4827b0ee616240dd420d841a3ee405b82d90019083609185690bba00d439287e702d607ae04d928882af026c2ee81eb0246072c1fc815683d7026c085911e82d74c04af891788217026c001810b075e00a406280931f72496c7438589250a455411b83d508ca11ac09a927e82170ebc04d8d2f25090316432810b0052070ca29827901fa0e640b5805b081e0a2421680c5032905ae00193b9028605ac95c410b805207ac0e583af081e000c2e7886526261b1408480fb11fa2734004825d0512042a0f5c00302520c342e788650212002407d8ceb04a609741068bef13e630440f582e6841b000c004830d2c12099416e41ff813640a20e1c003038507ee2a782210c3107e634a869d02e1039608d80e483ef026c88f41f5957a046c5a841f1800a1e7a0f4c09703422ec20f3c2d112fd02260918089028715b40a140898246072c04441e38c3203e2044c1e3296e079c04481e9026e564407689b283d3333c0cf8c8701f1079e032825103c752dc05b928483c310b41bc41cb824608c40448563139906ce023864a80a715ac029419d8b46257a091c09b248500de23281311ef22c14023806f012a00dcb74411981ea333c02e410b832a0dd2066c2012ac902de0d9856b00060d041cb81190395018e02385488083010481d403396460a744ea40138236009a006c00d0b0604da006cf8d035a0ebc10e40078afe045c003836b079d001e2b681ff0cbe004c0668231049a018c13d8219043602dc13b8ad70192030c0168033020e003447190e30806001c43383d522d102de03180cd049a15b410d8013026e048c0178b0680c702dc06683650a8e0034031815502160b2a05bc01300b20d942a3857f2a8202dc9c38307045e058e03380a0816f0dbc2a281631b9e02da0b1c4030019004e006816300260864031810b8432000c2b685470a8a042c42840138026165a0b1c36b1599042e1b2836b059e4b4caa08023016e100c360849f162a03d2031c14300c607fc2bf800d02160dbc0b1824b0b124fdc2a196331716095416b908682c70dac03181ff0afe00340858163077a51c41b288be82c7531c5668950821715b41ff810a801b15fc0bc819d03c22b5c13b80cd03c208640ce8ad72c6210c405585d904960dac12681ff03c601440b1800c83c703340ce81e12c6210c42ec8ad7015603841b581ff06de011c00681f30a5107860ce9471019a092ca63836525ea4b4c318836b018234c4aa080f500ee21ac360849f16290676066824d24b5058e5668032819b165c060c0c10006004c06694531d0e08a49fb8147003a0d941b582cf0682241a066c0030012) (ReplayFast.packedGroup 6 0xf94006864b25b201c4043831e801b00344a98159109501b600193bd002e107c2a481f319e60024100936718920d84548888b10f6402a031c0030066179c0e3825110a2053a02dc003002e555412a803300b607040318cf303e60e54128843910a25864a63816680b7016c031c017025a2e6c025405b802e11dc12a8487025a040c080867b010214a43da80af006612342458cf30846016c40888e680b7000c02d81410272062c41e8151270e20fa02dc003061a00cc19b836b107e186c1ae80b3126e58a449580708097016c031804b218d018e02d8029218d016ea5b8d2f013652dc033805b04ee3cdc92d857d033e005c20384db085201b4031839503e501b612880b902dd019e001859680b71ed4077404b8072026c08c4039ab36006c762802900de24bc098803908ca0f548da403980de04c423296e70202095432687b5018e012c95a8ec50ace08148da83b10efe1ebc00182311d8a4744536809d06821c1c9fb8d770506539c1cb839506ba0dac263865d051d00a600d802901360424001817f000652dc8da96bd18161cac57e824716820fd406291c2805f470c0c391d88053026c7fe401b8136476a003c007016e476a003d1a520ce0b648674003800600a4743857f01e2001c19f822d2cca22c400e80a101f5001e00180290afe03c4046816d0052016c11185cf000615fc07881431d0e023400d8279000e0974144802f008e55044b885b10a5200e41ca8851010500be02d80290006006c13c828904ba088c2e7857f01e2050c046805112e2019c041815509860f4c08688c3005e4fc44384067800600a42bf80f10286023417a834111d21b2409e405b800600a42bf80f1041200cc9fb8229028e019c050810e80af02b4899403980360782014c00300ae00a402d801b00da00e41f983ff01fa00cc067406d80ae00a4001805b00da05e42e587d9064501b602d8137007201b202bc003011a015c00180091d0e0cfc1a086c9072a4b5c0368005014a1db45c78a732d1e24c2052c0050006002400d83f307fe07c459b405780060cfc06a838b0d9203041ae802925ae01b42f4815f00662e0495c88fd039202940bc803907e60ffc02b947b02ee1eac27140a5800600cc95c827b016e006c2ee873d014a216c1e9879f2c6625ac10b415f80060cfc05b802905c2006c2ee91db227a3e147fe8a6d21a25af471787210a7a2efa06ac003067e0d0406a8323049104f696b9630819f057c59b40a5803601440238017035d006e001808d003601b42f58401019e02dc0018437014a00cc0048183170223fc13b818505ea23a2052c06d080204f421b80a517021db2052c06d019e10dc1fb8403027a02942008003067e1db46aa89310eaa4baa00dc0a5003504f626280a580da033c09e80050802000c20180cb0682029419f413d819e02dc03684010bd204f420184a116f2012cab78b10827b033c05b806d080217ac2f480030066100c21b84a1027a0cfc498876c8307000c01992ab001105de61392ea819f033c0bb805b0afe03c408c40cf82ee016c2bf80030066002406782770309033e0018033030605dc03680cf01fa0c8c20180a4830705dc001809b160e0024019827715ad05de200806c82e7070c19e415d8df219120acc0e9063d05360a6809b24190536024800c82971ae40a587fb101218f20a5c6fb0e0a19140da8b64810b064c042413f88ca069a09ec1d1110d006e03781308017073c00540118036004203bc077006504ce275815c80d30a64293400b80d2002a03ec07d02ed04763a181bc82271d5436040e5823a44b205dc113214102061f2819480f7011c099405f887202241d797048077262c0b9400d801a3e62019c00901ca00cc1b480df06c600ec14d829d17da28cc5248165144e017c072803b053600240198369053a29241958341049100ee004803306c6037c1b480e500760024019836901ca0d8c05d80df142e289450a8a2303de05940c18a1300bf099451a403b868219c4153823d17da325402f86b102ca01ec0f28c8925c228d40c14033827a03040728033053a0a9c004808116a22d7c5ae835d0d620cac53a8b4f00f607940b292e1169a2d544b28b5910aa13bc5ab803b2ce102060728033053a02046628ac70cca32f2040c03301ca0a740408ac9084e0a543e99659197d0206072832b068a020414e8703084e2b0a040c8070c7500ce01980811446052c09f8a248297030409e4081827a052c04080c11391020609e80e502960534019832902360204060967f14d105360608a6e829703940a589c70652197c430414b81ca00cc19586b102960534b00811b03ba537c52c414d81ca0cac14d800900be1ac41ae89bb138218843fc864707021d9412c827f286d052e072832b0066052c1a289c2829700cc004960102960d7405d414b806604f4004865f06ea077408d967b2c021ac45a98a3714ba28d44b2814b038a05641ca84eb14a2112c1f6814c806704f40728009139e278c1c0829b00660304364835d136227944e981650c8e27444ef93e310aa276427589dd25ae275c2e3809913b628d44b2814b08960fb41ca814d926605cc34480a507f609e204cc6b10c4202640db413d81ca00241bd836906d625ec09e814d139e0a7c4f0414d92ea04fc14f8a2f138904fe4db9601143d04f64ba82ab053a1f0c56296011605)))) (q (q (ReplayFast.packedGroup 6 0x39400280090136000c2b68279034207e4015810102e20d5400f8139021e50f2015c56d03f20684002800904f2026c0018365003e04e40878038803f4c1407f84590985001607d8005001b00bc0844003828600ac3da81790af6019c118856d03f200ac0d081b9009e52dc02483af0006353c0068089004604141f981c3003e2cda015c0fb019e00a4a5b856d19ce068404b819d02f215ec0fc81b9009e012407082790056307c01b81c309b606a40404037867a0e540018047015100ae13c835d04c605ca014d541018e2282006c0db031d00060148017001a01ac6a1802b0f6a026c016820b00024cf479b95550266087a016c031018a056cb1e402b801a00a40358062800352dc014800d0002005c3498f370986103c015810f02ae12e2006c02d005200dc1b48f37125e103c0068080806f00b41b481310052016cab793bd00ca0204025402d805a55bc033803700ca094402c8028805b01b404093bd005901b6025806119e500b6014802d00c2016c13c4039812e09d201bd4b7067a00dc13c803906c606640148017183e3cdc033840d012a02ac10c80cf02d655040ec80e3097d00e60148017183e3cdc6a1892f10fe103c206800d2a6100de014806f2ade04c405a805a8053026c01b81d30096100c01490d0806f0194a5b809b21a200e401b8b41174a026ca5b8afc806f469c7c290d10486302a016c03701610046667837902320324061813d00da0044160802c80db2b3498c8027093e01b2081c127027d00ae015808080af015c91b40ed865203b2070c3af0802022206bc9b501ae27244e1836b01c1035e4e180d71362040c4de95812021040e06b89b106ba59dc4dd40d79386035c070c9bd1f4a271a06bc3691369034e1938878819b4d1406b8746809b0a942e293e4808f011c2ec80e11a9e14a4379880c80131004084800901862c64239856d009a068404b817c8013019c2b6810301a6033c04b80cd00121c5c19b801e8207100404d94b7109d03ee02480e58ada03ea009c0df016e004a043c137004e01ae06f92d90027004c09840598afe03c404b80cf0496016410c806b010a055497a947110220392042c1e704f101ae018811f241e170401e4059819e092c02c82cb0282228443d4059849615fc078815502560164117806b02c501662bf80f1049a050c06782190496021c02c8103028205540728b071b6258c4211808500190506166861902d1040e0f1884e810f09342bf80f1019e092c10c966d01d2021c30c80ea80ff4ef403f40fd816e04c400983788013002412580fc816b011c03080b506ea0f3c08140b59aae144c05a410385260a445b9869d0392069202fc1030125006600c85528007000c02f413d8006072a09cc00303d104be00181ac806f000c01b40cd8006033208ac003022904b6001818c8043000c0104031800600c208fc0031881047600181d4803f000c00f40db8006036a087c0030239043600181da807b000c01e410380062312080c003171903f60018bde81f7000c58440ef8006205a06ac0030271034e0018648819f000c69840c580062ff2060c0031ef102fe0018eec8173000c53e40b380062b62058c0031629029e001818a814b000c57d40a18006328204ec003158902360018d228107000c660405d80062882022c003197500960018cc280370cdc165401380ba01140098513003600bc380807f004a126c6d481a100e9009600183b3076a144cabc8473098600940a28149095e036c0c04025804a130a02ec003008a004c1d980f500120124571404580260ecc06f848b008a000c3d28cf315c501160018013091602340018013091609848eb40138a26004c8a384970f6a103c00285130026125c8a387b519f64e1c00d80df008a1b1c1cd84d31b9e06fc9d18a3c808b037c00991470a26125c3da840f19f6000c6798439083600344088029159a4302009c013020e4c3c022401381be003c02e8acb01ea055400986072c21003e001800f000d017600180451d9e144c207805d089e11342548439000e000c06f801306c25844428831b003d017602284c31d9d011643a8513081e55e400d80df08ee020c04e8da9008a1b1c009805c813b11dc06f80a103d60272050c003083610e204ec07500b902360e391d6810700bc23b8513081e21d403f841b00ca1db2017c003001d006e0018083023e1b1c0508261003600bc046809c8143047c363808301be0284009c00303aa10844a081eb0025028608f86c701b20d0c0418465003600bc046847702321ce204ec0d9068611dc23287b50e71020e2848082811b14244018083a906020c06c402f8c9e142401781b101071b1c08f402f8036142405584e108ee475a00dc5090e0200ec1f2807e800f001c3d480f521a2019c118824f04963e1489e8109003646d406980790e421c948ec87890fce100c1fa8ffd2aa2470a003c0f5000e042400190d10092192420083ff07e629b40178ffc8103000c21c407f800602c2038c00302721c3c58a406d800602fa031c00304b500360018cf3002e4ad4006802102624d0c12a95551b9e33ec04083e700da018cafa400d802e00340988cfb083e15241ca8070801b000c12a827919e6005c0068071014e038420f864b039a33ec03f4071802e04ba006c255001a33ec098400d80060dac21c8cf3002e0fcc20d83f507d2) (q (ReplayFast.packedGroup 6 0x14c12580070efa00dc4bf870900460074005804b0081001e0248053000e00d4016836b06d20cdc1ae80450146490201ac04900a6092c003803501e5014e128805901e9012604d824f019e05545cd897e8087026c0034033800600dc000809b0356012200cc05f0032024a00fc033066e0d741b5801f0c260a9402f401f803e22440818042801f003c868401984f60062019c27b0065014613d813c809f003c3b9400595ae0012025c27b12ad012600790e2808b003c7f34041a282001201fcd4f000900f613d807680771f340024039801e446201bc00f2c6500ae00781ba80530a5c0024027801e432a012c00f206d006e00790c0802f003c896401385b6003e0338025002609440ba800f11062c340064013802e000c00980b7000208c400d83d5250a1194201929d020e2bda00dc017002602dc001824b000246d4ab7923f01de00148a5827d22e9005e0098001016e00947e182310006004c00080b7002e23549254017802608c40018001016e475c00b873d249640c494a83d501d225dc232819b2d19004e00780b71625003e001800f00264fbc01380290035009e007801327de0d3498c89290002006c0bd819f03460d7c1b1849715ee02cc07c88568037006c007801327de0d34aaa801700fd006e007801327de006c013802986be0cf2013c01b001e009c00986190a8e181407e839702e1009e092800e8037003c009834f0c32009474388e70332003c00986190a9e00940fe82508027019c0078001004a004c06f81a300361f34624821904a20bdc01481532a5203742b982928037003c00981a30002006c05b8337004e00a605b8001020a00a4587807a8037003c00981990346067c0c880df004a080c000810504a2564c17f801b00560d7caa192d319a2125c57b8161114a2812015c00f0002014c013c0c123ad006e0d986ad00c1004e007801b066e333c09280130115006e007802504a207ec0009555002e03c48eb400f80a600ac00780370056009c1ae8067019e006a013c02b000e009c13b80cb061a00e420183f701024ef4053960900760f542328112807700ac0138007014e035400280af017201c4052914b007655a413e808d019a290a01cc02b000e00940138a5b04ee032c09183d508ca01c40fb813a805700dc8b58027109e100c05680792469009e01c802b004e019c118803f066e4c6401e403f8056009c01c800700ce08c4125812d0e1200f607b83d48073009c016c00700ce02e4067802d006b033c04b80b900ce04b41a680d905960b3c0428c49003a0be2015c027236a1cf401580350e421cb412080670172025c067914b00aa00e4016c33705960d341ae83611ab200b201cc12d069a036416582e1010a09ec108402b804a3e9a013c02b007200dc39e80250082081c033872904a21bb43c280f5004a01447398fc3011e03dc94b9031004e0f441fa811111ae1d849298091192100e6015802500721d7445c80d6807300947d0402b804a03ac05680f5048200ac9064027804e103a015c02507aa2c1c4368d9f0c0e04d2013c465081238247ba40258092026c032959b00ce1cf466680ad004e5a043948785007e09346668073015a0094689814c804b01cc0aa80ad00ae027c0a68d9f0ff900865b187d70099007e02189e313a205944e940058042309400f8c9f06ba001200fc025003e0084015889f143d00ae0108cbc804b2b0c010c0210055007e00f80250042011200fc045013a1adc02e8c2128e50016002801e805700f401c401f803e2b0a002c005003e32fc00f836b1849007e015802100710016002801f06d23092002c005003e2d62002c01f197a197c01b8005128e0cdc0234039803e3312010c0210ce200ac1b58c288043012c01080390d7600ac55e80df03ea51fa01cc03901061afc563867f0041012e7d2838b014a2b1c36180210ce2085201ec02b0042007c65280d3004900ae00f802b1592007c01586bb006e0014b2c87d3007a0cdc05e8c92807b00f400f802b06d22d7c023c11b065a003201ec02b003e30aa015c36b006e0014015832d01be108408d800d066e08d2015c36b1541008600f8a2500420dac4fd40219446017435c8a17064e00844e78b6128b9008600f80df1449007e00f89fb003e288c0108a170312035a010c0d706d258044e7401f803e00ac1b48021185100ae0108ac71946020c19288788043008401e802b013a0284199807c807b008400f81ed007a011c19684a6808f0da4550403d83ae0272010c01f005600841b4802b1f4a0282015cb630fa6200400f802b0ce218ea015c63b065a0da401e401f803e2d742e08a74803f007c015804709ea0282023c02b003e2ed465184fd03da042c3428abe805759dc0158c2906ba3262015d60100560d74550401f808e007c041404789fa1ad49a087d30fa220043f786670d0630243328ac68073037c5ae40378462019a015d6771575007eb00809c801b04dc0008026800b2a3c4f48115006604a4076814a8007000c07d800d000603ec00283f307fe10040338231005e2cda001c0490006005605b812e801302ec09b4003812e033c0048005000615b400f877d059e0b2c9698015256e126c20285130a2a0784042401f83420014001877d000a000c03a88a1163210141fd8bcc8013001400180fb016e019c06783370efa0d7416540058092) (ReplayFast.packedGroup 4 0x40128039000a002401b811b06be00ca00dc005008a00ec00d803983da15643e98801005618ec01c401b8012003c189803d0035011601886b30042002401886b3054a0134068815c805f00140058019008e0db40194003800600ba021c003010d01060018a90807f000c3014031800600c201ec00302b500e6001810c806f000c5c840358006310a019c003084100b60018ba28057000c43d402980062812011c0031421007e0018aa2803b000c5054019800631fa00bc003156900560018a0e8023000c4ff400f800630da005c00318f900260018ab0800f000c5034005800600140178003000a047403180df0842011c05f4005804e0004021400380ce000c04d8001002d000e04d8003000e00e2001c0070012093c1258003260a00b40158277009e0012004c84f000f026c003800300220024125800f004e1df401b83f7080612843aa800b0196006401f86370051003e001800700220024201800f0496033c06580c3002a00f400e8337072e0e541ae801f0596127c474857d293e01a408b83570d3d007600380090496003c00a80cb00a1005601f808080130044003800304a205540198db10012100c67784c48023001c067824f02aa100c00a80cb049e0554001835d06ca004200acb9b059d001e0248015009209e404b80cf0006))) (q (ReplayFast.packedGroup 2 0xc3419b800116c61f4c4008003002e11bc00f40038062004c00080030d7e039a000c0050062004c19b800100120064005800f03ca037c35c803302361ba2009c031000a000400d86bf16c600843e9803b0eae00b401580df06c2010c019811b006a004a00dc02f0011000600d8003004e001400d8003066e) (q (ReplayFast.packedGroup 1 0x406b801d002a010419b803b070217141968047001a00cc09080df267a0d7c01480230d22004442a8647007e0264ad680068003019c01880050026) (ReplayFast.packedGroup 0 0x338031000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36113 : (runProg 6 (evenMask 217) (s36113,get4 s36113 0) p36113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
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
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6229 := (m.poolC false [17, 57] [30] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h40 h44 h58 h72 h76 h82 h88 h90 h94 h100 h102 h112 h116 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R Z6970 u58 58),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4788 u22 22) u72 72),(R (R Z7632 u58 58) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1963 102),Z5298,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2953 113),(R Z6200 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u36 Z161 36),(R Z4074 u76 76),(R Z7132 u44 44),(R u36 Z161 36)⟩,⟨Z1142,(R Z4915 u76 76),(R (R Z7823 u40 40) u44 44),Z1142⟩,⟨Z2172,(R (R Z5415 u22 22) u124 124),Z2172,Z2172⟩,⟨(R u63 Z3235 63),Z6463,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4294 u22 22),(R (R Z7258 u40 40) u82 82),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5038 u76 76) u112 112),Z1382,Z1382⟩,⟨(R Z2369 u38 38),(R Z5705 u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3434,(R Z6671 u58 58),Z3434,Z3434⟩⟩,⟨⟨Z689,(R Z4547 u124 124),(R Z7470 u40 40),Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5144 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6010 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,(R (R Z6799 u40 40) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R Z7015 u58 58),(R u65 Z27 65)⟩,⟨Z952,(R Z4810 u72 72),(R (R Z7671 u40 40) u118 118),Z952⟩,⟨Z2009,(R Z5321 u22 22),Z2009,Z2009⟩,⟨(R u63 Z3024 63),Z6246,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4128 u22 22),(R (R Z7166 u44 44) u58 58),(R u65 Z225 65)⟩,⟨Z1190,(R (R Z4937 u22 22) u76 76),Z1190,Z1190⟩,⟨Z2188,Z5461,Z2188,Z2188⟩,⟨(R u127 Z3256 127),Z6555,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4348,(R (R Z7278 u44 44) u82 82),(R u26 Z475 26)⟩,⟨Z1404,Z5061,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5743 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R Z6700 u58 58),Z3488,Z3488⟩⟩,⟨⟨Z715,(R Z4710 u112 112),(R (R Z7507 u44 44) u88 88),Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6051,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,(R Z6843 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3988 u22 22) u72 72),(R (R Z7048 u44 44) u82 82),(R u1 Z44 1)⟩,⟨Z982,(R Z4853 u72 72),(R (R Z7752 u40 40) u118 118),Z982⟩,⟨Z2104,(R Z5356 u22 22),Z2104,Z2104⟩,⟨Z3124,(R Z6330 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u102 Z282 102),(R Z4175 u112 112),(R (R Z7203 u82 82) u88 88),(R u102 Z282 102)⟩,⟨Z1273,(R Z4959 u76 76),Z1273,Z1273⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5506 u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3273 63),Z6588,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4464 u124 124),(R Z7336 u40 40),(R u15 Z531 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5082 u22 22),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2524 49),Z5838,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R Z6730 u58 58),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4745 u72 72) u76 76),(R Z7542 u88 88),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z5204 u22 22) u112 112),Z1791,Z1791⟩,⟨(R u63 Z2811 63),(R Z6102 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3733,(R (R Z6876 u44 44) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4034 u72 72) u112 112),(R Z7089 u88 88),(R u65 Z116 65)⟩,⟨Z1053,(R (R Z4896 u72 72) u124 124),(R (R Z7789 u44 44) u118 118),Z1053⟩,⟨Z2134,(R Z5397 u22 22),Z2134,Z2134⟩,⟨Z3185,(R (R Z6395 u88 88) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z346 79),Z4232,(R Z7228 u82 82),(R u79 Z346 79)⟩,⟨Z1341,(R (R Z4998 u76 76) u112 112),Z1341,Z1341⟩,⟨Z2342,(R Z5650 u124 124),Z2342,Z2342⟩,⟨Z3352,(R Z6628 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),(R Z4508 u124 124),(R (R Z7406 u44 44) u88 88),(R u15 Z621 15)⟩,⟨(R u94 Z1530 94),Z5119,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2540 113),(R Z5868 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,(R (R Z6759 u44 44) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z761 15),(R Z4765 u72 72),(R Z7592 u44 44),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),Z5246,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2874,Z6155,Z2874,Z2874⟩,⟨Z3773,(R (R Z6912 u44 44) u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R Z6977 u44 44),(R u1 Z8 1)⟩,⟨Z917,(R (R Z4794 u22 22) u72 72),Z7648,Z917⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5305 u124 124),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2961,(R (R Z6214 u44 44) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4090 u76 76),Z7141,(R (R Z190 u72 72) u100 100)⟩,⟨Z1167,(R (R Z4919 u76 76) u124 124),(R (R (R Z7832 u40 40) u58 58) u118 118),Z1167⟩,⟨Z2176,Z5432,Z2176,Z2176⟩,⟨(R u63 Z3241 63),Z6479,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4302 u22 22),(R (R Z7263 u82 82) u118 118),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5045 u76 76) u124 124),Z1392,Z1392⟩,⟨Z2380,(R Z5728 u112 112),Z2380,Z2380⟩,⟨Z3451,(R Z6676 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R Z695 u30 30),Z4630,(R (R Z7482 u44 44) u58 58),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5168 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6016,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3642,(R Z6813 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3903,(R (R Z7021 u40 40) u58 58),(R u65 Z31 65)⟩,⟨Z965,(R Z4831 u72 72),(R Z7676 u118 118),Z965⟩,⟨Z2016,(R (R Z5325 u22 22) u124 124),Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z6271,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R Z7176 u82 82),(R u65 Z237 65)⟩,⟨Z1200,(R (R Z4944 u22 22) u76 76),Z1200,Z1200⟩,⟨Z2217,(R Z5484 u112 112),Z2217,Z2217⟩,⟨(R u127 Z3260 127),(R Z6566 u58 58),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z492,Z4360,(R (R Z7283 u44 44) u82 82),Z492⟩,⟨(R u26 Z1408 26),Z5067,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5747 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z6713,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R Z4720 u112 112),(R Z7523 u88 88),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5188 u112 112) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z6068,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R Z6855 u58 58),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4000 u72 72),Z7056,(R u65 Z65 65)⟩,⟨(R Z995 u52 52),(R (R Z4857 u72 72) u124 124),(R (R Z7761 u44 44) u118 118),(R Z995 u52 52)⟩,⟨Z2109,(R Z5365 u22 22),Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R Z6348 u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4181 u124 124),(R (R Z7209 u82 82) u88 88),(R u102 Z292 102)⟩,⟨(R Z1282 u90 90),(R Z4965 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,(R Z5596 u124 124),Z2300,Z2300⟩,⟨(R u127 Z3299 127),(R Z6600 u58 58),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4482,Z7354,(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),(R (R Z5086 u22 22) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),Z5846,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3545,Z6740,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4750 u72 72) u76 76),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5209,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2834 127),Z6118,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3745,(R (R Z6883 u58 58) u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4042 u72 72) u124 124),(R (R Z7094 u58 58) u88 88),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z4900 u72 72) u112 112),(R (R Z7798 u40 40) u44 44),Z1063⟩,⟨Z2143,(R (R Z5401 u22 22) u124 124),Z2143,Z2143⟩,⟨(R Z3201 u30 30),Z6410,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z365,(R Z4256 u22 22),(R Z7232 u82 82),Z365⟩,⟨Z1355,(R Z5004 u76 76),Z1355,Z1355⟩,⟨Z2347,Z5660,Z2347,Z2347⟩,⟨Z3375,(R (R Z6636 u40 40) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z643,Z4524,Z7424,Z643⟩,⟨(R u94 Z1540 94),(R Z5123 u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2551 49),(R Z5872 u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3593,(R Z6765 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z765 15),(R Z4769 u72 72),Z7601,(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),(R Z5256 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2891 116),(R Z6166 u58 58),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3814,(R Z6925 u40 40),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R Z6994 u40 40),(R u65 Z19 65)⟩,⟨Z938,(R (R Z4798 u22 22) u72 72),(R Z7655 u44 44),Z938⟩,⟨Z1977,(R Z5309 u112 112),Z1977,Z1977⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6220 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z194,(R (R Z4106 u76 76) u112 112),(R Z7151 u58 58),Z194⟩,⟨(R Z1176 u88 88),(R Z4924 u76 76),(R (R Z7842 u58 58) u118 118),(R Z1176 u88 88)⟩,⟨Z2180,(R Z5441 u124 124),Z2180,Z2180⟩,⟨(R u127 Z3248 127),Z6536,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u22 22),(R (R Z7267 u44 44) u82 82),(R u65 Z452 65)⟩,⟨(R u26 Z1396 26),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2384,(R Z5734 u112 112),Z2384,Z2384⟩,⟨Z3456,(R (R Z6686 u44 44) u58 58),Z3456,Z3456⟩⟩,⟨⟨(R u94 Z703 94),Z4648,(R (R Z7496 u44 44) u88 88),(R u94 Z703 94)⟩,⟨(R Z1630 u30 30),(R Z5174 u112 112),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6027 u58 58),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3651,(R Z6822 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3959 u112 112),(R (R Z7030 u44 44) u58 58),(R u1 Z36 1)⟩,⟨Z970,(R Z4837 u72 72),(R (R Z7681 u44 44) u58 58),Z970⟩,⟨Z2027,(R Z5345 u22 22),Z2027,Z2027⟩,⟨(R u127 Z3063 127),(R Z6287 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z249,Z4158,(R (R Z7183 u44 44) u82 82),Z249⟩,⟨(R Z1204 u22 22),(R (R (R Z4948 u22 22) u76 76) u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2236,Z5491,Z2236,Z2236⟩,⟨(R u63 Z3265 63),(R Z6575 u40 40),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4424,(R (R Z7289 u58 58) u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1412,(R Z5071 u124 124),Z1412,Z1412⟩,⟨(R Z2478 u40 40),Z5751,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3501,(R Z6717 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4733 u72 72) u76 76),(R Z7527 u88 88),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R Z5192 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2764,(R Z6082 u44 44),Z2764,Z2764⟩,⟨Z3699,(R Z6862 u58 58),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4008 u72 72),Z7072,(R Z87 u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4885 u72 72) u112 112),(R (R Z7768 u58 58) u118 118),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2115,(R (R Z5369 u22 22) u112 112),Z2115,Z2115⟩,⟨(R u127 Z3154 127),(R Z6370 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4186,(R (R (R Z7214 u58 58) u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z4987 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2319,(R Z5606 u124 124),Z2319,Z2319⟩,⟨Z3319,(R Z6611 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z586,Z4490,(R (R Z7378 u40 40) u44 44),Z586⟩,⟨(R u94 Z1480 94),Z5091,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2532 113),(R Z5852 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3553,(R Z6746 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z752 79),(R Z4755 u72 72),(R (R Z7556 u58 58) u88 88),(R u79 Z752 79)⟩,⟨(R u36 Z1822 36),Z5215,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2846 127),Z6131,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z6896 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z139,(R Z4050 u76 76),Z7108,Z139⟩,⟨Z1072,(R Z4904 u76 76),(R Z7808 u44 44),Z1072⟩,⟨Z2163,(R (R Z5406 u22 22) u124 124),Z2163,Z2163⟩,⟨Z3215,(R Z6432 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R Z377 u40 40),(R Z4268 u22 22),(R (R Z7237 u58 58) u82 82),(R Z377 u40 40)⟩,⟨Z1364,(R (R Z5008 u76 76) u112 112),Z1364,Z1364⟩,⟨Z2352,(R Z5689 u112 112),Z2352,Z2352⟩,⟨Z3392,(R (R Z6651 u40 40) u58 58),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),Z4534,Z7445,(R u79 Z656 79)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5127,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2594,Z5967,Z2594,Z2594⟩,⟨Z3614,(R Z6774 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z787 79),(R Z4777 u72 72),(R (R Z7613 u40 40) u44 44),(R u79 Z787 79)⟩,⟨Z1923,Z5265,Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R Z6172 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3826,(R Z6945 u58 58),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7000 u58 58),(R u65 Z23 65)⟩,⟨Z948,(R Z4806 u72 72),(R Z7662 u44 44),Z948⟩,⟨(R Z2002 u40 40),(R Z5314 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z6230 u58 58) u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4118 u76 76),(R Z7161 u118 118),(R u1 Z206 1)⟩,⟨Z1181,(R (R Z4933 u76 76) u112 112),(R (R Z7851 u58 58) u118 118),Z1181⟩,⟨Z2184,(R Z5452 u124 124),Z2184,Z2184⟩,⟨(R u127 Z3252 127),Z6547,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4322,(R (R (R Z7273 u40 40) u44 44) u82 82),(R u26 Z465 26)⟩,⟨Z1400,(R (R Z5056 u76 76) u124 124),Z1400,Z1400⟩,⟨(R u102 Z2394 102),(R Z5739 u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3463,(R Z6695 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z709 94),(R Z4694 u112 112),(R Z7503 u88 88),(R u94 Z709 94)⟩,⟨(R u94 Z1648 94),Z5178,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z6035 u82 82),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3661,(R Z6828 u58 58),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3978 u72 72),(R Z7041 u82 82),(R u1 Z40 1)⟩,⟨Z975,(R (R Z4847 u72 72) u124 124),(R Z7743 u44 44),Z975⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z5349 u22 22),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6294 u88 88),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4170,(R (R Z7195 u40 40) u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),(R Z4953 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2241,(R Z5499 u112 112),Z2241,Z2241⟩,⟨(R u63 Z3269 63),(R Z6582 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z512,Z4452,(R (R Z7313 u40 40) u88 88),Z512⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5076 u22 22),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),(R Z5828 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,Z6725,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4738 u72 72) u76 76),(R (R Z7534 u44 44) u88 88),(R u15 Z739 15)⟩,⟨Z1765,(R Z5200 u22 22),Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),Z6088,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3716,(R (R Z6868 u40 40) u58 58),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4026 u72 72),(R Z7083 u88 88),(R u1 Z102 1)⟩,⟨(R Z1046 u22 22),(R (R Z4890 u72 72) u112 112),(R (R Z7780 u40 40) u118 118),(R Z1046 u22 22)⟩,⟨Z2125,(R Z5390 u22 22),Z2125,Z2125⟩,⟨(R u127 Z3165 127),(R (R Z6382 u44 44) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4204,(R (R Z7222 u44 44) u82 82),(R u79 Z340 79)⟩,⟨(R u26 Z1302 26),(R Z4991 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2338,(R Z5643 u112 112),Z2338,Z2338⟩,⟨Z3325,Z6616,Z3325,Z3325⟩⟩,⟨⟨(R Z590 u44 44),(R Z4498 u112 112),(R Z7399 u88 88),(R Z590 u44 44)⟩,⟨Z1491,(R Z5098 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R Z5862 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3569,(R Z6752 u82 82),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z757 79),(R Z4761 u72 72),(R (R Z7563 u58 58) u88 88),(R u79 Z757 79)⟩,⟨Z1871,Z5221,Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z6147,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,(R Z6907 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4062 u76 76),(R Z7113 u44 44),(R u36 Z156 36)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z4909 u76 76),(R (R Z7817 u58 58) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2167,(R Z5411 u22 22),Z2167,Z2167⟩,⟨(R Z3224 u118 118),(R Z6448 u58 58),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4284 u22 22),(R (R Z7252 u44 44) u82 82),(R u1 Z411 1)⟩,⟨Z1371,(R (R Z5032 u76 76) u112 112),Z1371,Z1371⟩,⟨Z2360,(R Z5700 u124 124),Z2360,Z2360⟩,⟨Z3397,Z6659,Z3397,Z3397⟩⟩,⟨⟨Z669,Z4542,(R Z7461 u40 40),Z669⟩,⟨(R u94 (R Z1552 u90 90) 94),Z5140,(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5991,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3618,(R Z6786 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4783 u72 72),(R Z7622 u58 58),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1955 102),(R Z5288 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2943 113),(R Z6186 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3831,(R Z6955 u88 88),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z6972,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4791 u22 22) u72 72),Z7644,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1965 102),(R Z5299 u112 112),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2955 113),(R Z6202 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z162,(R Z4076 u76 76),(R Z7135 u118 118),Z162⟩,⟨Z1153,(R Z4916 u76 76),(R (R (R Z7825 u40 40) u44 44) u118 118),Z1153⟩,⟨Z2173,(R Z5416 u22 22),Z2173,Z2173⟩,⟨(R u63 Z3237 63),Z6470,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4296 u22 22),(R Z7259 u82 82),(R u65 Z437 65)⟩,⟨Z1388,(R Z5039 u76 76),Z1388,Z1388⟩,⟨(R Z2370 u38 38),Z5725,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3437,(R Z6672 u58 58),Z3437,Z3437⟩⟩,⟨⟨(R Z692 u30 30),(R Z4548 u124 124),(R (R Z7472 u40 40) u118 118),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5145,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6011 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R (R Z6801 u44 44) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R (R Z7017 u40 40) u44 44),(R u65 Z28 65)⟩,⟨Z960,(R (R Z4811 u72 72) u124 124),(R (R Z7672 u40 40) u58 58),Z960⟩,⟨Z2010,(R Z5322 u22 22),Z2010,Z2010⟩,⟨(R u63 Z3025 63),Z6248,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4130,(R Z7169 u58 58),(R u65 Z226 65)⟩,⟨Z1191,(R (R Z4939 u22 22) u76 76),Z1191,Z1191⟩,⟨Z2189,(R Z5462 u124 124),Z2189,Z2189⟩,⟨(R u127 Z3257 127),Z6556,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4350,(R Z7279 u82 82),(R u26 Z476 26)⟩,⟨(R u26 Z1405 26),Z5062,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5744,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,(R (R Z6710 u58 58) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4714 u112 112) u124 124),(R Z7508 u88 88),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5185 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6054,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,Z6844,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3990 u72 72),(R Z7049 u82 82),(R u1 Z45 1)⟩,⟨Z984,(R Z4854 u72 72),(R (R Z7753 u40 40) u58 58),Z984⟩,⟨Z2105,(R (R Z5359 u22 22) u112 112),Z2105,Z2105⟩,⟨(R u63 Z3125 63),(R Z6332 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4176 u112 112),(R (R Z7205 u82 82) u88 88),(R u102 Z283 102)⟩,⟨Z1274,(R (R Z4962 u76 76) u112 112),Z1274,Z1274⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z5507,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3274 63),(R Z6596 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R Z7338 u44 44),(R u79 Z550 79)⟩,⟨Z1447,(R Z5083 u22 22),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z5839 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,(R Z6731 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4747 u72 72) u76 76) u112 112),(R (R Z7545 u58 58) u88 88),(R u79 Z745 79)⟩,⟨Z1808,(R Z5205 u22 22),Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R Z6103 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R (R Z6877 u44 44) u58 58),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4036 u72 72) u112 112),(R (R Z7090 u44 44) u88 88),(R u65 Z117 65)⟩,⟨Z1057,(R Z4897 u72 72),(R (R Z7790 u44 44) u58 58),Z1057⟩,⟨Z2135,(R Z5398 u22 22),Z2135,Z2135⟩,⟨Z3191,(R (R Z6398 u58 58) u88 88),Z3191,Z3191⟩⟩,⟨⟨(R Z349 u72 72),(R Z4248 u124 124),(R Z7229 u82 82),(R Z349 u72 72)⟩,⟨Z1343,(R Z4999 u76 76),Z1343,Z1343⟩,⟨Z2343,Z5651,Z2343,Z2343⟩,⟨Z3357,(R Z6631 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),Z4510,(R (R Z7410 u58 58) u88 88),(R u15 Z622 15)⟩,⟨(R u94 Z1534 94),Z5120,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2541,(R (R Z5869 u112 112) u124 124),Z2541,Z2541⟩,⟨Z3579,(R Z6760 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4766 u72 72) u124 124),(R Z7595 u118 118),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z5247,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6156,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3774,(R Z6913 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z6978,(R u1 Z12 1)⟩,⟨Z922,(R (R (R Z4795 u22 22) u72 72) u112 112),(R Z7650 u118 118),Z922⟩,⟨(R (R u102 Z1974 102) u118 118),Z5306,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2997,(R (R Z6216 u44 44) u82 82),Z2997,Z2997⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4098 u76 76),(R Z7144 u58 58),(R (R Z191 u76 76) u100 100)⟩,⟨Z1168,(R Z4920 u76 76),(R Z7833 u44 44),Z1168⟩,⟨Z2177,Z5436,Z2177,Z2177⟩,⟨(R u63 Z3242 63),(R Z6490 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4304 u22 22),(R (R Z7264 u58 58) u82 82),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5047 u76 76) u112 112),Z1393,Z1393⟩,⟨Z2381,(R Z5730 u124 124),Z2381,Z2381⟩,⟨Z3452,(R (R Z6682 u44 44) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z696 u30 30),(R Z4634 u112 112),(R Z7489 u88 88),(R Z696 u30 30)⟩,⟨Z1606,(R Z5170 u124 124),Z1606,Z1606⟩,⟨(R u116 Z2680 116),(R Z6023 u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3644,(R Z6817 u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3930,(R Z7026 u58 58),(R u65 Z32 65)⟩,⟨Z966,(R (R Z4834 u72 72) u112 112),(R Z7677 u58 58),Z966⟩,⟨Z2022,(R Z5326 u22 22),Z2022,Z2022⟩,⟨(R u127 Z3057 127),(R Z6275 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4144,(R Z7178 u82 82),(R u65 Z239 65)⟩,⟨Z1201,(R (R Z4945 u22 22) u76 76),Z1201,Z1201⟩,⟨Z2218,(R Z5486 u124 124),Z2218,Z2218⟩,⟨(R u127 Z3261 127),(R Z6567 u58 58),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z503,(R Z4364 u124 124),(R (R (R Z7285 u44 44) u82 82) u118 118),Z503⟩,⟨(R u26 Z1409 26),Z5068,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5748 u112 112) u124 124),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3496,(R Z6714 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),Z4726,(R (R Z7524 u40 40) u88 88),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5189 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6071,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,(R Z6856 u40 40),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u72 72),Z7064,(R u65 Z66 65)⟩,⟨(R u116 Z1005 116),(R Z4858 u72 72),(R (R Z7762 u44 44) u58 58),(R u116 Z1005 116)⟩,⟨Z2110,(R Z5366 u22 22),Z2110,Z2110⟩,⟨(R u127 Z3151 127),(R Z6350 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4182 u124 124),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u102 Z293 102)⟩,⟨(R Z1283 u90 90),(R Z4979 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2315,Z5601,Z2315,Z2315⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6603 u40 40),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4484,(R Z7361 u58 58),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),(R Z5087 u22 22),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),(R (R Z5848 u112 112) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3546,(R Z6741 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z749 79),(R Z4751 u72 72),(R (R (R Z7551 u40 40) u58 58) u88 88),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z5210,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2837 127),Z6119,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3746,(R Z6884 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4044 u72 72) u124 124),Z7097,(R u65 Z128 65)⟩,⟨Z1064,(R (R Z4901 u72 72) u124 124),(R (R Z7801 u40 40) u118 118),Z1064⟩,⟨Z2145,(R Z5402 u22 22),Z2145,Z2145⟩,⟨Z3209,Z6415,Z3209,Z3209⟩⟩,⟨⟨Z367,(R Z4262 u22 22),(R (R Z7233 u44 44) u82 82),Z367⟩,⟨Z1356,(R Z5005 u76 76),Z1356,Z1356⟩,⟨Z2348,(R Z5661 u124 124),Z2348,Z2348⟩,⟨Z3376,(R Z6639 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z645 79),Z4528,Z7426,(R u79 Z645 79)⟩,⟨(R u94 Z1541 94),Z5124,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5959,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3595,Z6767,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z766 15),(R Z4771 u72 72),(R Z7604 u58 58),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z5257,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2902 116),(R Z6167 u58 58),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3816,(R Z6927 u44 44),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z6996 u44 44),(R u65 Z20 65)⟩,⟨Z939,(R Z4800 u72 72),Z7656,Z939⟩,⟨Z1989,(R Z5310 u124 124),Z1989,Z1989⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6226 u82 82) u118 118),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4108 u76 76) u112 112),(R (R Z7153 u40 40) u44 44),(R u1 Z195 1)⟩,⟨(R Z1177 u88 88),(R Z4925 u76 76),(R (R Z7844 u44 44) u118 118),(R Z1177 u88 88)⟩,⟨Z2181,Z5442,Z2181,Z2181⟩,⟨(R u127 Z3249 127),Z6538,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z455,(R Z4312 u22 22),(R Z7268 u82 82),Z455⟩,⟨(R u26 Z1397 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2391 102),Z5735,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3458,(R (R Z6687 u44 44) u58 58),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z705 94),Z4676,(R (R Z7499 u88 88) u118 118),(R u94 Z705 94)⟩,⟨Z1631,Z5175,Z1631,Z1631⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6030,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3654,(R Z6824 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3971,(R Z7033 u58 58),(R u1 Z37 1)⟩,⟨Z971,(R Z4838 u72 72),(R Z7683 u118 118),Z971⟩,⟨Z2028,(R Z5346 u22 22),Z2028,Z2028⟩,⟨(R Z3068 u124 124),(R Z6290 u58 58),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z258,Z4160,(R Z7184 u82 82),Z258⟩,⟨(R Z1205 u22 22),(R (R Z4949 u22 22) u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2237,(R Z5492 u124 124),Z2237,Z2237⟩,⟨(R u63 Z3266 63),(R Z6576 u40 40),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4426,(R (R (R Z7292 u58 58) u82 82) u118 118),(R (R Z509 u76 76) u90 90)⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5752 u124 124),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3505,Z6719,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4734 u72 72) u76 76),(R (R Z7529 u88 88) u118 118),(R u15 Z734 15)⟩,⟨(R u102 Z1755 102),(R Z5193 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2774 u38 38),(R Z6083 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3701,(R (R Z6864 u40 40) u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,(R Z4018 u72 72),(R Z7077 u44 44),Z88⟩,⟨Z1023,(R Z4886 u72 72),(R Z7771 u44 44),Z1023⟩,⟨Z2116,(R Z5370 u22 22),Z2116,Z2116⟩,⟨(R u127 Z3162 127),(R Z6371 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4188,(R Z7217 u82 82),(R u15 Z309 15)⟩,⟨(R u26 Z1290 26),(R Z4988 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,(R Z5628 u112 112),Z2326,Z2326⟩,⟨Z3320,(R Z6612 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R Z587 u44 44),Z4492,(R (R Z7381 u40 40) u118 118),(R Z587 u44 44)⟩,⟨(R u94 Z1481 94),Z5094,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2533 113),(R Z5853 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3563,(R Z6747 u58 58),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z753 79),(R Z4756 u72 72),(R (R Z7557 u44 44) u88 88),(R u79 Z753 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5218 u112 112),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),Z6135,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,Z6897,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R Z4052 u76 76),Z7109,Z141⟩,⟨Z1074,(R (R Z4905 u22 22) u76 76),(R (R Z7810 u44 44) u118 118),Z1074⟩,⟨Z2164,(R (R Z5408 u22 22) u112 112),Z2164,Z2164⟩,⟨(R u94 Z3216 94),Z6434,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4270 u22 22),(R Z7249 u82 82),(R Z378 u40 40)⟩,⟨Z1366,(R Z5009 u76 76),Z1366,Z1366⟩,⟨Z2354,(R Z5691 u124 124),Z2354,Z2354⟩,⟨Z3393,(R Z6654 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R Z7446 u40 40),(R u79 Z657 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),Z5135,(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u49 Z2608 49),(R Z5974 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3615,Z6775,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z4780 u72 72) u112 112),(R Z7614 u40 40),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u102 Z1951 102),(R Z5266 u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2927 49),(R Z6174 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3827,(R Z6947 u88 88),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7002 u40 40),(R u65 Z24 65)⟩,⟨Z949,(R Z4807 u72 72),(R Z7666 u58 58),Z949⟩,⟨Z2004,(R Z5316 u22 22),Z2004,Z2004⟩,⟨Z3018,(R (R Z6231 u58 58) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z212 1),(R Z4120 u76 76),(R Z7162 u58 58),(R u1 Z212 1)⟩,⟨Z1187,(R Z4934 u76 76),Z1187,Z1187⟩,⟨Z2185,Z5457,Z2185,Z2185⟩,⟨(R u127 Z3253 127),Z6548,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4325,(R (R Z7274 u40 40) u82 82),(R u26 Z471 26)⟩,⟨Z1401,(R Z5057 u22 22),Z1401,Z1401⟩,⟨(R Z2397 u112 112),Z5740,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3464,(R Z6696 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u94 Z711 94),(R Z4696 u112 112),(R Z7504 u88 88),(R u94 Z711 94)⟩,⟨(R Z1657 u88 88),(R Z5179 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6040,Z2700,Z2700⟩,⟨Z3665,Z6840,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3980 u72 72),(R Z7043 u82 82),(R u1 Z41 1)⟩,⟨Z976,(R Z4848 u72 72),(R Z7746 u118 118),Z976⟩,⟨Z2083,(R (R Z5350 u22 22) u124 124),Z2083,Z2083⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z6310,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4172,(R (R Z7197 u44 44) u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1241 26),(R Z4954 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5503 u112 112),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3270 63),(R Z6583 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4454 u112 112),(R (R Z7315 u44 44) u88 88),(R u15 Z518 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5077 u22 22),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2513 49),(R (R Z5833 u112 112) u124 124),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3519,(R Z6726 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4739 u72 72) u76 76),(R (R Z7538 u58 58) u88 88),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),(R Z5201 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6095 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3719,(R Z6869 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u72 72),(R Z7085 u88 88),(R u1 Z103 1)⟩,⟨(R Z1048 u22 22),(R Z4891 u72 72),(R (R Z7781 u40 40) u58 58),(R Z1048 u22 22)⟩,⟨Z2130,(R (R Z5393 u22 22) u112 112),Z2130,Z2130⟩,⟨(R u127 Z3166 127),(R (R Z6384 u44 44) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4208,(R Z7223 u82 82),(R u79 Z341 79)⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z4994 u76 76),(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨Z2339,(R Z5647 u112 112),Z2339,Z2339⟩,⟨Z3326,(R Z6623 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z591 u44 44),(R Z4500 u112 112),(R Z7401 u88 88),(R Z591 u44 44)⟩,⟨Z1499,Z5099,Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z5863 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3572,(R Z6754 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z4762 u72 72),(R (R (R Z7566 u58 58) u88 88) u118 118),Z758⟩,⟨Z1886,Z5236,Z1886,Z1886⟩,⟨Z2855,Z6148,Z2855,Z2855⟩,⟨Z3764,(R Z6908 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,(R Z4064 u76 76),Z7114,Z158⟩,⟨Z1129,(R Z4910 u76 76),(R (R Z7818 u40 40) u44 44),Z1129⟩,⟨Z2168,(R (R Z5412 u22 22) u112 112),Z2168,Z2168⟩,⟨(R u63 Z3232 63),Z6454,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4288 u22 22),(R Z7253 u82 82),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5034 u76 76) u124 124),Z1375,Z1375⟩,⟨Z2361,(R Z5702 u112 112),Z2361,Z2361⟩,⟨Z3399,Z6660,Z3399,Z3399⟩⟩,⟨⟨Z671,Z4544,Z7464,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5141,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5999,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3619,(R Z6791 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4784 u22 22) u72 72),(R (R Z7625 u44 44) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),(R Z5294 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2946 113),(R Z6194 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3832,(R (R Z6957 u88 88) u118 118),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z6973,(R u1 Z5 1)⟩,⟨(R u26 Z878 26),(R (R Z4792 u22 22) u72 72),(R Z7645 u40 40),(R u26 Z878 26)⟩,⟨(R u102 Z1968 102),Z5302,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2956 113),(R Z6203 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4078 u76 76),(R Z7136 u58 58),(R (R Z188 u72 72) u76 76)⟩,⟨Z1154,(R (R Z4917 u76 76) u112 112),(R (R (R Z7826 u40 40) u44 44) u58 58),Z1154⟩,⟨Z2174,(R (R Z5417 u22 22) u124 124),Z2174,Z2174⟩,⟨(R u63 Z3238 63),(R Z6474 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4298 u22 22) u112 112),(R (R Z7260 u44 44) u82 82),(R u65 Z440 65)⟩,⟨Z1389,(R Z5041 u76 76),Z1389,Z1389⟩,⟨(R Z2372 u38 38),Z5726,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3439,(R Z6674 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z693,Z4550,(R (R Z7473 u40 40) u58 58),Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5146 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6012 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,(R (R Z6805 u58 58) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R Z7018 u40 40),(R u65 Z29 65)⟩,⟨Z961,(R Z4812 u72 72),(R Z7673 u44 44),Z961⟩,⟨Z2013,(R (R Z5323 u22 22) u112 112),Z2013,Z2013⟩,⟨(R u63 Z3036 63),Z6255,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4138,(R (R Z7172 u58 58) u118 118),(R u65 Z227 65)⟩,⟨Z1192,(R (R Z4940 u22 22) u76 76),Z1192,Z1192⟩,⟨(R Z2212 u44 44),Z5463,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3258 127),(R Z6562 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z477,(R Z4354 u112 112),(R (R Z7281 u82 82) u118 118),Z477⟩,⟨(R u26 Z1406 26),Z5065,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5745 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,(R (R Z6711 u58 58) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4716 u112 112) u124 124),(R (R Z7510 u88 88) u118 118),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6062,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3682,(R Z6846 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3992 u72 72),(R (R Z7051 u82 82) u118 118),(R u65 Z62 65)⟩,⟨Z987,(R (R Z4855 u72 72) u112 112),(R Z7758 u58 58),Z987⟩,⟨Z2107,(R Z5360 u22 22),Z2107,Z2107⟩,⟨(R u63 Z3127 63),Z6334,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z290,Z4178,(R (R Z7207 u82 82) u88 88),Z290⟩,⟨Z1277,(R Z4963 u76 76),Z1277,Z1277⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z5508 u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3292 127),(R Z6598 u58 58),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4470,Z7339,(R u79 Z551 79)⟩,⟨(R Z1468 u30 30),(R (R Z5084 u22 22) u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2526 113),Z5842,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,Z6736,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4748 u72 72) u76 76),(R (R (R Z7547 u40 40) u44 44) u88 88),(R u79 Z746 79)⟩,⟨Z1809,(R (R Z5206 u22 22) u124 124),Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z6107,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,(R Z6879 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4038 u72 72),(R Z7091 u88 88),(R u65 Z118 65)⟩,⟨Z1058,(R (R Z4898 u72 72) u112 112),(R Z7792 u118 118),Z1058⟩,⟨Z2136,(R (R Z5399 u22 22) u112 112),Z2136,Z2136⟩,⟨(R (R Z3199 u30 30) u58 58),(R (R Z6399 u58 58) u88 88),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨Z356,Z4252,(R Z7230 u82 82),Z356⟩,⟨Z1344,(R (R Z5000 u76 76) u124 124),Z1344,Z1344⟩,⟨Z2344,(R Z5652 u124 124),Z2344,Z2344⟩,⟨Z3372,(R (R Z6634 u40 40) u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z632 15),Z4512,Z7413,(R u15 Z632 15)⟩,⟨(R u94 Z1535 94),Z5121,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2547 49),(R Z5870 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R (R Z6762 u82 82) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),(R Z4767 u72 72),(R Z7596 u58 58),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5254 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2883 u40 40),(R Z6163 u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3810,(R (R Z6915 u82 82) u118 118),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R Z6980 u118 118),(R u1 Z14 1)⟩,⟨Z936,(R (R Z4796 u22 22) u72 72),(R Z7651 u58 58),Z936⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5307 u112 112),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3008,(R Z6218 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4100 u76 76),(R Z7147 u44 44),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1171,(R (R Z4921 u22 22) u76 76),(R (R Z7836 u44 44) u58 58),Z1171⟩,⟨Z2178,(R Z5439 u112 112),Z2178,Z2178⟩,⟨(R u63 Z3244 63),Z6534,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4306 u22 22) u124 124),(R (R Z7265 u40 40) u82 82),(R u65 Z449 65)⟩,⟨Z1394,(R Z5050 u76 76),Z1394,Z1394⟩,⟨(R u102 Z2382 102),Z5731,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3454,(R (R Z6683 u44 44) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z697 u30 30),(R Z4636 u112 112),(R Z7491 u88 88),(R Z697 u30 30)⟩,⟨(R Z1627 u30 30),Z5171,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2686 116),(R Z6025 u58 58),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3645,Z6819,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3931,(R Z7027 u44 44),(R u65 Z34 65)⟩,⟨Z967,(R Z4835 u72 72),(R Z7678 u44 44),Z967⟩,⟨Z2024,(R Z5340 u22 22),Z2024,Z2024⟩,⟨(R u127 Z3061 127),(R Z6276 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,Z4146,(R (R Z7181 u40 40) u82 82),Z244⟩,⟨Z1202,(R (R Z4946 u22 22) u76 76),Z1202,Z1202⟩,⟨Z2223,Z5488,Z2223,Z2223⟩,⟨(R u127 Z3263 127),(R Z6568 u58 58),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4366,(R (R (R Z7286 u44 44) u58 58) u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1410 26),(R Z5069 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5749 u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3498,Z6715,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z730 15),(R Z4730 u124 124),(R Z7525 u88 88),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5190 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2750 u118 118),(R Z6075 u40 40),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3688,(R Z6858 u44 44),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u72 72),(R Z7067 u58 58),(R u65 Z68 65)⟩,⟨(R u116 Z1006 116),(R (R Z4881 u72 72) u124 124),(R Z7764 u118 118),(R u116 Z1006 116)⟩,⟨Z2112,(R Z5367 u22 22),Z2112,Z2112⟩,⟨(R u127 Z3152 127),(R Z6362 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4183 u124 124),(R (R Z7211 u82 82) u88 88),(R Z294 u72 72)⟩,⟨(R Z1285 u90 90),(R Z4980 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2316,(R Z5604 u112 112),Z2316,Z2316⟩,⟨Z3317,Z6607,Z3317,Z3317⟩⟩,⟨⟨(R Z562 u76 76),Z4486,(R Z7365 u44 44),(R Z562 u76 76)⟩,⟨(R u94 Z1478 94),Z5089,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2530 113),(R Z5849 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3547,(R Z6743 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4752 u22 22) u72 72),(R (R Z7552 u44 44) u88 88),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),Z5211,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2840 127),Z6122,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,Z6889,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4046 u72 72),(R Z7100 u40 40),(R u65 Z129 65)⟩,⟨Z1070,(R Z4902 u72 72),(R (R Z7802 u40 40) u58 58),Z1070⟩,⟨Z2154,(R (R Z5404 u22 22) u112 112),Z2154,Z2154⟩,⟨(R u94 Z3210 94),(R Z6430 u44 44),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z370,(R Z4264 u22 22),(R Z7234 u82 82),Z370⟩,⟨Z1362,(R Z5006 u76 76),Z1362,Z1362⟩,⟨Z2349,(R Z5683 u112 112),Z2349,Z2349⟩,⟨Z3378,(R Z6640 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),Z4530,(R Z7427 u40 40),(R u79 Z647 79)⟩,⟨(R u94 Z1542 94),(R Z5125 u124 124),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5962 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3596,Z6769,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z767 15),(R Z4772 u72 72),Z7608,(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),Z5261,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6168 u58 58),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3817,(R Z6931 u58 58),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z6997,(R u65 Z21 65)⟩,⟨Z940,(R Z4801 u72 72),(R Z7658 u118 118),Z940⟩,⟨(R Z1998 u40 40),Z5311,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z6227 u82 82) u118 118),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4114 u76 76) u124 124),(R Z7154 u40 40),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z4926 u76 76),(R (R Z7845 u44 44) u58 58),(R Z1179 u88 88)⟩,⟨Z2182,Z5443,Z2182,Z2182⟩,⟨(R u127 Z3250 127),Z6539,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,Z4318,(R (R Z7270 u82 82) u118 118),Z459⟩,⟨(R u26 Z1398 26),(R (R Z5054 u76 76) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2392 102),(R Z5736 u124 124),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3460,(R (R Z6688 u44 44) u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z707 94),(R Z4678 u112 112),(R (R Z7500 u58 58) u88 88),(R u94 Z707 94)⟩,⟨(R u94 Z1644 94),(R Z5176 u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6031,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3656,Z6825,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3974 u72 72) u76 76),(R (R Z7036 u58 58) u118 118),(R u1 Z38 1)⟩,⟨Z972,(R Z4842 u72 72),(R Z7684 u58 58),Z972⟩,⟨Z2029,(R Z5347 u22 22),Z2029,Z2029⟩,⟨(R (R (R Z3092 u44 44) u52 52) u58 58),(R Z6291 u58 58),(R (R (R Z3092 u44 44) u52 52) u58 58),(R (R (R Z3092 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R Z268 u22 22),Z4166,(R (R Z7187 u58 58) u82 82),(R Z268 u22 22)⟩,⟨(R Z1208 u22 22),(R (R (R Z4950 u22 22) u76 76) u124 124),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2238,(R Z5495 u112 112),Z2238,Z2238⟩,⟨(R u63 Z3267 63),Z6579,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4428,(R Z7308 u88 88),(R Z510 u90 90)⟩,⟨Z1414,(R Z5073 u22 22),Z1414,Z1414⟩,⟨(R u49 Z2509 49),(R Z5819 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3506,Z6721,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4735 u22 22) u72 72) u76 76),(R (R Z7530 u58 58) u88 88),(R u15 Z735 15)⟩,⟨(R u102 Z1756 102),(R Z5195 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2775 u22 22),(R Z6084 u44 44),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3703,(R Z6865 u40 40),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u72 72),(R Z7081 u58 58),(R u1 Z91 1)⟩,⟨Z1037,(R (R Z4887 u72 72) u124 124),(R (R Z7777 u40 40) u44 44),Z1037⟩,⟨Z2121,(R (R Z5371 u22 22) u124 124),Z2121,Z2121⟩,⟨(R u127 Z3163 127),(R (R Z6375 u40 40) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4190 u22 22),(R (R Z7220 u40 40) u82 82),(R u15 Z314 15)⟩,⟨(R u26 Z1291 26),(R (R Z4989 u76 76) u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2329,(R Z5634 u112 112),Z2329,Z2329⟩,⟨Z3321,Z6614,Z3321,Z3321⟩⟩,⟨⟨(R Z588 u44 44),Z4494,(R (R Z7382 u40 40) u58 58),(R Z588 u44 44)⟩,⟨(R u94 Z1482 94),Z5096,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),(R (R Z5858 u112 112) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3564,(R Z6748 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z754 79),(R Z4757 u72 72),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u79 Z754 79)⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z5219,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,⟨(R u127 Z2849 127),Z6139,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R Z6900 u58 58),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4058 u22 22) u76 76),Z7110,Z146⟩,⟨Z1075,(R Z4906 u76 76),(R (R Z7811 u44 44) u58 58),Z1075⟩,⟨Z2165,(R Z5409 u22 22),Z2165,Z2165⟩,⟨(R u94 Z3219 94),Z6436,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z406,(R Z4272 u22 22),(R (R Z7250 u40 40) u82 82),Z406⟩,⟨Z1369,(R (R Z5010 u76 76) u124 124),Z1369,Z1369⟩,⟨Z2355,(R Z5694 u112 112),Z2355,Z2355⟩,⟨Z3394,(R Z6655 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z659 79),(R Z4538 u112 112),(R Z7452 u58 58),(R u79 Z659 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5136 u124 124),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2609 49),Z5983,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3616,(R Z6777 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z811,(R Z4781 u72 72),(R (R Z7617 u40 40) u58 58),Z811⟩,⟨(R u102 Z1952 102),Z5267,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2932 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,(R (R Z6952 u40 40) u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7004 u44 44),(R u65 Z25 65)⟩,⟨Z950,(R Z4808 u72 72),(R (R Z7668 u40 40) u44 44),Z950⟩,⟨Z2006,(R Z5319 u22 22),Z2006,Z2006⟩,⟨(R u63 Z3019 63),(R (R Z6232 u58 58) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4124,(R Z7163 u44 44),(R u1 Z213 1)⟩,⟨Z1188,(R (R Z4935 u76 76) u124 124),Z1188,Z1188⟩,⟨Z2186,Z5458,Z2186,Z2186⟩,⟨(R u127 Z3254 127),(R Z6551 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z472,Z4326,(R (R (R Z7276 u40 40) u82 82) u118 118),Z472⟩,⟨Z1402,Z5058,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5741 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R Z6698 u58 58),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z713 94),(R Z4704 u124 124),(R (R Z7505 u40 40) u88 88),(R u94 Z713 94)⟩,⟨Z1659,(R Z5181 u124 124),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6046 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,(R Z6841 u40 40),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u72 72),(R (R Z7046 u40 40) u82 82),(R u1 Z42 1)⟩,⟨Z978,(R Z4851 u72 72),(R Z7747 u58 58),Z978⟩,⟨Z2084,(R Z5351 u22 22),Z2084,Z2084⟩,⟨(R (R Z3096 u44 44) u52 52),Z6311,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4173 u112 112),(R Z7198 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1242 26),(R Z4955 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z5504 u112 112) u124 124),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3271 63),(R Z6584 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4456 u112 112),(R (R Z7319 u58 58) u88 88),(R u15 Z519 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5080 u22 22),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2514 49),(R Z5834 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3521,Z6727,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4740 u72 72) u76 76),(R (R Z7539 u40 40) u88 88),(R u79 Z742 79)⟩,⟨(R u36 Z1771 36),(R Z5202 u22 22),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6098 u58 58),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3721,(R Z6873 u58 58),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u72 72),(R Z7086 u88 88),(R u1 Z104 1)⟩,⟨Z1051,(R (R Z4894 u72 72) u112 112),(R Z7782 u44 44),Z1051⟩,⟨Z2131,(R Z5394 u22 22),Z2131,Z2131⟩,⟨Z3175,(R Z6388 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),Z4212,(R (R Z7225 u82 82) u118 118),(R u79 Z343 79)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),(R Z4995 u76 76),(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨Z2340,(R (R Z5648 u112 112) u124 124),Z2340,Z2340⟩,⟨Z3327,(R Z6626 u58 58),Z3327,Z3327⟩⟩,⟨⟨Z618,Z4502,(R (R Z7404 u40 40) u88 88),Z618⟩,⟨(R u94 Z1528 94),(R Z5100 u124 124),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2538 113),(R (R Z5864 u112 112) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3574,(R Z6755 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z759 15),(R Z4763 u72 72),(R Z7571 u40 40),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R Z5243 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z6150 u44 44),Z2859,Z2859⟩,⟨Z3765,(R (R Z6910 u40 40) u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4070 u76 76),(R Z7116 u118 118),(R u36 Z159 36)⟩,⟨Z1130,(R Z4913 u76 76),(R Z7819 u40 40),Z1130⟩,⟨Z2170,(R (R (R Z5413 u22 22) u112 112) u124 124),Z2170,Z2170⟩,⟨(R u63 Z3233 63),Z6455,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u22 22),(R (R Z7255 u82 82) u118 118),(R u1 Z415 1)⟩,⟨Z1376,(R Z5035 u76 76),Z1376,Z1376⟩,⟨Z2364,(R (R Z5703 u112 112) u124 124),Z2364,Z2364⟩,⟨Z3432,(R Z6667 u118 118),Z3432,Z3432⟩⟩,⟨⟨Z680,(R Z4545 u124 124),(R Z7467 u58 58),Z680⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5142,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6003 u40 40),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3620,(R Z6794 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4786 u22 22) u72 72),(R (R Z7626 u44 44) u58 58),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1959 102),(R Z5296 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2947 113),(R Z6195 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,(R (R Z6958 u58 58) u88 88),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z6975 u40 40),(R u1 Z6 1)⟩,⟨(R Z887 u22 22),(R (R Z4793 u22 22) u72 72),(R Z7647 u44 44),(R Z887 u22 22)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5303 u112 112),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2958 113),(R (R Z6207 u40 40) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4080 u76 76),(R Z7140 u44 44),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1155,(R Z4918 u76 76),(R (R Z7829 u40 40) u58 58),Z1155⟩,⟨Z2175,Z5431,Z2175,Z2175⟩,⟨(R u63 Z3239 63),(R Z6476 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4300 u22 22) u112 112),(R Z7261 u82 82),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5043 u76 76) u112 112),Z1390,Z1390⟩,⟨(R u102 Z2379 102),Z5727,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3445,(R Z6675 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R Z694 u30 30),Z4552,(R Z7478 u58 58),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6015,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,Z6806,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R (R Z7020 u40 40) u118 118),(R u65 Z30 65)⟩,⟨Z964,(R Z4827 u72 72),Z7674,Z964⟩,⟨Z2015,(R Z5324 u22 22),Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R Z6267 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4140,(R (R Z7174 u82 82) u88 88),(R u65 Z232 65)⟩,⟨Z1199,(R (R Z4941 u22 22) u76 76),Z1199,Z1199⟩,⟨(R Z2214 u44 44),Z5481,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3259 127),(R Z6563 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4356 u112 112),(R (R Z7282 u58 58) u82 82),(R u26 Z478 26)⟩,⟨(R u26 Z1407 26),Z5066,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5746,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,(R (R Z6712 u58 58) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z719,(R Z4718 u112 112),(R (R Z7511 u58 58) u88 88),Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5187 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6063,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3683,(R Z6847 u58 58),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u72 72),(R (R Z7052 u58 58) u82 82),(R u65 Z63 65)⟩,⟨(R Z993 u52 52),(R Z4856 u72 72),(R Z7759 u44 44),(R Z993 u52 52)⟩,⟨Z2108,(R (R Z5361 u22 22) u124 124),Z2108,Z2108⟩,⟨(R u63 Z3128 63),Z6336,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4180,(R (R (R Z7208 u40 40) u82 82) u88 88),(R u102 Z291 102)⟩,⟨Z1280,(R (R Z4964 u76 76) u124 124),Z1280,Z1280⟩,⟨Z2295,(R Z5594 u112 112),Z2295,Z2295⟩,⟨(R u127 Z3294 127),(R Z6599 u58 58),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4472,(R Z7342 u58 58),(R u79 Z555 79)⟩,⟨(R Z1469 u30 30),(R Z5085 u22 22),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2527 113),(R Z5843 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3542,Z6738,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4749 u72 72) u76 76) u124 124),(R (R Z7548 u40 40) u88 88),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R Z5207 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6114 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3742,(R Z6880 u58 58),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4040 u72 72),(R (R Z7093 u88 88) u118 118),(R u65 Z126 65)⟩,⟨Z1059,(R (R (R Z4899 u72 72) u112 112) u124 124),(R Z7793 u58 58),Z1059⟩,⟨Z2141,(R Z5400 u22 22),Z2141,Z2141⟩,⟨(R (R Z3200 u30 30) u58 58),Z6402,(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨Z359,(R Z4254 u22 22),(R (R Z7231 u40 40) u82 82),Z359⟩,⟨Z1350,(R Z5001 u76 76),Z1350,Z1350⟩,⟨Z2345,(R Z5659 u112 112),Z2345,Z2345⟩,⟨Z3373,(R (R Z6635 u40 40) u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z634 15),Z4522,(R Z7422 u58 58),(R u15 Z634 15)⟩,⟨(R u94 Z1536 94),Z5122,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2548 49),(R (R Z5871 u112 112) u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,(R (R Z6763 u58 58) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4768 u22 22) u72 72),(R Z7600 u44 44),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),Z5255,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z6165 u58 58),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,⟨Z3813,(R (R Z6916 u58 58) u82 82),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z6981 u58 58),(R u1 Z18 1)⟩,⟨Z937,(R (R (R Z4797 u22 22) u72 72) u124 124),(R Z7653 u40 40),Z937⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z5308 u112 112) u124 124),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R Z3012 u124 124),(R Z6219 u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4104 u76 76),Z7148,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1174,(R Z4922 u76 76),(R Z7839 u58 58),Z1174⟩,⟨Z2179,Z5440,Z2179,Z2179⟩,⟨(R u63 Z3247 63),Z6535,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4308 u22 22) u124 124),(R Z7266 u82 82),(R u65 Z450 65)⟩,⟨(R u26 Z1395 26),(R (R Z5051 u76 76) u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2383 102),Z5733,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3455,(R (R Z6684 u44 44) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z702,Z4646,(R (R Z7494 u40 40) u88 88),Z702⟩,⟨(R Z1629 u30 30),Z5173,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z6026 u58 58),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3647,Z6821,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3943,(R (R Z7029 u44 44) u118 118),Z35⟩,⟨Z969,(R (R Z4836 u72 72) u124 124),(R (R Z7680 u44 44) u118 118),Z969⟩,⟨Z2025,(R Z5341 u22 22),Z2025,Z2025⟩,⟨(R u127 Z3062 127),Z6280,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,Z4148,(R Z7182 u82 82),Z247⟩,⟨(R Z1203 u22 22),(R (R Z4947 u22 22) u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2224,(R Z5490 u112 112),Z2224,Z2224⟩,⟨Z3264,Z6572,Z3264,Z3264⟩⟩,⟨⟨(R Z507 u76 76),Z4422,(R (R Z7288 u82 82) u118 118),(R Z507 u76 76)⟩,⟨Z1411,Z5070,Z1411,Z1411⟩,⟨(R Z2477 u44 44),(R Z5750 u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3500,Z6716,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z731 15),(R Z4732 u124 124),(R (R Z7526 u44 44) u88 88),(R u15 Z731 15)⟩,⟨Z1712,Z5191,Z1712,Z1712⟩,⟨Z2755,Z6079,Z2755,Z2755⟩,⟨Z3697,Z6859,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4006 u72 72),Z7070,(R u65 Z70 65)⟩,⟨(R u116 Z1016 116),(R Z4884 u72 72),(R Z7765 u58 58),(R u116 Z1016 116)⟩,⟨Z2113,(R Z5368 u22 22),Z2113,Z2113⟩,⟨(R u127 Z3153 127),(R Z6363 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,(R Z4184 u124 124),(R (R (R Z7213 u82 82) u88 88) u118 118),Z300⟩,⟨(R Z1286 u90 90),(R Z4984 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,Z5605,Z2318,Z2318⟩,⟨Z3318,(R Z6610 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z579,Z4488,Z7373,Z579⟩,⟨(R u94 Z1479 94),Z5090,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2531 113),(R Z5850 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3551,Z6744,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z751 79),(R Z4753 u72 72),(R Z7553 u88 88),(R u79 Z751 79)⟩,⟨Z1817,Z5214,Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z6130,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,Z6891,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u72 72),(R Z7106 u58 58),(R u65 Z130 65)⟩,⟨Z1071,(R (R Z4903 u72 72) u124 124),(R Z7807 u58 58),Z1071⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z5405 u22 22),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u94 Z3213 94),(R Z6431 u44 44),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4266 u22 22),(R (R Z7236 u82 82) u118 118),(R Z375 u40 40)⟩,⟨Z1363,(R Z5007 u76 76),Z1363,Z1363⟩,⟨Z2351,(R Z5685 u124 124),Z2351,Z2351⟩,⟨Z3380,(R (R Z6647 u40 40) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z648 79),Z4532,(R Z7429 u44 44),(R u79 Z648 79)⟩,⟨(R u94 Z1546 94),Z5126,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2575 113),(R Z5963 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,(R Z6772 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z768 15),(R Z4773 u72 72),(R Z7611 u58 58),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),(R Z5264 u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2912,(R Z6170 u82 82),Z2912,Z2912⟩,⟨Z3823,(R Z6941 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R Z6999 u118 118),(R u65 Z22 65)⟩,⟨Z941,(R Z4802 u72 72),(R Z7659 u58 58),Z941⟩,⟨(R Z2001 u40 40),(R Z5312 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3016 u90 90),(R (R Z6229 u58 58) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4116 u76 76) u124 124),(R (R Z7157 u40 40) u58 58),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z4930 u76 76),(R (R (R Z7848 u44 44) u58 58) u118 118),(R Z1180 u88 88)⟩,⟨Z2183,(R Z5450 u112 112),Z2183,Z2183⟩,⟨(R u127 Z3251 127),(R Z6543 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4320,(R (R Z7271 u58 58) u82 82),(R u26 Z462 26)⟩,⟨Z1399,(R Z5055 u76 76),Z1399,Z1399⟩,⟨Z2393,Z5737,Z2393,Z2393⟩,⟨Z3462,(R Z6694 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z708,(R Z4680 u112 112),(R Z7502 u88 88),Z708⟩,⟨(R u94 Z1645 94),Z5177,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z6034 u82 82),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3660,(R Z6827 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3976 u72 72) u76 76),(R (R Z7039 u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z973,(R (R Z4845 u72 72) u112 112),(R (R Z7687 u58 58) u118 118),Z973⟩,⟨(R u102 Z2059 102),(R (R Z5348 u22 22) u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z6292 u58 58),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4168,(R (R Z7188 u82 82) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1235,(R (R Z4951 u22 22) u76 76),Z1235,Z1235⟩,⟨Z2240,Z5496,Z2240,Z2240⟩,⟨(R u63 Z3268 63),Z6580,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4440,(R Z7310 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1425,(R Z5075 u22 22),Z1425,Z1425⟩,⟨(R u49 Z2510 49),(R Z5824 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3510,(R Z6724 u40 40),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4736 u72 72) u76 76),(R (R Z7532 u40 40) u88 88),(R u15 Z737 15)⟩,⟨(R Z1762 u100 100),(R Z5197 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6087,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3710,(R (R Z6867 u40 40) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4024 u72 72),(R Z7082 u88 88),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R Z4888 u72 72),(R Z7778 u40 40),(R Z1045 u22 22)⟩,⟨Z2122,(R Z5372 u22 22),Z2122,Z2122⟩,⟨(R u127 Z3164 127),(R (R Z6376 u40 40) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4192 u22 22),(R Z7221 u82 82),(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),(R Z4990 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2331,(R Z5639 u112 112),Z2331,Z2331⟩,⟨Z3324,Z6615,Z3324,Z3324⟩⟩,⟨⟨(R Z589 u44 44),Z4496,(R Z7387 u58 58),(R Z589 u44 44)⟩,⟨(R u94 Z1483 94),Z5097,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2535 113),(R Z5859 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3566,(R (R Z6750 u82 82) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z755 79),(R Z4760 u72 72),(R (R (R Z7560 u44 44) u58 58) u88 88),(R u79 Z755 79)⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R Z5220 u124 124),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,⟨(R u127 Z2850 127),(R Z6143 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,(R Z6905 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4060 u22 22) u76 76),(R Z7111 u40 40),(R u36 Z150 36)⟩,⟨(R u94 Z1110 94),(R Z4908 u76 76),(R Z7814 u58 58),(R u94 Z1110 94)⟩,⟨Z2166,(R (R Z5410 u22 22) u124 124),Z2166,Z2166⟩,⟨(R u94 Z3222 94),(R Z6446 u58 58),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4282 u22 22),(R Z7251 u82 82),(R u1 Z408 1)⟩,⟨Z1370,(R Z5011 u76 76),Z1370,Z1370⟩,⟨Z2358,(R Z5698 u112 112),Z2358,Z2358⟩,⟨Z3395,(R Z6656 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z660 79),(R Z4540 u112 112),(R Z7454 u40 40),(R u79 Z660 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5137,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2610 49),Z5990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3617,(R Z6778 u58 58),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4782 u72 72) u124 124),(R Z7621 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1954 102),Z5287,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2940 113),(R Z6182 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,(R (R Z6954 u44 44) u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,Z7012,(R u65 Z26 65)⟩,⟨Z951,(R (R Z4809 u72 72) u112 112),(R Z7669 u40 40),Z951⟩,⟨Z2007,(R Z5320 u22 22),Z2007,Z2007⟩,⟨(R u63 Z3023 63),Z6242,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u22 22),(R (R Z7165 u44 44) u118 118),(R u65 Z221 65)⟩,⟨Z1189,(R Z4936 u76 76),Z1189,Z1189⟩,⟨Z2187,(R Z5460 u112 112),Z2187,Z2187⟩,⟨(R u127 Z3255 127),(R Z6552 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4328,(R (R (R Z7277 u40 40) u58 58) u82 82),(R u26 Z473 26)⟩,⟨Z1403,Z5060,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5742,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R Z6699 u58 58),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z714 94),Z4706,(R Z7506 u88 88),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5183 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6050,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,Z6842,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3986 u22 22) u72 72),(R Z7047 u82 82),(R u1 Z43 1)⟩,⟨Z981,(R Z4852 u72 72),(R (R Z7749 u40 40) u44 44),Z981⟩,⟨Z2102,(R Z5352 u22 22),Z2102,Z2102⟩,⟨(R (R (R Z3097 u44 44) u52 52) u58 58),Z6316,(R (R (R Z3097 u44 44) u52 52) u58 58),(R (R (R Z3097 u44 44) u52 52) u58 58)⟩⟩,⟨⟨Z281,(R Z4174 u112 112),(R (R Z7202 u82 82) u88 88),Z281⟩,⟨Z1261,(R Z4958 u76 76),Z1261,Z1261⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z5505 u112 112),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u63 Z3272 63),Z6587,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4462 u124 124),(R Z7331 u58 58),(R u15 Z524 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5081 u22 22),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2518 49),(R Z5837 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3522,(R Z6729 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4744 u72 72) u76 76),(R (R Z7541 u44 44) u88 88),(R u79 Z743 79)⟩,⟨(R u36 Z1772 36),(R Z5203 u22 22),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2806,(R Z6099 u58 58),Z2806,Z2806⟩,⟨Z3722,(R Z6874 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4032 u72 72),(R (R Z7088 u40 40) u88 88),(R u65 Z115 65)⟩,⟨Z1052,(R Z4895 u72 72),(R Z7787 u44 44),Z1052⟩,⟨Z2133,(R (R Z5395 u22 22) u124 124),Z2133,Z2133⟩,⟨Z3177,(R (R Z6394 u88 88) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),Z4224,(R (R Z7226 u58 58) u82 82),(R u79 Z344 79)⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),(R Z4997 u76 76),(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨Z2341,(R Z5649 u112 112),Z2341,Z2341⟩,⟨Z3328,(R Z6627 u58 58),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z619 15),(R Z4506 u124 124),(R Z7405 u88 88),(R u15 Z619 15)⟩,⟨(R u94 Z1529 94),Z5101,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2539 113),(R Z5865 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3575,(R (R Z6757 u40 40) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4764 u72 72) u112 112),(R Z7577 u58 58),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z5245 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2863,(R Z6152 u44 44),Z2863,Z2863⟩,⟨Z3769,(R Z6911 u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4072 u76 76),(R Z7117 u58 58),(R u36 Z160 36)⟩,⟨Z1133,(R Z4914 u76 76),(R (R Z7822 u40 40) u58 58),Z1133⟩,⟨Z2171,(R (R Z5414 u22 22) u112 112),Z2171,Z2171⟩,⟨(R u63 Z3234 63),Z6460,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u22 22),(R (R Z7256 u58 58) u82 82),(R u1 Z426 1)⟩,⟨Z1381,(R Z5037 u76 76),Z1381,Z1381⟩,⟨Z2367,(R Z5704 u112 112),Z2367,Z2367⟩,⟨Z3433,(R Z6670 u58 58),Z3433,Z3433⟩⟩,⟨⟨Z686,(R Z4546 u124 124),(R (R Z7469 u40 40) u44 44),Z686⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5143,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6007,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3632,(R Z6796 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4787 u22 22) u72 72),(R Z7629 u58 58),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1961 102),Z5297,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2952 113),(R Z6199 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3858,Z6959,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36113 ok36113)
