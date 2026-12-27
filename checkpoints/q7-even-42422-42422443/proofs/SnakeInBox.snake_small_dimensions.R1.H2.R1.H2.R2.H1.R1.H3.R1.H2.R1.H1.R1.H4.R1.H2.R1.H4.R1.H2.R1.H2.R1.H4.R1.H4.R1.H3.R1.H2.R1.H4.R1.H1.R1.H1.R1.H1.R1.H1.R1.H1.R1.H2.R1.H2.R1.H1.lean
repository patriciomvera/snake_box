import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963849490866176016) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 102262634971194) (lf 7046897705) (lf 7046897705)) (node (lf 12470404365078690807826) (lf 882806686598234120) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1056887)) (node (node (lf 13624500363) (lf 83570937298968) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 8265123247394833252438) (lf 134702859460787) (lf 134702859460787)) (node (lf 1826911) (lf 101160975794196) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 10182836929063844724740) (lf 1134992876326813724) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150619963546) (lf 134148203995156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15503777959) (lf 846770195682263082) (lf 15503777959) (lf 15503777959)) (lf 3277139)) (node (node (lf 86441664369572614215221262) (lf 1671232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 1004413780866187334) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577880275) (lf 107758045757508) (lf 16577880275) (lf 16577880275)) (lf 109964250251288))) (node (node (node (lf 1204363) (lf 900822189719633936) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 117661435084864) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587207) (lf 107757508788232) (lf 48934106587207) (lf 48934106587207)) (lf 1958079)) (node (node (lf 112710479126669) (lf 9298122867041077215256) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 105015708942344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 5906235412) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 14429905047) (lf 100059853537320) (lf 14429905047) (lf 14429905047)) (node (lf 103916332548252) (lf 1044957720237375526) (lf 103916332548252) (lf 103916332548252)) (node (lf 131957033566408) (lf 9002902918560800620594) (lf 131957033566408) (lf 131957033566408)) (lf 3408225)) (node (node (lf 2214830105) (lf 13826097230) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 134148203995216) (lf 1663051) (lf 1663051)) (lf 139104664461493) (lf 1638563))) (node (node (node (lf 13154484357) (lf 8265105194513416765456) (lf 13154484357) (lf 13154484357)) (node (lf 32439150206995) (lf 1008919579651211342) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526963769369) (lf 1098955282677137420) (lf 66526963769369) (lf 66526963769369)) (lf 3162371)) (node (node (lf 11745239183) (lf 10469507100) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023605) (lf 122604941901836) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 828753596270444582) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 1269787) (lf 117661435084840) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 1099000916571226162) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1639378441399517284) (lf 882806689282687032) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195245)) (node (node (lf 1368227) (lf 131956025983066) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 134155384815704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528305946681) (lf 1135009371618508858))) (node (node (node (lf 9740061023700435124228) (lf 102264782405656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 1080977173957705806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794253) (lf 1044912086343942156) (lf 1794253) (lf 1794253)) (lf 3326217)) (node (node (lf 1204243) (lf 837755300651417628) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 107764957872148) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 945847186716491814) (lf 15638241477) (lf 15638241477)) (lf 3260743)) (node (node (lf 10478020867438799962132) (lf 138550545711156) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758963909) (lf 1044938474622804028) (lf 13758963909) (lf 13758963909)) (node (lf 62129722695761) (lf 9002893916859104002108) (lf 62129722695761) (lf 62129722695761)) (lf 3449251)) (node (node (lf 10847144907794660253702) (lf 927851486481334324) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1071978770998050958) (lf 134148203380744) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846250203) (lf 1135039058432458864)))) (node (node (node (node (lf 155655) (lf 9664200720) (lf 155655) (lf 155655)) (node (lf 1342130966965370923) (lf 1008916280176803898) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16309215443) (lf 1044936275599491080) (lf 16309215443) (lf 16309215443)) (lf 115457138689183988937637950)) (node (node (lf 15944059559941) (lf 981894680130830360) (lf 15944059559941) (lf 15944059559941)) (node (lf 134153036562613) (lf 1080987063925211232) (lf 134153036562613) (lf 134153036562613)) (node (lf 778319) (lf 891816085010481172) (lf 778319) (lf 778319)) (lf 3473695)) (node (node (lf 5838675991) (lf 12482723880) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 1004400584578973734) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642281) (lf 1044928579018293290) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 1564833) (lf 15033172032) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 1098987168514957382) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16309182643) (lf 945863679793578052) (lf 16309182643) (lf 16309182643)) (lf 837759151358033948))) (node (node (node (lf 7158066364012550996100) (lf 112163608985616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 1135030259721961536) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 111056580591624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658067569)) (node (node (lf 918820095555379338) (lf 1008889887468552216) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515577) (lf 122608700391432) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 134148203937812) (lf 942187) (lf 942187)) (lf 3457327)) (node (node (lf 48929945329673) (lf 13422297128) (lf 48929945329673) (lf 48929945329673)) (node (lf 138551150149788) (lf 1099000915765919782) (lf 138551150149788) (lf 138551150149788)) (node (lf 7315742763) (lf 1098976173398622258) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 2214797329) (lf 16107798640) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 122609640079442) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2023543) (lf 13825761358))) (node (node (node (lf 2617319431) (lf 8264843990133075312664) (lf 2617319431) (lf 2617319431)) (node (lf 11289920815357093109778) (lf 1008923977697722454) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1549304248956297240) (lf 8560036924712169029644) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3252619)) (node (node (lf 11745222791) (lf 117658213859356) (lf 11745222791) (lf 11745222791)) (node (lf 35737953443865) (lf 76972189941772) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 828753598149492774) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 10537361547) (lf 11677466670) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1004411580903374904) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 101160975990840) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 6778429481) (lf 16107110512) (lf 6778429481) (lf 6778429481)) (node (lf 112713566560397) (lf 134153237332076) (lf 112713566560397) (lf 112713566560397)) (lf 113643491687329514818043960) (lf 13691846851))) (node (node (node (lf 2885787659) (lf 113259898847256) (lf 2885787659) (lf 2885787659)) (node (lf 3557187605) (lf 1080981572004216918) (lf 3557187605) (lf 3557187605)) (node (lf 14698520733) (lf 91264834125844) (lf 14698520733) (lf 14698520733)) (lf 3326221)) (node (node (lf 5570256915) (lf 1080949679992602652) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 122609103093780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 1098969576328790054) (lf 7047274567) (lf 7047274567)) (lf 3195211)) (node (node (lf 103914386186381) (lf 123157516910646) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369609413) (lf 107758515519556) (lf 15369609413) (lf 15369609413)) (node (lf 17248952553) (lf 8560199080687033729084) (lf 17248952553) (lf 17248952553)) (lf 3219847)) (node (node (lf 127005875364007) (lf 1135017069340753972) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 91265370996744) (lf 53331750412305) (lf 53331750412305)) (lf 2072701) (lf 684626312492679184)))) (node (node (node (node (lf 1138821) (lf 117657408552976) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 9298239979323086733370) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309182611) (lf 891816085010481160) (lf 16309182611) (lf 16309182611)) (lf 2105567)) (node (node (lf 1206980094371930122) (lf 963882480644571160) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 93696104730989123407757334) (lf 105015709261880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 1044938474622779412) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 10268893331) (lf 13825065000) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 1004406082137194534) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044840) (lf 9002839868166017318962) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277145)) (node (node (lf 1564827) (lf 1671368) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 122609103208522) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727597867061) (lf 1044946171204337738) (lf 68727597867061) (lf 68727597867061)) (lf 1335336))) (node (node (node (lf 4630585349) (lf 1080973871396290576) (lf 4630585349) (lf 4630585349)) (node (lf 16174669969) (lf 117661436018774) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951430) (lf 7248412680) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658034785)) (node (node (lf 5301739535) (lf 837755296490520604) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558569) (lf 122609640030216) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 6936741474914936373286) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 84628054252200188107210772) (lf 13691846696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516151) (lf 1098983323848310826) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 7453331383668640809016) (lf 16846250187) (lf 16846250187)) (lf 3309923)) (node (node (lf 6509830161) (lf 131955220676686) (lf 6509830161) (lf 6509830161)) (node (lf 113813212455051) (lf 1099000918718709842) (lf 113813212455051) (lf 113813212455051)) (lf 7986667575) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 109961363652632) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 1080987069293920352) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765696389844702937114) (lf 828739303156154380) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326211)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (node (lf 94300641405253634983526424) (lf 105014500835348) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 860261) (lf 846767995316830246) (lf 860261) (lf 860261)) (lf 3195205)) (node (node (lf 14698373275) (lf 11677925422) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 101161445818424) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 1044936275599753272) (lf 16175194319) (lf 16175194319)) (lf 3506545)) (node (node (lf 1315106070263562244) (lf 1135002771931004974) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1695823) (lf 828739301008310280) (lf 1695823) (lf 1695823)) (lf 8389615707) (lf 13423370360))) (node (node (node (lf 5033517067) (lf 131951596797976) (lf 5033517067) (lf 5033517067)) (node (lf 3825639445) (lf 1080987069562355808) (lf 3825639445) (lf 3825639445)) (node (lf 1843357) (lf 1098971775351734292) (lf 1843357) (lf 1843357)) (lf 3293461)) (node (node (lf 12013756563) (lf 1008916278163537948) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 122609640030228) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040927463) (lf 801734197529428010) (lf 16040927463) (lf 16040927463)) (lf 3539279)) (node (node (lf 10805813389) (lf 13423296570) (lf 10805813389) (lf 10805813389)) (node (lf 47834057990151) (lf 107758515585092) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 1098981670956695612) (lf 7852679219) (lf 7852679219)) (lf 3441021)) (node (node (lf 1035927981061849222) (lf 8265123228703135580212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256791076880) (lf 846770192460890120) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16980599029) (lf 6641530507245635469328)))) (node (node (node (node (lf 1138823) (lf 810727102059282448) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 123158724870208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443400389) (lf 103359999082504) (lf 16443400389) (lf 16443400389)) (lf 2023663)) (node (node (lf 112709673787531) (lf 7896134288639582126104) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107859607) (lf 127558314950719) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450596896) (lf 1098986069003108372) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326245)) (node (node (lf 12282159251) (lf 16107044904) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 945860936248999974) (lf 68723570810909) (lf 68723570810909)) (node (lf 131957033582820) (lf 9002857882564526833714) (lf 131957033582820) (lf 131957033582820)) (lf 3490139)) (node (node (lf 1826967) (lf 15034024032) (lf 1826967) (lf 1826967)) (node (lf 127556839325892) (lf 6376063056) (lf 127556839325892) (lf 127556839325892)) (node (lf 16980549875) (lf 134148204101712) (lf 16980549875) (lf 16980549875)) (lf 12080930868))) (node (node (node (lf 172037) (lf 1008918476381487120) (lf 172037) (lf 172037)) (node (lf 16107552912) (lf 13691846776) (lf 16107552912) (lf 16107552912)) (node (lf 9076798001593970114710) (lf 127550597431304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657838145)) (node (node (lf 5301723143) (lf 1134992876326158364) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136297) (lf 7248535560) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 9002812839971183280166) (lf 1990887) (lf 1990887)) (lf 3277113)) (node (node (lf 101165808427158) (lf 131954818023464) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564847) (lf 1004411580500721714) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408036) (lf 9002857885863061717048) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260777)) (node (node (lf 10805780625) (lf 131955757547606) (lf 10805780625) (lf 10805780625)) (node (lf 129206509461643) (lf 7248535640) (lf 129206509461643) (lf 129206509461643)) (lf 16577781943) (lf 1597560))) (node (node (node (lf 891803995751956615) (lf 83570937102360) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 6863008549520194945170) (lf 138551887888504) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16846119115) (lf 882782498147827724) (lf 16846119115) (lf 16846119115)) (lf 3178761)) (node (node (lf 10035389081661512728584) (lf 8264952078723155656732) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717040857240) (lf 122607492284436) (lf 101717040857240) (lf 101717040857240)) (node (lf 7852564549) (lf 882796791798988838) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 33537051025429) (lf 13423247412) (lf 33537051025429) (lf 33537051025429)) (node (lf 178125514752004) (lf 1099000916973879352) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911055) (lf 882808886426894396) (lf 16040911055) (lf 16040911055)) (lf 3309941)) (node (node (lf 30239724199943) (lf 109963242897460) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717255) (lf 1044912086343319560) (lf 131405532717255) (lf 131405532717255)) (lf 16980599003) (lf 1008926174237950042))) (node (node (node (lf 13624254603) (lf 819738699360550936) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299797) (lf 8043744299713359953998) (lf 64325524299797) (lf 64325524299797)) (node (lf 1679517) (lf 1044932977064558612) (lf 1679517) (lf 1679517)) (lf 3424537)) (node (node (lf 29139004497941) (lf 112160655999004) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260044443) (lf 127558314950676) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911047) (lf 828755795830571050) (lf 16040911047) (lf 16040911047)) (lf 3342673)) (node (node (lf 270363) (lf 131953878499386) (lf 270363) (lf 270363)) (node (lf 12027736550504384708614) (lf 107759388057668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577896691) (lf 891820483728162884) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 7046766631) (lf 112163609296950) (lf 7046766631) (lf 7046766631)) (node (lf 63228026216531) (lf 97861903990792) (lf 63228026216531) (lf 63228026216531)) (lf 141304224719037) (lf 9664004112))))) (node (node (node (node (node (lf 90117) (lf 1008885487810969616) (lf 90117) (lf 90117)) (node (lf 7046766601) (lf 1135009369000771642) (lf 7046766601) (lf 7046766601)) (node (lf 12470512451469747699730) (lf 909828284765110280) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1056863)) (node (node (lf 7453250302387237781643) (lf 112163609051160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859493557) (lf 981902374564741206) (lf 134702859493557) (lf 134702859493557)) (node (lf 794719) (lf 1044936275599491092) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 10182836931262867980292) (lf 11677319208) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227823600260169882) (lf 134155384815636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 882798990822244394) (lf 1908841) (lf 1908841)) (lf 3293523)) (node (node (lf 1319067) (lf 13825065024) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 1004418178912763974) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880243) (lf 1044942872669454404) (lf 16577880243) (lf 16577880243)) (lf 1008913529116033048))) (node (node (node (lf 1335435) (lf 109960826978320) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 123158993305664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254355) (lf 107758045659144) (lf 65426915254355) (lf 65426915254355)) (lf 9445859000902036996286)) (node (node (lf 112710479093893) (lf 8265123213309972791320) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 105015977410568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 127550328799252) (lf 876647) (lf 876647)) (lf 3244331)) (node (node (lf 1253401) (lf 100063611633704) (lf 1253401) (lf 1253401)) (node (lf 138551150198964) (lf 105014501408806) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925227) (lf 1044932977064804402) (lf 1925227) (lf 1925227)) (lf 3440993)) (node (node (lf 2214830097) (lf 14362968150) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 134155384815696) (lf 50033081278475) (lf 50033081278475)) (lf 16980549813) (lf 1638595))) (node (node (node (lf 1105927) (lf 8855401004873196158992) (lf 1105927) (lf 1105927)) (node (lf 63225878454323) (lf 1080977173689270350) (lf 63225878454323) (lf 63225878454323)) (node (lf 1549304248956297302) (lf 6789149493632830849036) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3187075)) (node (node (lf 13892722831) (lf 13423050780) (lf 13892722831) (lf 13892722831)) (node (lf 31339638497305) (lf 1004393985764278284) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990851) (lf 7748461264554416341030) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 3959660571) (lf 123158993305640) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 1004406083345154104) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1639378441600868452) (lf 891813887195267128) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244397)) (node (node (lf 1400995) (lf 131956428636256) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 127558314983528) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66527500640313) (lf 138549404860480))) (node (node (node (lf 9740061028098481635332) (lf 10201071640) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482805) (lf 113263388852302) (lf 1482805) (lf 1482805)) (node (lf 2072795) (lf 76973062422540) (lf 2072795) (lf 2072795)) (lf 3178765)) (node (node (lf 3422724115) (lf 109961632284700) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232299) (lf 107758515421204) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443547845) (lf 91265371340838) (lf 16443547845) (lf 16443547845)) (lf 3293511)) (node (node (lf 10478020867438799962124) (lf 102266795671606) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 112713432342661) (lf 1004411581708681284) (lf 112713432342661) (lf 112713432342661)) (node (lf 70926084186193) (lf 891816086218522684) (lf 70926084186193) (lf 70926084186193)) (lf 3506553)) (node (node (lf 10847144912192706764806) (lf 963880283500363828) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1071978770998018190) (lf 828753594659684360) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846250171) (lf 5756068777307456864272)))) (node (node (node (node (lf 155659) (lf 13422952464) (lf 155659) (lf 155659)) (node (lf 1342130966160039946) (lf 1135017069743407162) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14430134419) (lf 101162317971464) (lf 14430134419) (lf 14430134419)) (lf 2105595)) (node (node (lf 9887580933094851559428) (lf 1008916277895102488) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 14965792776) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 909830483788398612) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 5838659603) (lf 524328) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 860288695038050342) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196226605860044900) (lf 1098971775352045610) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490135)) (node (node (lf 1826977) (lf 16107044928) (lf 1826977) (lf 1826977)) (node (lf 7896134315035445444742) (lf 1099000917913403462) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224480056519836713138) (lf 107759388000324) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620667170844))) (node (node (node (lf 872488965) (lf 927851484065415184) (lf 872488965) (lf 872488965)) (node (lf 11745419407) (lf 1135039055815114816) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 1044946171204288520) (lf 135804116164807) (lf 135804116164807)) (lf 8658067553)) (node (node (lf 918820095354028164) (lf 9298167903037351002136) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558581) (lf 122608834625544) (lf 35737953558581) (lf 35737953558581)) (node (lf 13060808272824844976194) (lf 1099005860212703252) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3522863)) (node (node (lf 48932092846101) (lf 13690732584) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 93464864358442) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 9003056040948131495986) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 4362346521) (lf 1671288) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 1044950569250971730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147495) (lf 13826023502))) (node (node (node (lf 4764803079) (lf 10200875032) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357227327506) (lf 117661166927958) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1794139) (lf 765688908372852748) (lf 1794139) (lf 1794139)) (lf 3285391)) (node (node (lf 13892706439) (lf 123155772080156) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 105012756414476) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315726437) (lf 9002839861568947552294) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 12550643867) (lf 13423198254) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 945860937456959544) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 101162318168120) (lf 7449731119) (lf 7449731119)) (lf 3375473)) (node (node (lf 160532187643908) (lf 138554572243056) (lf 160532187643908) (lf 160532187643908)) (node (lf 13758980237) (lf 134148204101727) (lf 13758980237) (lf 13758980237)) (lf 113643749955258445145505848) (lf 117661167542358))) (node (node (node (lf 5033271307) (lf 117657945423896) (lf 5033271307) (lf 5033271307)) (node (lf 7852171315) (lf 117661435363414) (lf 7852171315) (lf 7852171315)) (node (lf 16980336797) (lf 1098969576328445972) (lf 16980336797) (lf 16980336797)) (lf 3457297)) (node (node (lf 5570453523) (lf 85769960554524) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 6375997460) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 1044926379995103270) (lf 7047274535) (lf 7047274535)) (lf 3244363)) (node (node (lf 10537361549) (lf 131953610063926) (lf 10537361549) (lf 10537361549)) (node (lf 15369543813) (lf 945863686705791044) (lf 15369543813) (lf 15369543813)) (node (lf 140753663541480) (lf 103359999246396) (lf 140753663541480) (lf 140753663541480)) (lf 3375485)) (node (node (lf 819750800901554310) (lf 963882482523619380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434513) (lf 1044926379994693640) (lf 62127843434513) (lf 62127843434513)) (lf 68727329366077) (lf 8264825971336519286800)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (node (lf 129204361715851) (lf 1135009369001230394) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 909830483788398600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105535)) (node (node (lf 1206980094170578948) (lf 1008918476918358040) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107957927) (lf 107764958093380) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 103361341259796) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 10268893319) (lf 14362001448) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977629) (lf 1004410480183771174) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860028456) (lf 7231970451485188653106) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3342681)) (node (node (lf 1826971) (lf 13826064462) (lf 1826971) (lf 1826971)) (node (lf 128106595147973) (lf 1044957722653294666) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528306044981) (lf 7248478288) (lf 66528306044981) (lf 66528306044981)) (lf 548904))) (node (node (node (lf 1409392645) (lf 109960827437072) (lf 1409392645) (lf 1409392645)) (node (lf 1425552) (lf 119860459274330) (lf 1425552) (lf 1425552)) (node (lf 999917328870719638) (lf 134148203872264) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034753)) (node (node (lf 3154239499) (lf 85766202261532) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558553) (lf 14965997576) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 765703201487142950) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 84628054252200188107210760) (lf 113263120072744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 860288695843356722) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 846777890921480248) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 6510092321) (lf 13825409102) (lf 6510092321) (lf 6510092321)) (node (lf 129206375243915) (lf 127550328922200) (lf 129206375243915) (lf 129206375243915)) (lf 16577880279) (lf 15033983072))) (node (node (node (lf 11208417415) (lf 112160386908184) (lf 11208417415) (lf 11208417415)) (node (lf 133603213615283) (lf 123158725066848) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698569931) (lf 8560136003903971360780) (lf 14698569931) (lf 14698569931)) (lf 3416479)) (node (node (lf 44531361898505) (lf 900818891990007836) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107974297) (lf 122606686879764) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852630117) (lf 8560136018197622521894) (lf 7852630117) (lf 7852630117)) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 100067638165556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 122607895248952) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 101162318233656) (lf 16175194287) (lf 16175194287)) (lf 3178869)) (node (node (lf 160535408967684) (lf 9297978767246163886132) (lf 160535408967684) (lf 160535408967684)) (node (lf 44535523139655) (lf 846753699786227720) (lf 44535523139655) (lf 44535523139655)) (lf 8389615675) (lf 1008919577168183374))) (node (node (node (lf 9597722763) (lf 10201530392) (lf 9597722763) (lf 9597722763)) (node (lf 7852204085) (lf 123158993502304) (lf 7852204085) (lf 7852204085)) (node (lf 16980385997) (lf 846774590507466772) (lf 16980385997) (lf 16980385997)) (lf 3326229)) (node (node (lf 14161240211) (lf 109961632743452) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393243) (lf 12818513940) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577798375) (lf 9002812842170206535722) (lf 16577798375) (lf 16577798375)) (lf 3211601)) (node (node (lf 12684894365) (lf 13691732026) (lf 12684894365) (lf 12684894365)) (node (lf 12027736550504854511682) (lf 122608700555332) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986896979) (lf 1044938474623008828) (lf 7986896979) (lf 7986896979)) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 9298167918430513791028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271052884099088) (lf 93463857414152) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139105067245757) (lf 702640711002193936)))) (node (node (node (node (lf 1204359) (lf 900818891184701456) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 13422755904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2007237) (lf 1044938474622779400) (lf 2007237) (lf 2007237)) (lf 2023647)) (node (node (lf 112710479093899) (lf 8043708241229526974488) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669479) (lf 12817956872) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471083827036192) (lf 108857020432404) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162407)) (node (node (lf 14429642899) (lf 983080) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665309) (lf 1004418176765280294) (lf 103916399665309) (lf 103916399665309)) (node (lf 1080992019110461640) (lf 882803388868755506) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539291)) (node (node (lf 1564815) (lf 16107765872) (lf 1564815) (lf 1564815)) (node (lf 127556839325892) (lf 14965997648) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104664576181) (lf 127550597431384) (lf 139104664576181) (lf 139104664576181)) (lf 12215148598))) (node (node (node (lf 4630683653) (lf 1080976070419546128) (lf 4630683653) (lf 4630683653)) (node (lf 16107552912) (lf 138552156946556) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769431) (lf 846753699786293260) (lf 66526963769431) (lf 66526963769431)) (lf 17249050865)) (node (node (lf 5301985295) (lf 95667980976156) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 134153237331976) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 6936804525309719674918) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 12349284502) (lf 13422755880) (lf 12349284502) (lf 12349284502)) (node (lf 11806208975238779568160) (lf 105015306551346) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314408036) (lf 882806687403638840) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309929)) (node (node (lf 15100813465) (lf 14362280022) (lf 15100813465) (lf 15100813465)) (node (lf 129207314768011) (lf 14966161496) (lf 129207314768011) (lf 129207314768011)) (lf 16577650871) (lf 16912769148))) (node (node (node (lf 22541666230281) (lf 95667712540696) (lf 22541666230281) (lf 22541666230281)) (node (lf 8929061901273753084066) (lf 963883583645859918) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698504347) (lf 76971720179724) (lf 14698504347) (lf 14698504347)) (lf 3211529)) (node (node (lf 9731956877) (lf 900822190524940316) (lf 9731956877) (lf 9731956877)) (node (lf 12416630936) (lf 105015708942356) (lf 12416630936) (lf 12416630936)) (node (lf 958565) (lf 882796792335859750) (lf 958565) (lf 958565)) (lf 3162439)) (node (node (lf 18143888187405) (lf 117659824472116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 103360469008444) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 882808886963765308) (lf 16040911023) (lf 16040911023)) (lf 3252619)) (node (node (lf 56628540203047) (lf 112162266153012) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 101158828015624) (lf 113813078204559) (lf 113813078204559)) (lf 16980598971) (lf 1008926176385433690))) (node (node (node (lf 11476787339) (lf 819738703118647320) (lf 11476787339) (lf 11476787339)) (node (lf 7852171285) (lf 8265105228598277226574) (lf 7852171285) (lf 7852171285)) (node (lf 2072733) (lf 1098976173398310932) (lf 2072733) (lf 2072733)) (lf 3490073)) (node (node (lf 29138736029701) (lf 1135019266753396764) (lf 29138736029701) (lf 29138736029701)) (node (lf 7010609527555859234970) (lf 7248535572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911015) (lf 7231970447087142141994) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 221207) (lf 12483231802) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 1098986074036666436) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846332147) (lf 891820484265033796) (lf 16846332147) (lf 16846332147)) (lf 10939924496)) (node (node (lf 31338833174537) (lf 109963645550650) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 97862440861704) (lf 50033618214931) (lf 50033618214931)) (lf 17249050813) (lf 79169132494864))))) (node (node (node (node (node (lf 155653) (lf 1134986279256391696) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 927851486883987514) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668770955282) (lf 101160438923272) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1007735)) (node (node (lf 1155085) (lf 927851484602286104) (lf 1155085) (lf 1155085)) (node (lf 134152768102578) (lf 8855446079352376918102) (lf 134152768102578) (lf 134152768102578)) (node (lf 778331) (lf 1098979471933243412) (lf 778331) (lf 778331)) (lf 3359007)) (node (node (lf 1677910023) (lf 12080021544) (lf 1677910023) (lf 1677910023)) (node (lf 1548349) (lf 1004396186532397094) (lf 1548349) (lf 1548349)) (node (lf 66528037642343) (lf 882798991359115306) (lf 66528037642343) (lf 66528037642343)) (lf 3342675)) (node (node (lf 1319063) (lf 14362001472) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 122608834773062) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 107759387934788) (lf 16846315731) (lf 16846315731)) (lf 107212585238552))) (node (node (node (lf 1597579) (lf 112159850233872) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 131955086458944) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 108857020432392) (lf 48934106488855) (lf 48934106488855)) (lf 2105473)) (node (node (lf 702640716170477700) (lf 8855419023669752184856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651826838) (lf 107764957872136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 7248412692) (lf 942183) (lf 942183)) (lf 3309867)) (node (node (lf 13745439023113) (lf 102258876825640) (lf 13745439023113) (lf 13745439023113)) (node (lf 1135011022429913244) (lf 1098983323579875366) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449976939) (lf 97863783284786) (lf 7449976939) (lf 7449976939)) (lf 3473761)) (node (node (lf 4362346525) (lf 14631403610) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 115461539430482) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16443547829) (lf 1671331))) (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357227335731) (lf 113263120416846) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1549291054346977304) (lf 747674509326467084) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3195139)) (node (node (lf 11745222795) (lf 13691486236) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119913) (lf 882782499154460684) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990819) (lf 828753596807315494) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 6107144219) (lf 138552156323880) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 882810542673657912) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 9002902921859335503928) (lf 1957999) (lf 1957999)) (lf 3309933)) (node (node (lf 1466531) (lf 15033368672) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 1099005860212703327) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 113643749955258445950943288) (lf 138546787147840))) (node (node (node (lf 9740061028098951421956) (lf 13423018008) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3825639475) (lf 981902380201885782) (lf 3825639475) (lf 3825639475)) (node (lf 1794205) (lf 828753594659684372) (lf 1794205) (lf 1794205)) (lf 3244301)) (node (node (lf 5570207763) (lf 112160655540252) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 122608700391444) (lf 32439015923739) (lf 32439015923739)) (node (lf 134155989721284) (lf 1044926379995037734) (lf 134155989721284) (lf 134155989721284)) (lf 3342663)) (node (node (lf 10478020865789331144716) (lf 12214337590) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369576645) (lf 909834883244310596) (lf 15369576645) (lf 15369576645)) (node (lf 13577380161132323209296) (lf 8560181066288524214332) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539321)) (node (node (lf 10847144912193109417990) (lf 1008916279774150708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8781650092016033906830) (lf 846767993437601800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846119099) (lf 684626310882066448)))) (node (node (node (node (lf 9518817189505810874372) (lf 13691387920) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1342130966965346314) (lf 981886981401952314) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16309248211) (lf 1098979471933243400) (lf 16309248211) (lf 16309248211)) (lf 2105591)) (node (node (lf 9887580933094851559428) (lf 109961364307992) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 12818571272) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 103359462211604) (lf 1827035) (lf 1827035)) (lf 3522847)) (node (node (lf 3691175943) (lf 1638440) (lf 3691175943) (lf 3691175943)) (node (lf 33539064504349) (lf 1004403883113906214) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282160193960349040680) (lf 7231952437086679138354) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178841)) (node (node (lf 1269911) (lf 983104) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 111057050402890) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007157) (lf 1044942872938086468) (lf 2007157) (lf 2007157)) (lf 1080953531236483100))) (node (node (node (lf 1409359877) (lf 981894679593959440) (lf 1409359877) (lf 1409359877)) (node (lf 16040452263) (lf 138546787582016) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 5906235400) (lf 118211661586583) (lf 118211661586583)) (lf 8658067521)) (node (node (lf 918820095555379332) (lf 1134990677303558168) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772813353) (lf 6375997448) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892581) (lf 134148204101652) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 48930482233353) (lf 8053588008) (lf 48930482233353) (lf 48930482233353)) (node (lf 532543) (lf 105014769680426) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 1098976173398786098) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 6509830169) (lf 16913105020) (lf 6509830169) (lf 6509830169)) (node (lf 120410416455883) (lf 1044957723190165586) (lf 120410416455883) (lf 120410416455883)) (lf 8121147479) (lf 14362632278))) (node (node (node (lf 4765048839) (lf 819738698689347608) (lf 4765048839) (lf 4765048839)) (node (lf 102816619602099) (lf 1008926176720978010) (lf 102816619602099) (lf 102816619602099)) (node (lf 12765570287405265141786) (lf 801717704855011340) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293443)) (node (node (lf 13892968591) (lf 131951865233436) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 122604942458892) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 7231970444888118886438) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 12550627475) (lf 13691633710) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 101160975851576) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 1098979471933440056) (lf 16175194347) (lf 16175194347)) (lf 3457393)) (node (node (lf 160535408967720) (lf 16912449656) (lf 160535408967720) (lf 160535408967720)) (node (lf 13758931085) (lf 76967156219912) (lf 13758931085) (lf 13758931085)) (lf 113643749955257345633878072) (lf 123158725419104))) (node (node (node (lf 5033287691) (lf 119856968712216) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 1008926176989413466) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843405) (lf 846770192460890132) (lf 1843405) (lf 1843405)) (lf 3490065)) (node (node (lf 12013723795) (lf 112163609083932) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 14965932052) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449927719) (lf 91266713583654) (lf 7449927719) (lf 7449927719)) (lf 3457359)) (node (node (lf 12684861595) (lf 12214796342) (lf 12684861595) (lf 12684861595)) (node (lf 8412634141899923931268) (lf 945863680263340100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990771) (lf 1044938474622943292) (lf 1990771) (lf 1990771)) (lf 3391869)) (node (node (lf 1035927981531652258) (lf 1008918478797406260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192721) (lf 91266713174024) (lf 62128917192721) (lf 62128917192721)) (lf 14020102025499227619388) (lf 702640709391581200)))) (node (node (node (node (lf 1335429) (lf 131951059927056) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 13691846720) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728709) (lf 103359462211592) (lf 1728709) (lf 1728709)) (lf 2056439)) (node (node (lf 1206980094371930116) (lf 1080976070956417048) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 101717107957911) (lf 122609640030271) (lf 101717107957911) (lf 101717107957911)) (node (lf 70925010280529) (lf 1098981670956531732) (lf 70925010280529) (lf 70925010280529)) (lf 3260709)) (node (node (lf 12282175639) (lf 14630469672) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311925) (lf 1004411579695415334) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506789404873) (lf 7748479285549995622450) (lf 132506789404873) (lf 132506789404873)) (lf 3359067)) (node (node (lf 1237135) (lf 14362935382) (lf 1237135) (lf 1237135)) (node (lf 127556839325892) (lf 1099000918181838922) (lf 127556839325892) (lf 127556839325892)) (node (lf 13724918087124272316468) (lf 127550597431376) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 13691543592))) (node (node (node (lf 106501) (lf 1135017066924834832) (lf 106501) (lf 106501)) (node (lf 1966254) (lf 123158994157664) (lf 1966254) (lf 1966254)) (node (lf 1108007568553951382) (lf 127550328864776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8657969249)) (node (node (lf 5301723147) (lf 109961632088092) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023607) (lf 127550328922120) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 6936777503711955402790) (lf 1876131) (lf 1876131)) (lf 3473719)) (node (node (lf 101165808427158) (lf 117661166649384) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564859) (lf 1004403883919212594) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 8560136028093227171896) (lf 15772246187) (lf 15772246187)) (lf 3178857)) (node (node (lf 10805813401) (lf 138552290541646) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 127558314950744) (lf 129207314800843) (lf 129207314800843)) (lf 16577880247) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 963853888912687128) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 1135030264822464608) (lf 102816619585683) (lf 102816619585683)) (node (lf 16846119123) (lf 846753703007846412) (lf 16846119123) (lf 16846119123)) (lf 3449251)) (node (node (lf 44531361882121) (lf 918833290499489820) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717040857240) (lf 122606955347988) (lf 101717040857240) (lf 101717040857240)) (node (lf 7315693637) (lf 846767996659007526) (lf 7315693637) (lf 7315693637)) (lf 3260741)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1044940129259290680) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 1098979471933505592) (lf 16040943823) (lf 16040943823)) (lf 3195253)) (node (node (lf 1368103) (lf 7600896326860307644468) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 76971182751752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980599027) (lf 1008919579315667022))) (node (node (node (lf 10403029131) (lf 138548666662936) (lf 10403029131) (lf 10403029131)) (node (lf 4094074901) (lf 131955086524528) (lf 4094074901) (lf 4094074901)) (node (lf 16980385949) (lf 97861903990804) (lf 16980385949) (lf 16980385949)) (lf 3375385)) (node (node (lf 14161436819) (lf 1135017067730141212) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 14965997588) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 6936804527508742930474) (lf 15638257863) (lf 15638257863)) (lf 3244369)) (node (node (lf 12684861581) (lf 113262180548666) (lf 12684861581) (lf 12684861581)) (node (lf 12027664488512300269574) (lf 1044957722250641476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255332435) (lf 103361341489212) (lf 8255332435) (lf 8255332435)) (lf 3539325)) (node (node (lf 3825541159) (lf 100063611715638) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890756624) (lf 93464394285064) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16980598973) (lf 900805697044971536)))) (node (node (node (node (lf 1335431) (lf 8043591143241168617488) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 138551887888448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16376283332) (lf 103361341259784) (lf 16376283332) (lf 16376283332)) (lf 2023615)) (node (node (lf 86321394720901) (lf 8265069170114444247064) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669463) (lf 14965440520) (lf 135802102669463) (lf 135802102669463)) (node (lf 140752589668512) (lf 1098987168514752532) (lf 140752589668512) (lf 140752589668512)) (lf 3309863)) (node (node (lf 12282159239) (lf 16912449576) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021045) (lf 105014501244966) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108541542600) (lf 882803389405626418) (lf 128108541542600) (lf 128108541542600)) (lf 3318163)) (node (node (lf 1826959) (lf 1638520) (lf 1826959) (lf 1826959)) (node (lf 15570903238) (lf 127558314950736) (lf 15570903238) (lf 15570903238)) (node (lf 16443662517) (lf 1099005860212736104) (lf 16443662517) (lf 16443662517)) (lf 12483584058))) (node (node (node (lf 565253) (lf 112159850692624) (lf 565253) (lf 565253)) (node (lf 1966224) (lf 963883583377424462) (lf 1966224) (lf 1966224)) (node (lf 53332287348761) (lf 882782497342128140) (lf 53332287348761) (lf 53332287348761)) (lf 17248952545)) (node (node (lf 9731956875) (lf 98966515908636) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542185) (lf 134148203995144) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892515) (lf 7231952430489609371686) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 101165808427158) (lf 138551887888424) (lf 101165808427158) (lf 101165808427158)) (node (lf 11806492703664705601592) (lf 1044957721042681906) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639371844329750628) (lf 7748515317645549535288) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342697)) (node (node (lf 15100813457) (lf 138552827412566) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478226456770) (lf 134153237332056) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1112522164304265398) (lf 1135006070465912884))) (node (node (node (lf 79790579942186610048679940) (lf 98966247473176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8929043885775664726162) (lf 981897982155374670) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 1044912086343876620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 10805715085) (lf 8264979100320919928860) (lf 10805715085) (lf 10805715085)) (node (lf 12416614552) (lf 122607894986772) (lf 12416614552) (lf 12416614552)) (node (lf 827461) (lf 909818389563260966) (lf 827461) (lf 827461)) (lf 3211591)) (node (node (lf 33537050976269) (lf 123157382692916) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 105015977639996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040714415) (lf 8560172059089269456956) (lf 16040714415) (lf 16040714415)) (lf 3375481)) (node (node (lf 10846928735012546469894) (lf 927840484519837748) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1071978770998051014) (lf 103358119706632) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846315739) (lf 1080983768276009050))) (node (node (node (lf 11476885643) (lf 963853888912883736) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447603) (lf 8855401038958056620110) (lf 103916265447603) (lf 103916265447603)) (node (lf 16980222109) (lf 846777889042399252) (lf 16980222109) (lf 16980222109)) (lf 3375389)) (node (node (lf 83417800140907063963435012) (lf 9298167905236374257692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 14966161428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781959) (lf 846770194340085802) (lf 16577781959) (lf 16577781959)) (lf 3195219)) (node (node (lf 778267) (lf 138550948364346) (lf 778267) (lf 778267)) (node (lf 127007486189767) (lf 1098986069003329604) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443662547) (lf 909834882774548548) (lf 16443662547) (lf 16443662547)) (lf 10939990040)) (node (node (lf 57727112241161) (lf 1008908577555349562) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026183699) (lf 1098976173398310920) (lf 63228026183699) (lf 63228026183699)) (lf 16980549821) (lf 109960826781712))))) (node (node (node (node (node (lf 90119) (lf 98965710602256) (lf 90119) (lf 90119)) (node (lf 10920940896786378440712) (lf 981894682412531770) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698602707) (lf 101160975794184) (lf 14698602707) (lf 14698602707)) (lf 974959)) (node (node (lf 15944059559947) (lf 963880281621315608) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036538034) (lf 1008926171352268890) (lf 134153036538034) (lf 134153036538034)) (node (lf 778327) (lf 882808885621522452) (lf 778327) (lf 778327)) (lf 3408159)) (node (node (lf 3691192343) (lf 12214255656) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 860285396503117862) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642341) (lf 93464394596394) (lf 66528037642341) (lf 66528037642341)) (lf 3359063)) (node (node (lf 1319055) (lf 14630469696) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 1044957722384859206) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315699) (lf 1098986069003206724) (lf 16846315699) (lf 16846315699)) (lf 10940022812))) (node (node (node (lf 1335443) (lf 1008885487811166224) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 138552156323904) (lf 11745452175) (lf 11745452175)) (node (lf 47834326425623) (lf 111056043720712) (lf 47834326425623) (lf 47834326425623)) (lf 8658067577)) (node (node (lf 918813498284261508) (lf 981868289704280088) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653868811560468630) (lf 107758515421192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 134148203872276) (lf 843843) (lf 843843)) (lf 3359023)) (node (node (lf 31337759285257) (lf 1135009369000722472) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150198940) (lf 1098969576328912934) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 1098976173398556722) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 6509830173) (lf 15034056800) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 115455096979538) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1135041812513980596) (lf 1671363))) (node (node (node (lf 1543577607) (lf 702645109048705048) (lf 1543577607) (lf 1543577607)) (node (lf 11289920813158069854226) (lf 1135020369217814606) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1549304248486510616) (lf 747674509863337996) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3219847)) (node (node (lf 13892706443) (lf 113260167282716) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119897) (lf 1004411577950584844) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 8560118003799113007142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 10537361555) (lf 102266258800686) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 1004410481391730744) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 909828285704781880) (lf 7584211023) (lf 7584211023)) (lf 3342701)) (node (node (lf 3557105669) (lf 138553498501216) (lf 3557105669) (lf 3557105669)) (node (lf 13758980293) (lf 1099005867393450088) (lf 13758980293) (lf 13758980293)) (lf 113643749955258445950812216) (lf 13691846819))) (node (node (node (lf 1138699) (lf 13691453464) (lf 1138699) (lf 1138699)) (node (lf 4094074931) (lf 1008923977966157910) (lf 4094074931) (lf 4094074931)) (node (lf 16980336845) (lf 846767993437601812) (lf 16980336845) (lf 16980336845)) (lf 3293453)) (node (node (lf 5570224147) (lf 1008892084880932892) (lf 5570224147) (lf 5570224147)) (node (lf 67623924949035) (lf 122608834625556) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 91266713518118) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 10478020867438799912972) (lf 13691699254) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13490495621) (lf 107757508788287) (lf 13490495621) (lf 13490495621)) (node (lf 16175194345) (lf 909830484728037436) (lf 16175194345) (lf 16175194345)) (lf 3187075)) (node (node (lf 100617059360903) (lf 1080973873812209716) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 91264834125832) (lf 62128917192783) (lf 62128917192783)) (lf 9298289549712696230074) (lf 83572547584016)))) (node (node (node (node (lf 1106053) (lf 113259361976336) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 9298167921729048674362) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698569875) (lf 882808885621522440) (lf 14698569875) (lf 14698569875)) (lf 2105583)) (node (node (lf 1206973497100812292) (lf 927853683625541656) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93696104730989123407855638) (lf 105014501302310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 103359999082516) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 5838921751) (lf 1671208) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 860290894061338662) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196222757368004648) (lf 828760193877082162) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211609)) (node (node (lf 1269903) (lf 16912449600) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 111063492919370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727597867123) (lf 1098987168514834502) (lf 68727597867123) (lf 68727597867123)) (lf 1134996726765027356))) (node (node (node (lf 73733) (lf 1008916277358231568) (lf 73733) (lf 73733)) (node (lf 8781505959233624260750) (lf 113263389507662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 127550328799240) (lf 135804116066455) (lf 135804116066455)) (lf 8658034801)) (node (node (lf 3154255887) (lf 10469310492) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136309) (lf 115461539381256) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 6789167522324991524902) (lf 1925349) (lf 1925349)) (lf 3227955)) (node (node (lf 48932092846089) (lf 138546787123240) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 1044957720505810986) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 7231970454783723536440) (lf 16040943787) (lf 16040943787)) (lf 3195235)) (node (node (lf 4362346513) (lf 123159127523406) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 1098993765584724050) (lf 129206509478091) (lf 129206509478091)) (lf 8121147447) (lf 14631067738))) (node (node (node (lf 11208351879) (lf 83567179005976) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 119860190183514) (lf 100617462112403) (lf 100617462112403)) (node (lf 12765696389844703002650) (lf 9002812825677532119052) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 10469965852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279021593) (lf 1044957718492545036) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258181) (lf 846767994779959334) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 12550627467) (lf 123156980039726) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 105015709204536) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 945857082723811384) (lf 16175194343) (lf 16175194343)) (lf 3482023)) (node (node (lf 160535408869380) (lf 9297969756748374245422) (lf 160535408869380) (lf 160535408869380)) (node (lf 112713499443340) (lf 747674506507681800) (lf 112713499443340) (lf 112713499443340)) (lf 2056315) (lf 123158725681248))) (node (node (node (lf 5033385995) (lf 123155503644696) (lf 5033385995) (lf 5033385995)) (node (lf 4094107701) (lf 1080983771027472474) (lf 4094107701) (lf 4094107701)) (node (lf 2072801) (lf 93463857414164) (lf 2072801) (lf 2072801)) (lf 3277077)) (node (node (lf 14161207443) (lf 927851484870721564) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 115455096930324) (lf 103916399583387) (lf 103916399583387)) (node (lf 6912794663) (lf 1044926380263669798) (lf 6912794663) (lf 6912794663)) (lf 3490127)) (node (node (lf 103914654638221) (lf 12482773050) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 1004418178778546244) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 103361341423676) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 1035923583015338118) (lf 1135019268364009524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271053890756686) (lf 828755793682972680) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 14020102025499227553852) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 9664659472) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 113263120072768) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2007251) (lf 945859281344233480) (lf 2007251) (lf 2007251)) (lf 2056431)) (node (node (lf 86321394720907) (lf 112160387563544) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669491) (lf 14965997631) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450662432) (lf 107757508788244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3309861)) (node (node (lf 14429659287) (lf 15033172008) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 1004413778718703654) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789388489) (lf 8560136024794692288562) (lf 132506789388489) (lf 132506789388489)) (lf 3391835)) (node (node (lf 1564823) (lf 14631370842) (lf 1564823) (lf 1564823)) (node (lf 13490503876) (lf 115455096930384) (lf 13490503876) (lf 13490503876)) (node (lf 13724936101522781798452) (lf 1099005860212703312) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 11678277678))) (node (node (node (lf 4630618117) (lf 927853683088670736) (lf 4630618117) (lf 4630618117)) (node (lf 16107552912) (lf 131955087179888) (lf 16107552912) (lf 16107552912)) (node (lf 1108007568553853078) (lf 7248478216) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8657969217)) (node (node (lf 3154239495) (lf 112160655343644) (lf 3154239495) (lf 3154239495)) (node (lf 31339772715033) (lf 127558314950664) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 801731998506172454) (lf 1925351) (lf 1925351)) (lf 3506487)) (node (node (lf 10738671766) (lf 123158724870184) (lf 10738671766) (lf 10738671766)) (node (lf 1564855) (lf 882810542271004722) (lf 1564855) (lf 1564855)) (node (lf 1126030764498567338) (lf 846777892263657528) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211625)) (node (node (lf 10805813393) (lf 123159664394326) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 12818677848) (lf 120410416439435) (lf 120410416439435)) (lf 16577781975) (lf 1335416))) (node (node (node (lf 13356032135) (lf 1008889885857480728) (lf 13356032135) (lf 13356032135)) (node (lf 133603213598867) (lf 131954818089072) (lf 133603213598867) (lf 133603213598867)) (node (lf 14698569883) (lf 9002857861673805905932) (lf 14698569883) (lf 14698569883)) (lf 3383707)) (node (node (lf 10035389081661512728588) (lf 7600869292068403839004) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416630964) (lf 105015306240020) (lf 12416630964) (lf 12416630964)) (node (lf 893029) (lf 9002857875967457067046) (lf 893029) (lf 893029)) (lf 3293509)) (node (node (lf 15944730714125) (lf 12080119860) (lf 15944730714125) (lf 15944730714125)) (node (lf 178127595151426) (lf 1098983324787834936) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943791) (lf 7453367414664683094076) (lf 16040943791) (lf 16040943791)) (lf 3277173)) (node (node (lf 30239724216359) (lf 9297996781644673400884) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644899552838074382) (lf 76971719622664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980599019) (lf 1008923975214694486))) (node (node (node (lf 11476770955) (lf 8264952076524132401176) (lf 11476770955) (lf 11476770955)) (node (lf 7852236853) (lf 1135039061183922288) (lf 7852236853) (lf 7852236853)) (node (lf 2072781) (lf 97862440861716) (lf 2072781) (lf 2072781)) (lf 3408153)) (node (node (lf 945853788618670227) (lf 981896879422521372) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138001260109995) (lf 127550328922132) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 7231952432688632627242) (lf 15638257831) (lf 15638257831)) (lf 3260753)) (node (node (lf 846764701413228684) (lf 123157785346106) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12027736546106338197510) (lf 107764958199876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 1044938474891575356) (lf 7718199347) (lf 7718199347)) (lf 3359103)) (node (node (lf 2751782921) (lf 1135007169977516086) (lf 2751782921) (lf 2751782921)) (node (lf 1728595) (lf 846774590507466760) (lf 1728595) (lf 1728595)) (lf 17249050869) (lf 8264843985735028801552)))) (node (node (node (node (lf 1597575) (lf 9297969740255699828752) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 113263388508224) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1098981670956531720) (lf 1761367) (lf 1761367)) (lf 1958111)) (node (node (lf 112709673787525) (lf 8265105198911463276568) (lf 112709673787525) (lf 112709673787525)) (node (lf 7010591510958326464662) (lf 122606686879752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 1098989367538040852) (lf 843877) (lf 843877)) (lf 3424553)) (node (node (lf 14429642887) (lf 98960341893160) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971869) (lf 122606687289382) (lf 139100905971869) (lf 139100905971869)) (node (lf 131957033582792) (lf 9002893911361545863218) (lf 131957033582792) (lf 131957033582792)) (lf 3375457)) (node (node (lf 8191210140627507527822) (lf 16913072252) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15570903236) (lf 7248535632) (lf 15570903236) (lf 15570903236)) (lf 16980549861) (lf 1335360))) (node (node (node (lf 13221601413) (lf 7896134284241535614992) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 981897981886939214) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 76971182817292) (lf 66526426882073) (lf 66526426882073)) (lf 141304157569248)) (node (node (lf 9731956871) (lf 100066027552796) (lf 9731956871) (lf 9731956871)) (node (lf 35737953542169) (lf 134155384815624) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 7453313359374526644262) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 12349341849) (lf 113263388508200) (lf 12349341849) (lf 12349341849)) (node (lf 96718788228421268288241696) (lf 1098983324385181746) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868458) (lf 882806687940509752) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178861)) (node (node (lf 1008894837687255184) (lf 123159932829786) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8043708269824413548682) (lf 134148203995224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66528306077785) (lf 102265520652346))) (node (node (node (lf 9739988966106397196292) (lf 100065759117336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061900174174208146) (lf 1008919579919646798) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843419) (lf 1098955282677628940) (lf 1843419) (lf 1843419)) (lf 3293449)) (node (node (lf 87970662170764) (lf 8855274910680699322396) (lf 87970662170764) (lf 87970662170764)) (node (lf 1531963) (lf 122608163454996) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 8560199068592405823526) (lf 16443580645) (lf 16443580645)) (lf 3227975)) (node (node (lf 85835946946058649289785356) (lf 12080578612) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 122608163684412) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 882808888305942588) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 10847144912193109426215) (lf 1008905279020466228) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 999912930287337614) (lf 5368872968) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846315707) (lf 1135026963804553306))) (node (node (node (lf 13624369291) (lf 1008889885857677336) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025331) (lf 8265123242996786741326) (lf 134702591025331) (lf 134702591025331)) (node (lf 1135030266031079580) (lf 101160438923284) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3391773)) (node (node (lf 10182728842672787832836) (lf 9298239962830412316700) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 134153237331988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781927) (lf 8560136020396645777450) (lf 16577781927) (lf 16577781927)) (lf 3227987)) (node (node (lf 188431) (lf 1638464) (lf 188431) (lf 188431)) (node (lf 113812943986823) (lf 1099000917779185732) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443662515) (lf 945863679390908484) (lf 16443662515) (lf 16443662515)) (lf 13087473688)) (node (node (lf 3825541129) (lf 1080966172667019322) (lf 3825541129) (lf 3825541129)) (node (lf 12470512453668972421186) (lf 846777889042399240) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1153060609606975676) (lf 112159850037264))))))
set_option maxRecDepth 524288 in
private def p23385 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d42634881931a0c244bd42ff866a0bfa15bc2b705920acc49142b7925a0adc4fa487b90f6216415888809cbb0984014820f029e0c0272dc4ff09f6188a72cc1b50269395e2ed82fe8cdf18ec337473b8e76197e38e865e9cab06e409e4e53838213dc0f64e51815e088a6a2cd451a9e332a180c3350601393e29a80810435393631385910bd9392e71e8e449c93133c2874e478ab6155c26344478842111a722c0690419127631e849c9c8710fc21e8a529c83133c1ae4e3f8a5201a4713820d1c7b1a843314e3b822e10d21adc03706b538e60c1818d026d38de038820c8daf1c7436b4e3581ca00e413d8def1bc60402338c71d0ce138ce2b485670c4538c636c86738d7e19ca717c4b70972179a6a7c5011a9d38b6316833e9c57120c31a83ed093138a61a2835b89aa0d6a713c0691c2d389626b852900d2382c1058e238d421a3a710c34f0922123c1c84e1f8252040270ec07104151ab63b386ac9c3306e465ec0c301bd04fe0ff81f7197904ee09d8185027d384e07a8412851f0cc41474e0f80620d6c02f8e0d81a61b42373c32d0dcd37f6018835a9bef0d3c02880cd072107be0e08057045a07ba6fac2931a9d37ae03c83be9bd3123c6d88029028e067a6f3c3ed07ce20da6dbc6c10d4f1de43534dab8312066c06f467f8ede19fa2eac117027902b62eb85d5098d02a60548011015935560e081ee9a9f07046d54d478a620f041de80230bba131a687c4df0a3132060a2845096a315242b243e1892203341f04b4d80f20f0a51dc48303661b9c24c87438d921c9e39487268dcf06cc1a1469b837204da33ac3350bc619be2a686228cb7123419a85e50c45195e26881d08ca713bc02683788c9f07dc325c1cf0c930184321c69101a71da432d4045808a354427084df1a7e355401e80d31b6d163e13b81d281a701146a886970c9e1b5c2708df4808b301c101802f01a6351c6fb8d550992354c29381cf008a1a4c69986490bd61d0c2a041058c861a6c0f04045980e0114662804909d6080c6fb802f01a6351c6aa84c9096a12c40e7868f0c861a6c39681e31c1e0a2c2b88e0d1a1e0974130831d1236163c48e4045980e00bc0698d47020a33e403882030992384c6a981cf0d2a192c33786930c921d0c34786430df619042938df71aaa0114329853a808b149c1a48b4d16a217ac20a8d4f190215bc0728de70dce09ec022814508090416603802f1c26354c0698d47096a12bc11281050431195606882368c8f176c311444b82ea02aa069ce19096612bc0698345069634fc6a783c708a60f0a069ce19180e37dc6aa84c9096612bc0698d3f1aa6080c1e383c10896314401f8dfd1a92158425984af1c320f041e886910c8e1bcc1f980d1014d112e1e88203039e1a4432386f31c3a3522085ce010d2503a638387790ce9034e6fb8d55180e195c36886470de6196c36786430df60d542818b4d16a2387c22584531bd2353c2b7840507fe002408580e908c235241cf846508c6117c4768a3b146a069c31584971bd61c8c069865500be19e40984e1f9c32301c25984af07860f141e583d11aa635246288e1d81aa15841f94e1b8406073a70ccc0700f2314401580670992080c0e786930c9219946a48e1780560354047410586ca041270ac6d30ac219243a1853c9c2737dc28184e486af0d141ab4e1189561cfc3b3872c820b149c0824e0f8692149c2554e0d8ade15c46a780f51a1d382e01a81d29c131584703c5270a790d7e1a2835e9c0b14a429e4e038da638063ad87429bff03442af82369bfb074413d8c809bf717ac2cb4df79bee138c69f803d0992073c6fcc203180d37de34b864f0dae138c6facd3f007a0d1432b4db79bde320233ec5bb02420a8a32bc4c906bd194e2b08d48820b354c2708d51099212b403383491a921584082853d1b6e0e9a082c02500320f441e9838d1a8501160818101001a068408281630cfa19fc32b86530d0a19dc0c08045026537ce2c385e504bd37c607281029bdf136c13d81d29bdb16ec09084349bd7069c0c084970d0a1de438f4de98896114c6a7834b0ade03942024de7883610546aa8d4f04f603940e98de58206378e34a8de18e9219ba6efc1810e2e1dbc34346e789ae00d41a4841b1aaa09ec0e9868f0d26190c32486e70cca1d0c1d3808f0a7a0fac6a44ddd8dce1d9c3314ddb807e0db26ecc1090b5a04cc2e58dd78cf61ca43b14dd58662041c2d782911ba7172c35887790eb9374603b80a49b9f122c24e454386a2373a29fc4f70532014c0f844a18a86128429f4dcf8a6a02041e04dcd800a371a6e5c077044a08626e4c42f0b7936fe6df869a87c315741f04dc78ae2091a6e2c11505a604d26e1c49107c11b8e38e86e28e9718242b287770ef21d2a6e0c7670dcd1b6e32186da9b7f1d9c39a46a18ece1a826dec6dd0dd136ee0018db98a52082a380c64b0e011cde32387368dbb191c36e4db78dce1d9c39f4db58ece1a6a357c6af0d471d6c3514db38e4a19ae3a7866a9b63046c08f80289b5f047408c80289b5b044c08880289b57015c0f84da9891a0eb41f04341865a0d02155cda905820aac15e89229b5336a44fa82ad125936a615782c51241369e44b8a73087a29aa6d2c1150279368e309860b02960bfa6d0ca3507da20a21acc34506b12f360178039006a2f326cfc1b3067d) (q (ReplayFast.packedGroup 6 0x154476c4ee1843215547704ef38aba03341f14e899d12272235ec6bd0d853a264e283ed102d20ce0d98e888a43294c41983e91489147e28f84ad0a4136ce05881a307d21d9c6d980d69d9b3b3406b4ef1880e10d2777c04903c53bb6299821a8ddb1bb43924eeb824210da774c117086d37f66fe85ec82ff05fc06c46778e3e12620afc67702bd3b9e08b8d9e9dcb101c6f646a58c9a1a92771c7370da121e624883e3033e0dfc43c47758eea0d0a761c3351d853b8629a8dc29dbf06f424e4edd983a07dc66a4edb8cfe058a76cc37f07c53b5e1bd8394985f30bc0fc8be69dab1c5c3904ed386823b460b186810d913b3e759835e9bd302746f44149828e05240144ecd8cd61a22765c0931d931504763c6690e8d3b162d986229d87177c17f85838b06188a287c50f1d831cdc3484ebf8e4e126a75ec5e306013aee320868f03a53ae60a1830902c53a8618b8ea096a3186411747678c5612622a4c7250e6619ac38f86a7015e15245a8876703fa03622f7c3410bde3ade39886c29d6b0d841cf4e8783663a1a73cc49b1cf204ca759c6990db13ac66d9849a9d5f0cfc3bac67b02651a0e34187749d5b0d841cb4e839d0604da755c361079d3aa60c38195026d3a9e08a82a49d4b154c2b54ea389ee3552750c62d06813a7e280838e9d3b063c06f4e9b828a17442284e99840630c274bc4d71d2b39f4749c10b0a813a461bd83de9d1f0dec1f18619086d3a3631b83409d1706f46e74e898c720d02743c6391d020d02742c69b02763a0e08a82d69d031d0c24c4e7f89be1472730c7330ac9397603c80aa8cef19fc33b4e518ea2126a33dc67b0d9139062a385648ea31c9c3a84e2d8a96088a70fc7010da938762e8844e9c1f157c11e4dfd8e621c826f7c1bb1b9d1a2e326868a9bb315441f14dd5836a04da6e5c5510ad5367e1bd84369a8f02c406c4c818c56125a51dc0f50b12097a426c1c51cb91de61a28e0e8c9f00bc3274777887e37623b7c02d1c3d1db615d8dd4865b0cb451d476986723982337c0311c81175e2eb866e8ecf0ccc7284761909a0ada3adc32d1c591d5e1a28dfc8e9f14ac70e474d890a32023a4c0391bdd1ca61a88d468e3b070c6e54343865a0d0a1d5c34907551266241849886e70d1c1b94379868e0de2148c3310521088e1998222874f0d241d34719865a367a19fc32d067d0cf6196833c86770cb419d46cd80760d62201c34b08050dd61a3837486ef0d1c1bb43ff86960ffa200c34b08011136242844c88a3121422846858d9a1a12365c6cd0d951aae36686aa83031ca40c046818e521a02377c7290ddd1afe39487188cdb1ca4336467b8e5219ea006c6bf00191a6635f86988cd31afc33446618d7e1982326c71d0c99199e38e86668e071c7438147338e9e1d32376c74f0dd91aa63a786a88e131d8438447318ede1db238bc76f0e2d1af63b786bc8c131de430446518ef2194238ac7790e291c1e3bc87068d771de435d46b18ef21ac2397c7490ead1c463a487108d731d2435c46f58eb61bd2375c75b0dd519963ad86648e1f1da438746f38ed21bca396c7670e5919063b386408df71d9c37d46098eee1822255c72f09551cb639684aa8d1b1ccc255468b8e6212aa0c0c68b03011a2634481808d0b1a340c046518d0a0602006c65100191936326800c8c8b191400646418c8200322c7c4d30b1d0ba619782e8889f12142274429890e10a21ebc48907ad0f5624483d487530d241d443a586920e92202c34b0809125e24184969cdb06cc7364e63866a398a24ec48b093938ee2478e3a9247070c4914e57866a395a6fac5011be938ae0d88e2a8dcf18e43734e378a5638da6f5c3511bd5384e2c48e12969b0d445a64e7d89ae382a6f9c1c51be5194e1a386529bb70d346ed422f867208ba1f2c49107c908560e182148433070c10c42178386085a1b6c34d06d90f161a883c4877f0d441df43bd86a20ef21efc49107bd0f7624883dc87c712441f142a1866e0a82152c33705490a9e19b82a686070cd418142fd866a0bf217dc33505f507c60e081f083db07040f641f3838207ca10dc1c3043509660e2825884bb071412e441386a6104a0f5c1c103d50e3e1a7838e8873123c21c4437891e10da21ac48f08690a7e19b829e85470cdc1514261838a098212dc1c504b5097e0e2825e843b070c10e4391869e0e421c6c34f07190e261a7838887170d3c1c543c186a20f021e1c351078510c624784308867123c2194da98aa236a222ec48d08b912ee1a784ba9c9f070c7274ded891e37b233ec3370cf914fe0e0853e9cf704c473cc7230cf31d8433c4e77822a04da0f7c50103dd1a1e34381809ceb03941ae4e7389be1464738c4b90b4d1a7e3b0869e8e171ca438546b38ec21aca737c59506be1b5c3ac44bb80ae14041c840c981920314014401f8976007c6aa4e6d890618e424b4e6b87ce26ca734c11713e9399e0d2830902860582732c1610d071b34341492d836624b2731c5db05f9398610882fc8937120c24d4e5f89ee1472718c54f0a9a131a490c337022a0a7a43cc1470051213e391875f8ec21d7a426c8791242213c15a884c92430b3415d892090f30b3c15c82cb10f121ee27b851886bb0d1401d81011c620d7215bc2b710f5220644088ce93eb123c2db8381086d24b62418639092e1d0c1a0492386a2) (ReplayFast.packedGroup 6 0x72e1cf838880bb072c02e882f04c6076a10ec4dd007a074a0edc4dd007a0d7c36c869903b6087456b41db84d2076a0e5c05d166e02cc57081cb051a2d141348039080a2a440e94405966e2b84071826900721a5c3388f3a839702cc20280e304d200e456d8b7b0396038c34786ad048e15dc20b8b6a95b7136c2b881d1048e1a36356868e8c9b069476941038d2e1a54338872f020619342cb421d89ba00f419b81d304c6099416b8ada83b7137401e833706be1b6434c81d304e20b5c59941d981660cd419c81db03b21a34320852300ce0872598c12900c52c8e1858956963b1b2c3b247c587961f1255dc63306852abe18b897c953705541904a938aee03ac39f86ad048d017602e84dd1523135c5bb405d80ba3b02546c019014d0b661af8e030a79017602e80b305b207d454d82d900ba02cc01e81f504e22c8a195c013004202aa16cc05d05b22a3454d803d1e6e0cd419b8a9315222d2c1958b570afe096c1318b2295273cdc549841c865709ec19581d0953703440598a9b154b01247064a8d816607dc5468a9a95270cd419b8aa4951b02cc0fb8a9304f62a32552c57f04fe096a549c33715422aec13f82d6951b02cc0fb803d1e6e074c546832b155d017616c8f37047e02cc5498b6b15c200e45988ec1163a017419581d1080b07dc552432b8ade03941a580b306561a3c34b86950df619c43978403080a37c408085950b2e10fc2d681090ba205140d086270b961ddc3b180490d7e0604320806d08a10176068803900ba02ca58ec0d1047e2cc401c80b3163a2dec13f8b4500bb07d40e886970cbe2a94024812700b92cc6131827b16392c3e2b78dfa85b32c3c598803d068a02cc27581f9066e2a6c024866f0d9e1b643688db50cc21a6439b81e300c6195c72482af0246098c16c8ada96632c3c598803d016607e4767865696632c3c01e80b309d607e419a83370672098c13d825904b600842b684bf0afe087459881cf068a1a3c396852917912c3e11f8b0f04c62c7413d8ae0961f02cc0fc8b0f0cae00e45704b0f954a1a4439b86970cbe02cc27581f9067201240178b0e821713a4025850d00c20fac1bb40b7821614f2059c6210c2602cc05b4f4189d23cfe2b0850c9e7b13a42864dbd9b7a0e9a794c5271e513836018835f1c1a0182799c6db0d9e0d7a798c2bb059a2592794c55f0a793b0619c82329d7f157c2864dff8096018a6d3c4bf0b4d2c9601e8b239d9e07420f9c25b04b212e400d81f2963b0cd419b8b7b1e522cda58cc069011d2c3e0308dff0a192c2e19a833914a314d4040821c91233b04286441f8a521cb2079c41f14ce03cc44840b394a202ca583c52b074d107e20f8da7087610fc44946b79d7e1ada287c4d10a1e195a568c643039d2a3e280805703e5294619b83391ca502ce0598ad094071a3c34b86931b82199c70083a7011e0fac29e49f784c620be26e882e93a304bc031482f807a3b3c0e947c588a62d32059cf3f0f8a1a3c35686950e5e20bc13180390d2e19c40818101164602cc4e88b24816702cc0d2882f04c63cc42cb8595062e18b41668b0f067e2c2c362827d0d662c1c783824693a300e479f882f04c61f1434b86710202040c34786ad01662c740958b0b050609fc5878b07061209242bb841716311f1601c8b23105e098c0e9464d82aa3cca05bc33914a102ce5918ad1007220bc13181d30d2e3cf45928f410ce220bc13180391e7e040c08081a1151e0cd419583370672168c51687c5140627dc4e88f070286041c35b8181016e02cc3264f419e7a2c94417826315a200e40e986970ce23cfc19a810102063d045878f43862225ba7a0c82f05062c2c0958b1c9e7b20bc1318ad10072074c34a872f0d2e19c479f83371e623cf44b24f318ae23cc45834f3f81ca038c58c8f37160d3cf641782630b2a00e40808f3d05762c2a79ec039105e098c79dc33702023ce609182da9e6f0cd419b8f3581ea16241304f338bd20c9a798c335066e15b42b7826101ea2c62797ce010a753cb6792808e9e570cd419c8f229e5315fc12d4f2780d2024a722c5291c893c9633286929e4701dc10a4f2189d20de602583789bc700e40808de303a1254e01e8358923f04ac080482f92a62c1c417891e94871cbc34a49539486247e19b891f12a52c8e26b8b2294a315ac11a491f94a20cdc4af82d716160ad415c891e94a320bc5838a4384d22b42417c335066e20ba418c197031204da417c25b0afe2b4413d8b24865f0cbc2e986088d631ac4360482b906220ac52083eb105d20ae1f683e7105520c64188a4307d229426a6c03d06ae3acc0e745838b0e160a63fcc7f04f6353278fc50307353c7624b884f0b993c6e0c6845c9e33045c09b4dfd8ba218ac0d38767063237f278bc02f03fe136c1398f1580c6190c0e84f13809200c40318e0d06b13c4605e80bf00513c3e0a185d305d13c362dc82a69e1716c4087829094af0f9c4344a4594ae0f9c5224f09888210ec21888869df30aec77c4f078576041c2d782909e0b222c721ce43149139062848e409cf306b473c4f03835a04ca780ceff149611044434eff887610f44464efd8b5a171a77cc1071df103ce2208da681df03cc077819e915b103c23f48a1915a10ec4504efb880e10c277cc631035a110473c4ef782960c6c0bb4ef5866a052c0cf4ed98196))) (q (ReplayFast.packedGroup 6 0x2b3a548c27306bb13a4275835d14891d6610181d086bb13a4275835d11561d6456a8a688eb3140c0468415152213a4275835d115616fc24f84a50b2a1d643388ac301ca2c3257ec50301192b562df849f094a2b52548c503011a13a42758afc86bb13a4275849f09ce123c2468b09158610642be8a9114d2104c070801b06ba38840948aaa961b00e40804b0989d213ac24f8a910072039457e81011bc21a540e88203156d2bf60948ab695f33cbc3694ad5807a39ba567cb3909762c22561c48f09222c6c25d8b82958338840218062956f123c2488aab09762a7a54cc29305ad2a1e2478491169212ec5864a83891e124456148a19b6a196244ec1f904062a7a3b8c077043117160248f14811b023457e44ab8526096a046c08d1582123424884ab11422ba2255c89d0172134457685c515222c0c3b8834909561cdc2b0850b0b7e2bd244ec5c51139229e246849100f20f122e2c5270a521714574489d8172227420d8ae4914b123424883c91bd52276268803d15da38541af4771891e12342b7857115e23b8c56c441f8996107a33dc2bf026219ec19f461189d613a452243f98ade1652046cafd113a02e42688529152202345788aed0172187c308856b07f1193e024864e811b227404680b906a2123c2468e130ee22b6445283c715c92296548803509a20d141af85290d9e1b64350872d0d3239141218e7c87f30d2c247848d0ac22cdc4dc83f91381227604685c58b8a2b5239ac3d311390786275804903fa078229cc4d11c350ff648583a9836618e41a187431cd9023605c8ae9011a0ea457284cf006e0d7c3678dc115da0f4c5998afc875302e420d8b0315ea16fc20a88a508422bc2046cae901722b9c1d4808d15ca2bf4248848f09762b4c54e804903fa00ac20a8af100d60d2454884cb0a4e0ff439a8f3f15d90ff632083fd0e59023605c8ae9006e133c1af808d0bd22bf43698e01099e149c29c856115d902365748a9915fa2ba405c8037099e0d7c3678dc100d60e9c36c866906aa021430f8611091612342b58aed079e158423f808d14e10ea605c81990916123c0c5848d15ea0ea4572813708362c0c2df8a87150610f445343a9817201ac267803706be1b3c6e083a91533149c57e4a91891e124427584e915a612ec5734a7d891e124427584e9162e12ec5c0408d82aa0fa40464a6b87d202c40d88eb101b129a6247849109d613a4529cb1309762d8a525c36f073129162478491163e12ec5c248ab891e124459484bb171522962478a4b06c229aa451c4d11c1502e65da80b915f204a455b48a1879637aa44ec04d09de0dda44dc1ad10ef18c441fc4970f0b213c2e54783821206b421e862b1cf6125a3bbc2cf0eed1dc6247848d09220efc1de80210ed712fc209468b95221b622e2c48d092213660408535078911262bf825e884712b473840b981720fee0cc818b026d0e2e5228a52817302e45da41cb8032029205cc0b9107e123c24881cb069a106c20a83cd078e0d8457c8bc714fa2eb45678bc3172611241a583fb084200cc035852709a62e1c1c4838b09ce010c34541cb907e2dd40e58bc714fa1364211843b0f0a0d5c36a872f0892165420e848f091a384c59e826d15f11126247848d07f215c45d68e131679108e5ba81cb178e136445085e90916123c246878310ee098c57c841d06ba384c53441cb96ea228441f8a990916123c240848d0922163420b8af9175a00ec072842108462e1c25d8b2111561b3436786d90daa1b4c6da86730cd21c4470081010632072c44e88a3089217443138e4d0ee21dac3af86090b8a152c27682c5055e077a0e5cb75007602e4247848d0922226c5c983cb173a072c5e18acf096e13541e28081165e14a458c83ed0a79226e248848f16ea0d1441f861f0c2212345ce856b03962f0c27384d50a4e1cb41fc889b07ce2292455c03b01fe378436a86cc9143228405ccb9d0c3e1844245856b0172224c44ac3e7112902e6248888e816b02d405c8640914311dc24588ab091e22845da4a7d89161234451883f14fa2ed2542c48f091a3b8a53ec43b114d22a60fb8f1290ef22ac43b8591115129a60718b3c94b7210424c4a3d888a1c3c368483f9e8a20fc245848f14ce20fc51e848f09222e741f38a5a947b123c53448439cc20d0a420c7510ac920fe0ce848f031612445ce8a3d108220fc53e83e901be210a41fc19d091e062c24883e707da037c41f4841833a122c247818b092229ec54283eb01be210251ec48b091e28f475a8a48947b2e742478491079a0f2c5e18b75172613547a483e707da28f47a383989e93123c2488a7d07d20f4c5c38f4789762adc59080490ef13d1630f86110ad5398673086c69d6f3adc2f6406595a20192721c48b091e11047214f3b85260b52771c3531c252b1e13d81d095872b1c25d8ac29da717940a883008bdf18b42e885ee9d9f149c16cc4d505b13a7e02b8e9e9d830c7472b46478c76191a74ecee30a1939260c18e9c9c070b7c10d47038ce21c0c080843f080537ee02681e0979313dc56d4b7b844a3552501c06b0a4e280a5bbc4f507192dae30c856a966f384459b4b578b7e110a5a5c53507852d16035808e966f158429e4b3380d6149c1d34ae184f22c3c0ae87590ce237c256dc29303e12b5e2758eee952319cc0804405825238d20edc5a10bfd) (q (ReplayFast.packedGroup 6 0x18ac07c81308cff102421a417b8c2e183c2ff41318342125c39187210cf219fc0bd81309e9b185c307831f0bfd3d2e27885189e930dec78445738ab215ca012cf3f098d005e00b802501553d1e18c88c09e8b185c30c84090b3a162a7a0c98d0876261279fc353069e10c20f0c1e1012116260e283530b12131a3bfc77d0efe131a3dcc7b70f72131a3d9c7b10f66131a797c16b01553c5612882a29e270ad40484f0f8b121072300cdb1086d17362048e3a8b93173430085c89e1310242184eff881237b2775c1bb0939033e067819e8fe7069c3f94ecd80f6086275cc45d031a10e25e1c10917853ac675882cd05822172758c863058e255a757c31711953a862208e9d8c62126a33ec24d0cf93a0609082a69673124c54a41e183c22ce2407c3ed07ce203a0afc10902bd39ee03a815281d303a40994e71862e1d0a737c24d1d8119160c682a681a7034c32247198c723a0438c415f81f2057a214c5ad085139b631a849a82bf06840af813085231acc14846b79e0e110435b473b80961cec79e4e618b5e0aec2e54e2186ca16942724065805e019270dc5a506d2139270ac0f1033d384e09082a4820b04143474dfb89de37ea6e9cdd31e15382e0c28436937726ec371475b834a0c5c3ad47178e2e1b0a704c3e7122d05e601a8b191e4a073a0b3c2eb050905960b2817902cd380e01c81ce83b7185c30781da9bcb105c6f6417b82f605826efc27b105d371e5c980570aba29f26dfc175065136e63198bc298eb0c6c0554bc780a607c25e1c1ab1d5d2ed61e680aa975b28ec1534b9d82a20c0a5c9c0571aa92d560298b54970f36fc28646b18c6606ac3584b8383562e0619f8b1d0b95171e0d684410b5e041c318849b0e460a3e33c86b30ebe0a3a0f0c02d03c10a3e147813104da171a5bdc6270b22171a5bac44113852d8e31881ad0882126a0e5c00f039521ae437843b10d526ee220843f136d1b8e43989c5087a26ea34ec69d0dc6194a5aac29903e12d2603a816901552cf64ce82cd12fd1ac678386b1067d2ce673d849a966f05d405447439cda1d0c38c473b8e760182597c0ef08252c863c2849a812b245c425843d122502462d785ca80070254001809093630fa44d8497d8b220b0469c430f861e0c54183897c861f25bc187898e9637242c48e830b12112c5e03b80a6914326b44b9830b1301078602481e11142018258ac8af162706dc0bb4b11821239e2587ce9d06bd2c360718dc69613006410c4b05896212b41498adb0036098257ec4cb1e7d2b8613c8b0e95af134c5704ad5834e125a3acc4d10eb12b3e01a81ce915700e44554647866a191a561c4cb1e811f0e2658e088a7300bc29c47c183fa2b5a3dfc3111e1d1da60d28ea08ecf069c3b3435b8bc61da21a2c34506b51c6631c87188f17030c6ec47898f161e243e083090f1d1e2618583170f111e2e3df87c306221e2a560c1c503860c8c194814b06052a5e01f83c91cb92a5649f83e912852a460348db89517114c1e14a878b763baa542c4f109e6188a541c4f716f51bb62708dda851f16bc14743d589321bb41ea4a3f949a20b41f48a3e94fb13e41c648a780a2067a445c1b7017e067a444cbf317aa38946184887910e09a413d8d26910f329c1358c74910b02cc0fc81f516a919de2c1825e8c131244061819e8ae71554263445b8c2e370a196c6390659113605883eb0a8e0f5203fc07f08b60f0a213c077043510960db80a119790e6e0d28eb886e31cac36586e6810f106c28180870119042e2918527114e2e4205ac3e71325021e20b80870316066409b861106de140c1cd8a7d099e00ec1af86d10e6e1b6433086cf0df61b6c245848f021604a4558842101ca02d4524410b8db600ec26786111566080c0858b9a816b06b41b7835d0902186c7848129087a142c5588a8b06e6100c2a383e70c6a15cc2ba86090ced021e0c58199026e18441b78503073629f4267803b06be1b6433086730d9e122c247848d0922221c44488851116105c04380e51dfe2ea2043c371068e120407f80b50c82069c0a283a3084a2a5c5598ba900be109c1f480871d991096240842508422a546ef844c94fb18441b781990916123c0c5850316e62bf4554839b026e04a44438eff1115294e2bf85a6923f00e46f281d08ebb09c448247078e0e1d72455c27103a1225e14182dc911b008400980a490b31d24711874e90af15fc2fe85a68cdf0d8405346118a0618440464659891e12445294611948a2adc09482030316066409b848b091e215c42a843b10b1170e072891e89cf1ab439682490a46380a1aec4eb09d22adc101835c894f104c20e435d89d613a42538acf06ba140c134808c894f18441ae826309d213ac2738199091e062c2488503094e2a1c09e812f1522170c44688ab0afe196425d839b06c2225a32cc1990c362c541528e2100360972253c61109d213ac0cc818b15fa04a409b84a7115616fc42c44a795fa0d742bf827509d613a45428ac315fa03943088129005a0d7413184a709ce123c2488a7d09763884560866f1622010c00d86591506190412f806905d62c1253ecb1514d30a4c12e801b15b519be27584e9150a2b0c0728611025200b41ae8263094e139c2478491097638845608b110086006c32c86610c82097c36c82eb0cde2c145348071114a29f2567c48f0922) (ReplayFast.packedGroup 6 0x30dc0fb8cec98cb38244884c4992860f9c49f4bcf9c4e38f45484901802a3dc430c8bcf120130b66168cef03ee30e2616c20303f22fb25e7ca2904fa08d415380c1179e0b6a544ca891311300e5148235054a03043b08bcf8372037a5dace8d146d2c1e0388b0692f325e44c5494192160ea448b493b919a0f9c463485383ee3122321c1ff03ee332a30fcbcf03f22f62202cdad1ca90c7e32182da802f250421e8852802b005c00a86210c2e187c30c80db01ba38cc60185a3007e005c2a886210c2e187c3078f4d0bfe0f345a48f57033e2ed418f85d512750c7e18f86210c3e00fc30b860f0bfe0f345a4819f176a3d347ab801704c60e742a880d106de3d8c090842d0ec210146038c0d181216fc4d5440599c6331c6a28cc3080a31925dacf4d079a3d5c00b8551176a045c49d4bb58c2e183c2ff8f4d079a3d5c18f80170aa21864672893b9ec60e7218fc03f069a154c0e085a11276006418f8bb49807185c30c86210c3e38cc1cf4beb85960ae44b24bdb8512190e149828683b700bc02f864303a5005630b860f17d6005420d85fe802b168c0ed8f4b17d60d3418f83cd1eae005420a803f01562a5c00b839d046a330403b826301a2087c2ae8e47185a3d8c06e8eff1e3209f43b08cbf19c630345f78bdb10b2300a671ca7d0b36136c2688d9c997f32bc65f8ccb10b23192663c4671b36166c6624cc18c2e186427d81f10b423ae47234beb83b63d2c5f54c2d8aba391c7a28f6297d70e7c00b4467985a119c10081f517d5119e2338c08985b07fc10181f7198d23e626884d709ba36322d0c4fb1aa9119e0fc8be283b7005c1b285a1046a157406e8f7101b6076c18e8f4d0962005c1cb84671ec6186478c88f888cf188430f8019003601547ab819f08ce054a53ec1f71edd23e667282851c2623e252dc56f0b2d1f1e3e38c1b03f22f923e3c1f70406334a2cdc1f71ed90ade268864e802f11dc00b4163980e07dc6624017856e1f1c18f8015002e058c2d0859a82c70adc30c846f0f8e0c7c7ab855114fa0c741828085142a058c2318415086228d40d9892d1de23c04154813a82c711bc15b85510c2e1864310861f1c661f1c18f8f57010a0c1418e8a1514fa00542728a35036624b441986c908c63a8451881628f8f1f243e3893b8c2e183c2ff81db0b37166c71849018c2e240249ac3091ed523b631a8a5a871730b40fb8ce2856f08d4116855d08de037404286170c1e186428f85a308f617fc7a88f57060a29f415b8dc51dd228dc476838b126324ec49b843b126923b64768930856f11ec30c82b714290e2e6178a3514620e2a4fccf73198123b651c89f911da28542848f689ee707fc7b94cc1998207dc6024ce585b609f47404c2f99ca30ba7b9c1f517cd220e4418a3890a324ec49b844110a13dc6116823499cb080c0fb8ce49edf01243244f6d80923db26cdcd9b19da30dc02484d10c913db626b8649805e19240e84ec98a5201a4764808e90933db44bf48479092211a420c635108104d60dc8a2902693db6461830912e13dae0a1864c9ed306947b24f518c2e183c18e8f509eab26ac2208866908f211c7aa4973861225ca35ac6330d6a0d0a7afc5ad170125e64bc88cc802b005401180aa9203183c7a842b790920adc36487270d023d7c31c892d110624027afc8f10736282215bc849056e18cc1a04b3d967a2192778c33b0d921a040b18633118619341cd8145140d3b0631b83429a9b13746a64e8d87ce28ba544ca8911952c760948c7c92f30c244bc4a89861225da53ac099013e36ba098ce630262395a514c185032a037a15bc84914520aa415b8ec1110220cc7468a8894530d0c31b89c8910711044414a0f9332110443248fd869e0d341cb4849908e06ac0d2884891bb23f4185831711b923f6507830911f9283607a841c889f17440a2844e91f328a413041638d0223e4506816294273bc423f490189323d7c53a48e192020c2c18b88e0920324041848a128b9b06ec3078dce804b17340124a1787d2285a35acb1d0b91078e02681e28c4f189c22084968d531aa435a468386321a0a7b3c1b309353c762c68f1c964318c42d6843b1641382e7058dce9ecb16bc15a8b8095a32b4403144a788c2129a7a4c6191e9215ca75cc2510b153a8630c84311e7e3a8270ac6170c323ae2514c6210c3e03b470a49fd91ce27f41888a2891b70c2c46d4f6389f20e427b0c0c307bd1e163c284969ebf0f9c5314b818c662e02782c0bf00b1192e017864a970718cc5c148478366069c0d6884694572a1c78049ff817e047402c48e9945623a418889fe9e033c0478246019e7e18027aac87f0342239a768c57f1ea91f2e3e887cf08761f2a518c43b146128360a281431419383626a8e0c92fb0c544be433f834a0c4c768833e967301d4039819e8fff2ce43ff4f5d807e0292028c05107193d6e29782189eb301f40cf4ec1849a3b040c682a29eaf003c00c80aa9eab162420e4f53824216241534ef9831e0c0a750c4091c611a0e2e881450d051c2e29782168d6f1c2c36441e1835a3a84391875f088218c408386b703c23be2147c1070b5e0a3a7a8c5a30bfd1e162d687848f471e8c3d084c69e9f075c7854307860e2422726c4f10a350cfe0d28313067d1a0e0b086831c991c8615f895e85430a8c150811d1aa904c60a7821881f3)))) (q (q (ReplayFast.packedGroup 6 0x122453f848715021f6c386836914ba1bdc7a48b450865297638989f5890a120c5264755836e32f2389c739091212142368a5d0e2611b43868431090a1d52389c70d0c1a373c0c28433090a11b4389875586f628ca389c489090a29722ecc5d9098d1c36389870d0e731214243846d14c91c4e244871306d21c3439c875506f612143e2c46d14b91d563aa849d082a14641ca4755891212140c28187086e186423687c48e731ce46e7860f09121214236875513ea0e040ca87c587c629723aac4b9096e1224242848714f2104c1be802107860f7239cc489090a121c0c2818713ea29e42acc37d0ab20f8a389c70d0e1f11b42428a328e1b12142418a4d090612143ec848914fe121c540835306d21bdc7a483e3032a29b47788d9f0c3216cc1ee83af098d10e61ee83df0c32065421c46fd940639f22f0ce1507b917762ee85e1098d1b562a88dc2899b030c1f144c9890e120c52444a589e616cc2634443844a26ea1abc3570886158436a8489090612945d383ff0dfa1bcc1f744a58daa16fc2218561099a2c9c38687110e1e1bec39c875507fe142c252859504f62bba1abc6d508861584244848309921b542218357082a2dc21abc4cd06ad110e5dc8ab90daa121c24185bf08861c4c34c8abd15f50eae244848500e214ac1d546f789121214243848315020dec53f46e98de61ba2264c3ef0dee1c44593436989920da4242848306ca28d422f8a328df30dec3c544c989921b545bc86f90f8a1a3c57147c5895e370437d83a516ca1f145ab46f989922b1426486d50912120c55383f10df21a645714b5787fe2db2593c48709062d5a553c4c901aa2a9a571c74915c52c0603c80a686af0d5c24484830ac20fba55ec27b0eb113262648e0f1cb9132606884c90912120c1f883579c5a0d5a1ffc56f090a121c1ff46f5890a121c2b78e291c3e0ffa222c487090604a42228f530df61c3236fc07300f2370a36ac6d516fa2c0436f8baf0ded0e9624484850a4e0e9236fc6df17962f1236fc6d516fa13845808abd005a12242418f4d0dca1b7c33086f507de157c28f887b07262c9c5df8b89025207dc6ff4f4d957a1b545be8489090e3d3436a8b7d09c2121c72f851d164e13d43298b888dab1b545df48ab840222aa36acb01090e120c36686d50e2211140948abc975f1c047a98415175d3d4e242848701ca10027a6c3931e992f2e244848317953d4631e8dca9e9b2e2402583749cbb12242418e5c97970fbc2b08bca954b07dc55242478aee091a517c5eb09a614ea38cc1b30e3120a64148a3507d228ba7a2c70b14a2370a3bbc1a900b61dda5a5c08116950e3602b850107193c5671181d29e13267c4ac859113393bc62db84369ddb0d4c20580c89d730bc47764ea1896e12bc28e4e8d8b06096a736c5850b02188a72ec9531c5a0fba71ec4f703e138b637a86d28af715ec2bc86229c27176c1814b53817638b25a7cb53169e067a704c2cd075137762d6843f0b95371e1bd8d9f168b06541f14b33968a37745994429821210fc2144d8d8c6a36326cec37b1de5366e30385649b1b06c41f6849a90f30b3437345d980460f0a235c879018615446e1878b036e037c212846b092215442ec863b0ad61bb402e446b89fa11ac31d84af0a3a15aa43cc0c30f160d3c2a88dc3092218ec0db837b06fa15ac1c980df084a025c04e805d0bb211ac25f84c10b7a36bc43c446b88d62d322ecc63b0bae188c2ec8b4c9a9713f43114d45838208ba5a8cb51054d33be0d786b499db25644bf8315133d2c8e4aa8b2312c1339630b860b0ad52eb628a8517015927f60908a871bda26ec5d6492f822a0b72043c087017122c618588b0924b22cc4978311124923fe18588fe91bb23744fe4ae189a62b8256bc03315ad19fe2d9867e99c716cc7844759805e1d62663c4d7159d2e4e2dd8e12937714045c9470381ca1c0a435c55d0aa208d2420c8411cd91b8e37189bb10d528e631884969283250451c4c6588ee264259ec45702a51ece3bf87b3087a1eb2592c3cb1cb91a7e4d089a707ce26a2103c2070d3e1b124b9c98112e62312518cf531bd925065188a348a9f0dec543454d89ba2c920f2cc651231078602681e4803f33640fc8d82802b00540f08a29198e395476f86190ace154c2a7854d04c603444a0801f054a1d842338851198a354c2cd8c06803f18640e08dc709f6007c5438f151e02131c59e80449283078400a85670a9e154c1ce8b931452331c72a8edf0c320a9423389411997245c42584411235331e00a8a290d3600540f082db19960aa476f854f1452331c6e38a871e0211dc50a83a91469332e00a81e10ace154c2a78a29073a2e4c663ccc705b525062a984fb08ce1d844a04cc78c2e183c30c8cc7054e09f42ff4cc9837a32f2663cbef05b513ee27d81ec995f33440fb8c18816b266c05a8998980725fc196899897df09fc15349019216212c166891a83c3331c480801501a218645148f71046a3324152821f0aba030406f81bd0372300c13181e113f232bc5e88e2517dd32be2cd8caf179e310a0f0c919122e241c48d884b18ca0782664c2290469331e4808f71046a15740608cc717db33240ff81f517d9332660581f71991331e00a80df037a331c48c8c651a95331e30c80151805330e61a81f917d133067128bf49863339c0fb8c30997f) (q (ReplayFast.packedGroup 6 0xd36261834d11fa1f2a1a7c31714990d361a783530866061479f860d069a373c1cb8ab509661e02075c57701d5130e47e846d0f9112ce3e784410fa10f9635e87be86a3064c31142498dae254a075c0eb05c209243578e3683371e9c0cd8477098612cc1a683530b4e10720cdc9f7069a0d446be834f1af636041e987ab07ca2af40cd823695df00bc26b80b7039d2b8e0fb8cea959706ac35a41e389de078a562c6150bfd2af61a783511ec1066e1a783511461065e0cd819695730a6c0f848538406214a55ac34f06a6045c21943e58aba0d3c1a880cd07c928c62a883dc91d3240447448b7916e250a0b3c167051125f64be8904928b06d477a48b59ce222d245bc8b71ce22512508c24d05b90aee1f38932820f110408382bb1e051fb673887ec819f2ce406749b18b7628c247fcca904d631da2c5c60b0b1523a64258917121622bc48d891d088239c246fc8e911fe237c18b8a1091ff0c2447f4815902a26c44e14aa79eaa269a54dc4af1b4d03d629d80f51bd90ee606383b895172dd44384a43881610724ebc53305fd274e23f89d188a610721c0c34f07023bfc26349cf818602f41e043b98772370a074c43f021203a421449639a9e08ba4a3c5511ec51f5e06186d48f7b011428c8d508ec306c474e4739822a2f1a2cbc90d1016016c432453b8b763a0229ac37b09990f0e2f18302855704bc6ff41fb809207ea13cc7d7097507ee0fd89d0847314c422c83c283b3020429a8218833709ac13b827b18e5065e0cb826904ea34620cbcc9504ce31ea0c4c215018e3d12081cbb703b22d7411c8acb1e562cb426b8103032e0cd40cd818903220cdc5798039064617a42a087470d32074c155876084730ce439c8b2d00d200d45db85970f7a1a5c333808b01a20cd408181d916ba09e426b86931c0208e42af8a8b0a751ef65db81030166065c0cd818903220cdc66381f50ec30b5c5a74739976e00d426b82790b2e07645ae8103066a0ce45288b8f064601ac2f48eca8b2f07645ae8103066a2a6a13cc335067214a42938b2d14a22e3a0ecc05d08362bcc0818335066e0ce45de82790072136c2cb81d30d1e1a5434c872f176e17ac57089d70f7a274c4e78ba51e6e2cec071857105c207622cbcaf3177a09e402e85e90b2e10545d241d983b22cb2081c1031676065c0cd818903220cdc39c8b5d04fa1d8239cc739177a040c59d8f37174a098c5db85eb15e6165e2b784db0072165c52181d28e73106c02e410382062d74131805d066a0ce439c8b2d042e3cac5db85231596135c74a85eb08362ef239cc10316ba02cc19a833706720b844a3873912c5040e57980e30072098c19a8aa705062ef42b8874909b6040a553c197033606240c883370ec32d3c09c8760951717a41914a81897212c428e4a7f891e3b1253dc58304c129e6545841c94db08ac6aa442f885e0e42533c0c31d1e0dec514839707923d82532c62f0d8a1b1c3af87331b36172a44ac331020e1a12449c893112a223a52ec18d05fd29363168a49828a1932128c5b5054a0a9c12882dc88a3126476a8450948307ec0fe85ca946707b40f584b7161101ee10a807b1eb11bf616586e68d1b135c37e424781d61a3412346fd806a1bf24fac4b7095e14623f5c4bd096a14623edc1c31a891f5e6f68d4e8fab2a1c4dd8b928f9b0ce431e85530c451f1627084f50726147239cc1d712111c3e26b80b7198d1bde275850c8bc306ac0d787ea8a8314a42a0457d80d219022bcc48f09220e4c1b4448187d626ba22dce011c0911162108f20820b04140e744399122073a1c4c7370a190da627a838886af0da41ab8489090a1f1422f836887b3045c6ea436986ae122424189ae86af0f641ab84390776120c240836888730da423084870906299c1ecc45f06d30d5c242848709060da454083bb14990da639c846d06ae12141dd8a3286af0d5c387844506d215f42bc83d908720dec4fa845b08690da63ea84450e1e0d5c241836909c6137c76b848188c228d21ecc7d5088a1c3c22983ad07b21c321b4c4450faa1784387848109060da4203870d06f61f322f0c35306a20d3c2f043698ae60da452485dd098e0ed46e1819b0dee188a3eac4450e1e0d5c2428483082e1c341bd8a4c888b1c3c2418487090a1114540470f8e1e117c39c470f9b9e06140c38e8f08be1c3a3e9c1510bca0bfa389c4df0ad51bde30a842b0e250f661bd87da8777183c3068dc686d312e425e838514910d5e1ab845f0ded0d5e1b4835708390da61dd86f706d2121c241835307b2101c3eb840d0ae6114c1ee43d987760f6437b848709060dec222c46114cd0d5e20a848709060eec1ec8357088a0e4c386836114cd13261bd8ee70c320f721ddc4c90912120c3ea87d3090e29ec1ec86f706ae0da4203836707760e4c222cbb3156a2eac2228af689931bdc2418489090e29ec203841c8777101c6718efb086618542db818d1b62131c1dd845c87b312242418a410dee0f6420384c8949315cc1ee83e3076a065477884c68fb3154472643d9890e120c1ec8a4888b706340ca845b08b90f6637b870d0fb2186430b83d91e3610d23ecc7d90dee06546e183ad0fb7120c51a47d98e1a0e141a786f706d2120c21a86150b661c4c6e183b50f9a131a389c18f07b61172386c4330862065430c83e28def120c24287130fb2) (ReplayFast.packedGroup 6 0x51470e87170eb517764dd83e1071911460a281a708a11766270803f07920e4c1b64513879237ac2328a968003000400481008a231aac3b241e38d3a078a24fc513093e14422d8c02d166113e627c8d4a8b0b10442bf80f68337066c2ec457383361772252c19b0949131e0cd8de88293066c0a444c583362eb2202c19b080913060cd8a74897b066c2b944b583363c42259c19b1c8d11560cd8e3086a7066c42640ad833602b2156c19b1b5d0a7e0cd8dac838b066c6d84029833600a20d2c19b098d05862c284550825043e01e821d1d6638a2019c469043e08cc0e2803305621e7a019c4b3053e034401981c504420c14234821f046a1e7c08787b10f0e00540d2833b0d8a1b0435986a71e162d4c3d687a90a6a1e82019c221060a11a418d831d0f561e1c3dd87af0f3e06943b4834f0bde051436486c10d021afc35381611d362d4c0198b32853f07142598221060a11a410f8799055a08d4119879f021e1e1c0d2833b0d8a1b0435986a706a62d4c3d687a90f160dec3d041c5896607140e0879b096a1e642d8829f12421df416187dd0d8613043bd44b5838207143cd853b0f5a12d425e87b68983016c5f144bd887e16b40848221060a1e7c3a682030c4d12ce3cb84b2896b131425a84c1097a1e6c526877e8f6308840878326896711a40eb81c503821e6c29d87ad0b6224843be87b7096610fc0b146c3821e0c8411045b184420c14234821f05520b7411a82330f3e04543db810f0c6616c43c3833d034a1b24393846f0f621b0c51c47978382071423481d70f3614ec3d6821f097a29343be879705421edc2d4843f04421edc18281c108ce140c3a6879e8f2f07040e2846903ae1e6c29d87ad149a1df40848221060a087c154823504661e7c3db87970356189c2d681fd170129360e281c105a624823bcc4d50ef11e5e76f8796853f11a410f81c5038212f40e1829e94930d8423f4853802a1e3214fc29f0542063430a830286a314ec16d419183220d422d8c1c503820b5c2d88852915728a46ea42af89620aba429cac1044109560a68254885f13f421747e189a222aa3e6c1131ca917860d985e08aab122c3e643b98aaa0ee21abc35715d51f7e1ab8b688fb70d5c55647bf86ae2caa3dcc35715911ece1ab8b9e8f4b0d5c5c647a386ae2e5a3cec35717411e261ab8b988193066c10f846901910abe25c8ed0851f0abc147474d859a2e0a07cc31901f1189e1668db88343068431346b185661ac22e3c6331e250b1e16385c68e6328a409b45b18c2a0a9a148ccb303ee2fca087c10f08e21ec2087c221060a043c14888330f3d0a4623481c5038214ec3cd81d7098a12d426084bd0d821a9c5a987a90aa214d43d1410f8e62088418284690f5a1e6c0eb810f0b621e7c41982b105221b12398c79f09261b0c110830512591b0e0e281c10a761eb43d884c5096a130425e843b0f710b9e1e4839307b90886110847b05cd0cbe0618dc285cf0b9c237822085cf0b9c0e281c30442398c57d42e78f621e1c0d381c503860884731879d065e070421286c3196a0b9c3c384690f3e20cc36486c10d7e1a9c5a987a901861f743eb83a10e9a1ebc6d487a48d8711a436181c5038214ec3d6879f0f2207d40fc87b708763d7a361c7db0f350cbe0e281c30442398c3cf879115ee0cba2e7c35716b51096234821f0465088611086c308e21e1a110c6c30b9e11a410f879f0f761e443c3879d0f6218b418588330d821a9c119822116a61ea421287a48443070c110832f8f662fc2110c1c5038211a40eb879b0a761eb43d88483098a12d426084bd04420cbc2d687b88d871eec2e781550f1207143cf879d0c5a1da42e986c90d821b0c34086bb0e621efc73385ed04da163414387988fbb11a410f82348b9f1eec0e281c305f6052c2e787868c8b127423f45cf8b9e0c5c3cf45cf88d219142e787db83ae1e42322c6450f35173e0e081c5196a070c65882fb02960bf42e787ab05be1e7c3c887af0f0e0ac40d28a4d0f9617bc01a826b09b63c547224645838a07040e182fd05f6185432247b38382070c0fb8cb08f2f13140e284b50982070425e853b0f2e0b4c3d94797838a070429d84c5096a130425e89210f6511a623487908f1f034411e446990a61ec423481c10f3e3dcc19644698f2e11a43c782310ef51e3e3cb8853156a1e3c3d847b59c260c823c7c3e90f511e3631d856a88d31e9411e878d0f6a1e5c2348853156a1ea43cf87b107ce3a1a234c4690fb51e363cb878f01421f6c04284770f191e3e3cb802309822ad41e283cf06c21e823c6c79f0f1e1e343f08a4d0fb91e3e31b8b270f1e29243ef4b278f0e29343d747db860a1f6c57dc79f15ef1e1c184879c95e706bc760485388da1e923edc1c503860bec17e818f0c2e1f6a30fc8530c3d2b5662181f717a12af60ca822e956b03342ae87da93ef335c0fb8c1e8f5705443d545578aae08ba12ac255060523f60cd8e49013a052247dc6310121210e17f82fb0a661dc23e8c1b307ce151c35e47079bba1c1c21447cf844a08d23e5c62d1d6e0cf23e4c31511f5068e0d381a50346209a3d5c1c50386179418147a7819a030c11947818776372a35ec63710850dc631c837081a7034c03146af83563b021b8c3711ecd130e3188ad489670b0c167895e869b0b2c738419b869a066a1a9c2ad1e9d))) (q (q (ReplayFast.packedGroup 6 0x18c47308dd7020d159626b81cc8a1f0fa43998f1f0ac90006000876489f3000427c449180023a32067c001019d123e000894480f7000403d448d800229ea245c0010ced10860008b388807000473643fb800215ea1d3c00111150da60008a8486bb000471943598002191a1a4c0010b050aae0008ef481df000407741fb80023b0a0cfc0010bad06660008e5a8317000433a413d8002188a080c001033d023e0008e6d165d002e1f08ee0800b002c002808e8173128c1d3408d8ac23812030ca63107a0fa4539400d9e5a228a004ce7d006a3cb2000c0010ca62aa420d80011566040455f40018002023403082a903f606640c5813d03fe0034245848f025e3c042a6800906c22dfa046c061055206640c5813d0916123c0798000801301840ff800d0a9a136c78b8139001218440258de30172227432c400183f601840ff802f055200345e084db03a21a5c338808d15ea000478b41fb883601840ff800d0a9a2dcc20b806103fe00bc006841b0a9a00345b781fb15ca19746f085c283f707ec1558658833b255c3a1895c821706b42d6887680c300340ce818b07f62acc0308b9b06b22dcc08580d101be0f34452841b17222f0426d8a7d148a0f4c245849114be0ea450f410b80c20d645b98b9b156600bc006848d0922042c56680d506922e441e383bf1776019c0478f251cf90d26006868d1775042e030835916e62acc017800d114a106c20a8b9117822ea41a484db0ade2eec0858369148a2e140fb857903a202e4347835d0e590da60cc818b00c20d645b98137114a2e441e68ab31736122c24883d3111e20dc02d8a9486b32acc0068355072e0dbc52281f70a990186559840301720034030869706b22dcc2288acd1cfa2eea1acc00d043901865cd8ab3080602e4017819d0316197c36b806103ee2c7c4908bc109b60da406f845106b22dca1b4c00d09161244414835f17762dcc22883c7159a1a345c84061880602e41b48b85009600bc006806101aa2b342a6845116e5100e006848b09220d7430882030eb21344324869101a21cdc286855f1055040626d800d082a2a7455880390ade0394080840308422aac55b857901720d742df884d0a1d0406072856f001a122c24687050df619cc3a981011be2165452d81551c8617a45244653801a20ba1fdc3fb0916123c371461b872e13d428c45c5896214622bac29305b511461e686ec888f278c4f284458876257a200c3cd1bb504e601781f70b8903fe1b080f2811b04bc449408790f60a9a006c00d02721b34043808d0af21072046c6cd15ce09ec5c5408781fe00bc1fd887d02721b34245848f017202341ae84d104061844780812900c6107433083610e7a114475f87b6801b1b343ee887d001a021c20040ff8d9a03fa200c6cd0172111407fcabf04f62a72043c00d10fa194c09c844708421b3404387bb0aea114407f83d306ea010c025840081ff021c246849101fe09ec5698ae90c362f2207fc6cd091a124407f8b950c3700641e383be8aeb1b345bf827b15c9114642a8aec888f1b341aa841c88032f2445340ff8d9a021c30d8b41157e2ca42228bc90171003637087110e021b94330867310fa10841a383fb0d9a122c24784910f7629345818abf01ca04a401680ff009600342018401113e226402f8447074615d41f4863108a12936043826304f6136c54e8a4d1e762b4a526c02f0dca1a640fb81ce90fb21f457a492f88ee1e8242ac6cd10a921f6366827b1781215613d8ba28f4311e419446cd8f421b3404347a18332122c247818b0f4204dc37147a196be09d457a42c3805e01240fb806282730fdc20b87dc810f0b0c043813916b1064e010821a827309ec56e40878586186c59a8263027202e40438a4d0bfa07e452984e31a9a2d1a09cc2c30c362cd4131819d0332122c247818b0326137c09c8b4f0f42294a30dc26704d208fc161819903162b7c56e861b0f751b360cc818b0c3704dc44b42c3925e29d420b82c30c3607d4138848f09221b3425d8af108422b9a161c61b057a0b0c1548199091e062c09c887c8c3729d430d841705520664247818b092204e436684bb04e22bd45788ae7153a108409788548d9b09c4569461b8552098c0cc861b03aa0a9453a841704e209940468af515e22b642bf825d0836006c57286cd09ba00f45738f330ca529d61388273160529365268add04de2b7a526c27104ea2d0a366c48f092226c2345c03b0d161b324d8c4f50721224e0ce81990316064c449492f84e22bd2490c1d5010e137c72f451b89ee146a46dc3610a390da6247849106d1229e5598a9f1562194e21086528fbb123424787bb1dc61f74578489d8af22b9a415c82b17351ebe3d788f491272d3c559812715e921360ea889c8cf706ac33d47dd84f62ec23ddc7bb160609ac56c47bb84f609a45a047b78332122c0c58491025204dc44946118092012c30847b1801e2a323d7c8db11c51eb618587428f5726c43d4c9bb150d1e8623b80f28f3f137c529479b87962cda3ccc62d12691e5e49782a68cf7042433d4795887e2f0a2b2c6350ac91e460c38dce8f0f00cc3ca477f880e10ca3bec0330f211dee14f81368ecb0154453471b8e561b2c43c46c3853616f235fc0cb00511ace0f38b508d5706d40c681770d3b025c04e829e8c4f051418b8e1d0bde1c6c0958e648bdf) (ReplayFast.packedGroup 6 0x25fc461834f132d094602a8990817b04f42018459077d015602a80bd03721df4128836308f20ca416981370a562b62128c77d0462184c2b385690a2e145456682d715b2188401f8b4914e60c9c1288a5a8c4306e456c869d026d184e0dc877d0462184c672839d0d360654514862115a502f602a836105ba09f416d8231017a1d363d4853a817b01543be8a17161e140c2b385690a2e14543e280bd064e298c2d4821790ce26043a689aa817b0b6c19b82dd00aa1df411881b706361d5410b805313fe23f405e80db163a0a743ac40bd85ba09f41b380bc961f1df41188add19ca2c3c1ce4755836e1df41188ed901861f5c3c587550bb226ec56e8404954b07dc66f4a179dbe1b8a02ac0550c130b742f2cacd05ad115e55a857306b902f651482db125218547248aa514b606dc05e80de80ab0e7c28a85170ad2159c3be8231072e01540dc8f191062285c09b80db0c421a74569832704a31854531405584620e5c4dd8edf073e145428b85690ace0a0c13e877d05b60cdc29d86e308ae003c00d837f00aa24a412886150c12129c2f246099c920e9c52d85831259115e76f82db066e08c44dd877d0722030c3eb81d91632037458e85b5053a0ebc22b8608963b03743be8a63080a0c9a58cc2db1c9228a43aa89290c2a296a587c9bb05b624a40ca8a29023a2b4c3b88077096e3b841c8410b8dc626244c2898d0216218a074c8671302268c4d581ab01d124b64d3892d13012c360ea80b301ba1d642608a048dc3355400c86e0960706f406f4afb8b6a0a92202c097013a101257bc24d05f52bd636f8390880b0cdc1568029020203c41534135880a04d250bce491b5632f450b4457883a05b422b847e95e3075c5a94aed8c6624d2575c39d14552ba62608a2880a73554007892b00a52a5600c839092572d24724411b82362a5245bc8b71255046612781188c4301dc3b888771dc212dc57246138c2618842b54ae7826e2b9602a811707212b7e0fe84eb170e1f0256ec60d16d51ac60eb86b081df03bc20e4ad994521a6c16d4a11896e0e42152c2a514220a9a267c03d09d607e42674ad3831a296c04b809d158f0ab414f82da94a70a04529414f829e0c9a376c3c90dd92a9616d8a4d125103d604c809f005203d43bd82da8bcb037428a8b49142e15a42b385170a2a2d242f2875914c62b1c0e246e989ba2a921f9c3d307e61ba45834ac9807e0d8405546498ad2159c11881c31e5601dc3b88f23097e298c56487591e0a1922564c1c515912b3608a869a95930ab455a4ac781ba0064011809708420c9c21784c506b9226e04f852a8e6b0e0c01445e78882226a2f2c0dd0eb20004217452b81320a7c26082da896b14ac25a453186520c9c13e85e4896b01c41e98dbd0e690efe29885e6817b02f425a83bf081e0462150c337034a16d41a482a0958327b41d489da8e6306e439842158a2e14540e185690ace2a0c14d801914c6085255fc3370b761eac55cc53302792ade271836c948b3c04515838d0a75085e19b821700f614cc522416182c2107255ac4f30b792ace31d85fe956309c41398ca6955b14fc09b4aab8b52226a554c5370349296e1948a5b064d2a7e1d78536953b06dc1934a95881610ca206c40d08fd2a361b48d0e950b397c7864a7f8c5e172a202c09f0132101247fc3030bbe23fa53dc3fb0806107253ac24d064d29ce03b8c751e45298e19a813d1273062c49c44a58a6e1292526c615149921de43b807a94b709f418144c7812e131a526c5370b6917962f28b9c81f310f407c4a49884202aa522c29d0279285e000839094130ec46e14a0580a607aa2dcc5f50b71279e2da813c8547185417682a2927b0c9c00a8320926302740f84929854a0a9c13e82dc916b24c4494893d116a24da2ebc21f08d205a404e85d693c70a6c09e4945837e0b6c14c81009273177c0d245b794fe16dc0d2492187d2287a3f4c1ad0fd123fe2f181a4914f114c26c45b98bf604f2177c2ef02d20c9a2dac5b90b6a0692337c03f0cdd229610d84bf04c1228e298813c913f08440d2489d94fe248a43bc2ef0201161e2c385e68baf0ce414f85d6825f04bc43b4899836a05da273c06709cd029603a80a49127088431d888b898a17fa43ec4ff157121de0938c8e90ab2ffc58e8d32909b01d4797482b882a305a0f8c1f102920ab408048219d42086a405c17102d6040218fc31f05b91f7669c827b18f91eee12882da899f133c58747b78842029a3b2c14902011d6606e80db02011cf670c80c3079621ac6e147339c962c62370c5730dc11c6e405871b13251cb628e82dd05b613cc5f7471b87d22662388c4db00722b1a382c4d709b632b2380c09900510ece1d980288cc72c642be86628dcb0d2412e46e18a620f12366c821140a0fa45044207840e0d0a33bca17104501ae03580088ceb0f4c599467392c222f44ab895d069a241232ec8ff04f609a4694465993ce27841f389e48ca726744ca843b1331053e0a78649829a00a2095cd3b0256325a08cc11901ed0ae60eb82b91ba5191e19b81150201188e38d8b628c23307c06a8d708baf06e40608100857724e43fe8937099a0aea2cac2d31cb1160e49183ce840b03241174063844a0762029c053009e0402016c04b040a049c016806284db09b4586457b8aa2370c1f08ecc8af303346ec41078882)) (q (ReplayFast.packedGroup 6 0x15402981b91dbe32bc07dcf190ca502f602a82a9046202f407ac1d513761e2c0fa40bd80aa02cc0298cae81673b7c2ec40558efa08c402a85670ad2145c28a80bd01f60754729853f1d4602cc14d8019003602fc1ae8a630ae603d40dc86471baa054a07ac77d04621e2c28b851503aa02cc729829b06ba1b8410a80530abe034476f80f51ad6358c67e83f31acd0a865ee81f718cd062e319833c81f7014c07d80bd00aa3b7c65780f5037239dc76f80f5072e1e2c28a85170ace1df416b8ad9007e144c324818b1dd21854252418b80a6145428b85690ace1df41b083bf0656062c20d828683170d2424681a5156a062a07ac2db150e1b8a05ec0550f8a08c44dd85150a2e15a42b3805301f632bc05e81b91cee014c2b385690a2e14543e280bd03721df43988a7b1e320efc09b81a5156a226c57283b5033e191205ecedf046226ec3be82db0dc63b946f683830f5616ec09082a5033e02f415080dd01b6101407a8644854339241e78b1308fd0156029823100a90a3e339895e842f00fc1e6884c83eb26744bf894b132618cc5a98db7067903ee05981f7154501561ce89bb0f8d014e02a82a100a6242c48280fb123618cc160833d0d8a1b043af86a7029e057c0fa85030122172c48385a91d4d07d602a805301f6246c0af890b054224141608633067a1b04353814f03ea241c56e8ea683eb242c1608633067a1b143af85af16f624740ccc477121d057e0dc8edf122e10ec2ea891281f70a840298905121601542af80d1109606ac15f833b0d8a1b04353814f123618cc09a828f01f61ac20a7c2310f52240a07dc633057e06ac19d86c50ebe1c2433d8efd085237743ca80fb0b261cea09ac4411dbe245a029c05300aa04ea029c1350ace140c15080550efa08c41648053029e06640fa8085161a02840a08329064211cc1ac88470b5216ec50b819d02be2e0415c89c482bf2614431815f118107d6118813500aa0a84029814f03323a8c3be8ae903ea39241d38216829f014c150814f0142085e23b8328829f04d415080550462394c5f680530592159c2af80d115aa053c2f484a10e8a199c36b800302aa0c841ac84f3042e138446d421795aa2fb41a2813e829f0a843d0805380aa0a8409a81f50ace140c118814f033213dc02981b706520c8410b835883330b245c9873c829f08c42fa413580aa1df40cc8135037208c46d2814e83330a8449782a100aa08c4442846713761ed4672819915d624b23dac46703d607b40a78019003612dc25c8183036e086412e869b8f6a0ca20fac0b303ea1a6a1a6cda5120d0a8602a834d0542140c2b383c50276212a1e2c91b121618cc166833d0d8a1b043af86a7078a24323d4c1d513762d4c3c58910878b246c48582cd0c663774489823112063b7c29a8917122211045a988fb03aa0f123aac3cf121d1ac648983c59726241a150c055054204ec16442a1869a0a8402a813b1dbe17641e280451cbd0f1676f85d902c50ac623083c485472fac4c682b112d90a86151836100aa04ec1a685150a2e15a42b3826300aa1df4118855f059217d415087d50a46285c6a98c070b6700bc217c4d7016e074a151c34d00aa10bc2d9813b0a2a1df42b382310ad2145c150852305921d5475180bf08ee08c43be86b115d20a8425f8523066e0a2c131855f08f20c9c12682a30f9603743ac887702a2023c3d4824919ee343469e84d7152638123d4c82f1a811d562af871997da04fc124c4d50a7a09243a245b3885e01542d9867d837236922d9c34d0a2a1df42b38055046215a428b842f05420cdc28185b3033e085e2d485bb142e085a2d9c42f066e0d3428a8055046216cc5c9867d153a014a2d9c34d0ad2285c745892c885f015409d871908ee1c641a680550eaa0e5c1c185670a6a0b2428a85170ad21df434d8479064e298c30a842f0b6610ac3d487cb013e05243ac47cb9c92160c18147a9850210723aac2c90462394c39eca1702c51c661188055027617d234dc0b303ee2a8209fc13f18010d3634d834d12191ac633e8479064d1aa66fc8d50869b1aa434d885300aa11b409d85d912fe26744cf8999069a11e446146a993221a6e1cf869b0d3b0d84487469b80aa1a6c2334199846206f431e819900a51a6e118863993760e72006c035001918862208916859318844c682c910e5188616582cf10c5184e4a88b531365053e233888503d62814007892a829305240a745f5929a26044d589670d62219a2ecca0f133912560ff81f517d10ed61da87d6888b1aa45a9433f8166066215cc98d119e18e419f425192ba11144ad40558bea179402a82510bea184c154801505060b4c18e8c650a0606e476f877d046214542628831026e3c641ae8a290b522ad404284bf0bb22b941cb83cd0c4212543a1898512ca263448589490c620ae224ac4950e323d02310c989119627145768976892b1254310843b134518864c688cf126a25ea2ecc1b9026e28a43eb878b0e7a1b7c2ec8a788c27214c02a45f584a23b7c42380550c760aa411882dd05b6005413e83370e9a15ac50b85030bea04f42d4810b17020ea44e2425188f6015602a81b90efa04dc514889b04a117462c885d10f9514ae0b48758877f375434e8a2880ab094423682db077e0ca413e8055055208c43a68a1712fe11661d48998877f11e41284363933e) (ReplayFast.packedGroup 6 0x4d448d40559dbe08c4029805501f604c44c4898d0c62042c0fa8957058a0c1408181d70316140c2b382b71182069c186896f06b216a441f42b79c7205620ebc98d12ae0b144a4896505ae075c3e681eb198907d64c68957058a25240dc8305131e0c3c18c83351182052c0ac896505ae28140eb8cc482b304543ac8898821703ec098898900aa014c18281f50a06263431881b90efa042c46084c30e461d7c6e28158854704542ca41f581f60e9c07d8989131a18c4098805500a60c143be810b0316230428181a719021c8c3af8159022a0b4c72a418b81f604c415b897e82b32634151809112c904c607d898900aa06e44c6843b1e32261207dc05301f604c415c82bd075211ec0c5413181f6056428180550372014c11882bf1d4207d4098846b1b8a0a8c1d4894f138a25a41a089ae82630c144cc83a905460b2c440824d026107d602981f5029d0afe15c8053060a05643be82e8857303ec15f805281f701547428055037203ec0ac8053060a1df415c82e9898a0b062d18ab2857301543be8053060a042c0dc8345057210ec78c82e882b3014c19983b5057a05641d4818a82b30b040ac847d13210ed642981588683075c2e3851116a50ade11882b707390cce02a81b901f60b060ac8055037208c41ce89bb08ce214c74142bf83ea0d1402982b905960ea215ec2bd0596257a111c7591ded056602981f50286053c11181588573233c18b89cc844701540dc8053060a08c41cf839d1376119c1698ad9007e0f34055864500ee231476981fd86122aba0fac05500a6057e182877d021505664b08133862e22f2085c6ab1ba902ee3be83be80ab3b7c0858053060a1df402a89890176263c4bf8863035a140c26282c9131a2acc22086311e3902ee02a8989021615a42b380530efa02ec460831112de25fc43185030a2e1454164898d14c6110455540bb80aa0cca059c5db1565015616480551332015405983a880ab042c2818053060a1df41648055098a2acc2c680bb0572168c16e40bb875221bc56589c480ab014c05d834504460b2405d8053068a05640af81fd04620ae402a834105b902ee164813303ea02ec23c82be8177042c28a85170ad2159c029877d0176271c16d830b0b76298c4bb42bf857e06ac1a186c90e4e26ac2208a3883eb0b240fa413383fa042c16485150a2e15a42b380530efa08c4437834d0266298c37185bb00a907f608582c90ace14d40fac1f502b3285c1d4410b821625fc76f810b01660b2422c4133875221ba085cedf02b208c4160898d10c625244c48441035a28e4085871f0df20ed43538b531305042e4c28863131206b44c684410462252451c810b0e46260c384878b06de10a2085c863130a04244c481ad131a11041648a3902161c8c38f86790d4e04cc0fe8b52876b07540eb8b9312c90cce23c898085830b240ac82b9075202ea111c2c9075102ee1648231138a253c43781f50c6606ac37c8343135e1b042a580bb0d4e088c0ea81d7172625a215cc2c904621b8c3ea86f900aa27144a7886f12d226bc0eb84451e0d015637386c10d4e0ae4220805510b50ae64a8896d03ae184a0c5c95d0626232a0acc2b903160ae4431898d05b60b7415482c1118205644c285bb02420e9c118894910c6263402981a106221c7c4b786a7054a07544dd8b53076905661d38109035a120c11889490666014c0d087830e461cac0ac87090d0a10a405d836f076b1e2c4c143a790a6263a1a6c875061621821a2ceaf138d0ae676f82dd10a60ae4160823100a60b6c16e815f06822a1c16d81210b760aa44dd82a507522a221a0c74d049a2a2419ec44111010b0616d833700a60c143be81b705810ba6464831713790ae676f82b885830b0472481768583025c04e816b158e1d6215fc6330c5a273215cca1705520ea40faca17046227144a7886f136e07d431981ab0b5a0d0c36286c10e121d7c353842914820dbc5a9878b135d0ade4dd82159986080c57141f5938a21bc4db8633035604243ba418b9dbe26220afc875062e21120a7c99f062e230a0a1c3150626234207acce50bfd01564348af110bd014e0a180551236014c2818567078a212c0af81b912163b7c48b81b31eca0d32029c14300aa246c0c5884b02be242c02980d11dbe245c41986c10d4e053c07a418b80aa242c48d86330286014c06881ab059a0d045ff8d350d821a9c0a782b71975050e02a890d028606e415480551216246c0c586c50ebe18cc0fa85690ace140c3be82311dbe145c28a8917042a172c47d85a90b5a241c531891305a627f210ac2151235050e02a82a91216246c0c586c10d4e053c35d86c50ebe18cc0fa850300a6212c16d8ddd026a0cdc48985cb024216ec29d8605054a08fc48482e90282050c3ac8b1483eb0154154890b1236062c36086a7029e07d402980d11dbe245c07a891b0372085621d8f19122507d602a884b0552246c09a890b03560cec36086a7029e014c06880f5983235cc15b8cd080ab01540fa80f50cfa0a8a07ac05503ea03d4029823117fe07dc65d87cd1d4507d602a80530462157c1648bff01ea34dc0fa87c503ee32ec10a8e5283eb2ffc697803109aa38a43698e011c0a381c0fa4215950e285c69941f599ea076469840f580a6015405ec0bd040207fc60d40bd9a6a080c5ff4055855208c402a80f5017a))))) (q (q (q (ReplayFast.packedGroup 6 0x301c01782c70d52058c2b38d531a92135c19983d700b603541f48c5110d2219c173834287af075c6a984d702c6301c01780530abe20341b083439a7e0e5c1af84430da6116c67c433390de016c40942c783ae046c603804500a6157c39d89170ff2071c6a8853909a21a4439b8f3d0a1a350c2758cc513760726603839f1a9203541f48c511222243c1e483e0838f014c3fc8d4901aa0fa46288911121e35342b382e71a7d04b61b08aa682370114029812d0fce21bc39d86e303ae046c43483e9065a218a096cccb025a11044ae81d7008a014c409805b0392071c0d4873b0dc6157c08d89af01622a9c1b0839718020dbc4a986d31c02262431983430d92302c377853d1d9e14941eb412d99961b8c0eb804500a61cec43989c5102e016c0298817023630141f489b28237014c2128ed90aa20dec1f1811b072e031c1b38028808b075c096884b10e621c428482c7008a1ea46a842c78e760b1c186ceb5154d0b1e371812d10e22174437884b0e760b1c199887b09be138418683e7072e0dec43443338dc621bc3c18aa6858f1b8c096887110ba21bc3f383ed06661d14203886d0c860b1c43a464390e621bc2c88dfd108a11e45534333825a212c43887e70f6a21ba0f1c85d10e6212c0eb8e7310ea1644321412d83ae04b40f184730d5224620f1c12d03ae1cec0f186a90f15078e09681d70e760ccc0f184411d6a26aa0f1c775138904b60eb812d08e61eac48c412d83ae078c3d5812d12be11044ae412d8dc61cec0eb81e3025a110434187cb08ee26aa3e5c4411ce626ac5338e6b06191a0e0eb88171d12016c602412d83ae04b4163c477154d04b64e28e73138e164460689a7025204b423089bf08f21a0c46541e38a06246c4828917035a110402287bd1e9621ec27a8cc51a861f2c1638b2103c51f2e48b81e507da13343fc47c983fe30d23dac3ed13f11eae02287a990f6058a3cfc419072d1e561148f5a8f17243c6a683611a7d1e0e5338a5713f1190e3218c0c8eef030411947758a1230240948c828ed7014c40d473b8bb2075c39d890c8e8b37b46a78431086613fc5e3473d843e08ca08fc7d503d626ec0f6811f1de11cee02286a91cbe058a370c1430fb91a16160825e857b0af446f86e10a120c663428a01062228b2189c313143a0c6447143398c661dda11ac339046708d4119472184d2344a37cce4f07c11b9e0cb895886270c5418988f48dc30af446f850911c11b5e6ba8d730ac235aa2abc24d14c618542da82111df2155a360c0f306811aee07784a68d4f25cc02a44b598da319c64484b519150ef635389db11aa0c5c4f7419b8a5a066c1be83bc846b014c11a46b191b227c44ef85ef13e51aae29181a486a70b041a946a78d4e289c18c88e48d4f0c4c3e440eb9a3a36246be80eb1a091a1647088ea8cfb35846438cfb10b2355a33dcb4b07c119e64358f62854b093452e82a48ce7014c75282328c930df4235c3af034906360c6846a82df05cc0b6810082d305bc0b481008c5b186452642c181da0b02310c90d133a14244cd43bd8a5a0ef2302c41d14f2114c3b5452d8a5a228a2d7c6050b5d184e29487328c0b379c41d83e914c117d6206841c802f005c4a145db932a219421f899c8baf105421945b7807a16da0a7c14f12fd175619b89e68b973b8c20e4583896e12bc25f85828b8f3c3c25345c5851229d414242b78a663ae415b821a8b6f00d401c8c3c8b5f20e452f83eb14e116a630b801514b5167e6508c5b02ba35aa2cac9ab10ce10fc4d14593976a28d22a5c8a7079d144e25c85c48a230c5c4fd4279882e09e2252c82f1b0111f625e83e288eb093417f861505490cf620e845f0825052e46e833d029511ce54589c884cf11cc13a826718f111ce68b8269192111ae0c28176811b132c046445989fa3722222c0970bad101626b854087e7088435542af897e0aba15fc5df057d0f1613f879e877f014c212433f83aa0cfa1dac62f1c810e9e21f8e0886b30f844dd434d904a248451143458ffe250a1a0c9a7101a26044d083e906e10cce310891a84ef09d413b8c8485930b24480422380a61094111430f883a1194209430d956231fa158c2b1079d0c1e2a68d8085d32a1428e42c181e2040215fc25305f90af615e8925062e0c2449342bd917222c445942b98b3e115215bc2f7050d0a8e25f8533156a04f20e2c1c5086908c61848a0a8447115455441f591a6276418b89e883af3ac443987211319062e2db813c82672584099895682bf0c3c5914159863a062a09ac13510dd052e1a688628287050c7a3898e826b218c43a8e71108904c666781f71829042e28b81a481f7025c04e802880ab20bc6ad405380a60c1402a890b01f604d4098891d02160cdc18282a302b224140a58306826b01544858053060a212c0af891d02160154485815f123a11d448b813510f2246a09ac05502be247423a8917121606ac3648727123604d451c415f81f60154485823100a60c1418a8317061624144578909036e052c126884302ed03ee02a8053121603ec098891d060a057c085418b8bb60b020afc05302be03ea098c1b9060a1df418a8317061624144578909066a052c355822281f7015407d813108de2472098c0551216014c18b8471115d042e45783091212176c18982c1120903ee02a8917120e212c48582b30752) (q (ReplayFast.packedGroup 6 0x10323b6c9ad118a26042f789a48ec71784372887e8ea3125c3a1871f0e2a261c4c78e9b118118b62f789be83d312dc0f48f0d04362af22dac23314c60a6c2ab44d982de1d340208eec823b18b41538195023a1b544d8441192460204208440d883a10940df840d115a073422d85b488231044014440b9246020426c84111db200a201dcd59007635ba0e2c0210816071239dc0a902e21eda372c1b10fd1096612c86e48e5b186429d82a7023a251a38cc8d711b20fa43f84403880613e2247c48f05b51c061418e728d6f26c41cb465797ba080c64840c58cae1344448402583160092048c0c50121143e2a3850e83e307040f8452f89be1cb2151c52f0545189e0d5862681ff03fc78045b58d6e26c21bfc37f0b69120640a880f0902204a124c24914711b865ea820318b919ee3ca813c8327064c09e42778cf61e2a124c1ad049109be13782770fb9062e306818a8c37186c1cf46c383621fca137c27104de09cc64a44bb9bee12ec11746118c22315a35fc9ed087627aa065c3e11376032a35bc0c7097b12f46e146af87ee17ba355c1bb026d171e50685c687bf0f7c16b42ed852e0bb409e45b5818e0f8a12cc33504b1168601480c7141116466438129181d14462c889f683e70a4c0f943df8b6a175a065c3df07ba032c2d04177831e061c0bb42318f5e08c428882df06221eba354c7450d8519e61c28a86818f031c35f46779b4228da30ec0f3042903ae02a882f01d5175e3cb82d68b8b33640fb8c208b67299435742e78d6e10a2118c2311439021e2da8086857f088415f82fb09660b9a2cdcc2303ee336a12ec25d022204da0c5c6150c3218740c544679de6353c3c541938a660bdc0c9848c88bb15cc22e40f58c7603d203fc07f0da910ce47883e911dd00ee16c803b00622f72056c0ad0bfd10b60fd87748137028c04d829e861725fc4b8830b133d0ee61dc8a948813291c41a83e914a90ef646587ef07d2231a0cec15f03390ce619c891686271fec40187ed100907d618981f486c73cac55c842686a714a416c43438cee286219cc3e912210c6606a87f8861b269c4d083e91019094e585889c84470f2c11142498362069c3f141e389aa2be471441cd883a10b439d40e988121072055c8e1063101160f1877d046a09240748045039a08cc11e839d0a0a11bc06081bd1d1600fc20d8217079a183c080800104a60d6423380771216246c48e80ab02ea0a244be42539a9e07a40908af5055909261248253047a08cc022846f0a0a021422f847106c5094e074839e849301140e680e981d2078e022816788da2642074c04501d208cc2708167047a3d2c28284710685059e02280e90efa0e4c31e85670a2a1274238818502ce078c23784e106520c9c2e2828514c6094c2eb85bc83c7059c022863d0efa222c074804502ce0a240298471093a061409d83930a060b2420a86e1086621744af890512ae201c19c895a82cf106c074c77d008a0e5c09d823306de13d416481670a0a08f42af8517093a0614236880d10ce243c02d8c01181603a4124867f0d55059e022877d02760b241cb84f5046608d40b3859b047a14640de8e8b08de030426f860f061a078c117805706a6025c498435385120ef443341e38efa04ec0b3823d061a182c27a851909be08cc0608045037a144c4fa823500ee1f3c21381e3013a05ac6d182ab055a00041a941e385920a240f183bd877a21522cdc05308e211b40544167808a059c28f80530b35059e02282330b66014c74580db08de183c6df8175064e0d0c0b3839686870f341a1416789ea146426f85c502ce258a2d9c0450b3711b459b4507846614160608b02874f0b0412e4343807e1eac055833380ee0cca186c46d0089073611981c98c7a3a920e3c67906b1058e3fe893307d224da096c38300b1011609d80448123084c1174045808a02440b1812d05921aa448d89191aa2141c2828263039a1a4439b8d4915fa354a0b1c12d01221aa4029812d0592301c2cb82330122245c0e487f8825b024418685d88123024428f812d0122014c2cb82c9180d047e4d08b630ea20ed2083c86f14ae21c2048c12d0a06024427b8107008a0244321812d04c6157c1648c071aa633e401780b789ae074c29480b68123024409681631236245c4258913074e242a081cef3046502460968503008a098c04884f7023e1d141168103020f0b243de41038efa040c2af85690a2e100c16481a5180e354c29185b2812304b4281804504c6058c5c9891b122e212c48386311e6202443b681071aa61d8c2cd87271b1a071c48c427987c6032c751413f813e1c02096c5d9025a0b2413c851f19960114131839709ea2a9c28c847708f2137c09f4279859217641cb8ccb008a098c13c8aa708ee11e409fc343105e04fa13cc5d9072e1b8c1bd85150a2e332c2af877d008a16740d2852304f21c6224fc561093d12561b481a482c712540b147ab89c221ea3d4c4d717ae29f4623478b8aba1e2a354c6a904021f223c5c0cd045d1e0e1b080a88eeb3af40d2473b883a10ac5094683910628d2321c225046514961f082328a1b089451944f9827a13e42de445b8032006c59e800087af2a0c1128b0886b308cc11e80c1045d0d0e2e28d4e866708cc11e80db045d0b9e0c7822e858f01dc055411b86b212ea022c73b008a157c02981d70236) (ReplayFast.packedGroup 6 0x10ec4648ee906de0f52199c0530fde18c4535805b115d0c2630786191c150bd646582f705ea233431a83ed0fde002c2668535108a0dbc46481ad087a125c39187090852233a17cc2a900890bde1b088c485eb232c02988c3077a014c3f781b105ee140c17a88ce85ef0e541bd88af119e232402987ef036210ec51c872b0d961bf446042f58c620e5c022837b0552232421d878485e3233402987ee855f1adc1cf41c3838604f208fc00b00a626ac4d48867121e269c34f811e84c33ae433d41cd80a6002c23981cd020d09761f2876884ab04f414b849084a300bc5684025870a00920f6c29b03d9088e1b380408433242c48d884b0c46245a109c98307ce262a108c4af078107362208e6a838f18342c540bb92f202ec54441c38a6608620dfc9e50e8627620dccca304f6365a0c8c8f31436293c1a78a5882c30dac02040bb87ce02ea0acc0bf018628444e741078016014c08341439e86263a099c42b09fa16042de407b9d9a275c03d41138df2119a077c19105f20d8a05dc983118e0c244ba407d80fa0b0417a88a4813308b44f1400b81762b34005405d828604ca005c73101b606e40898099046a0e7c029839709ea343c077800b04423c6409b815900ba08cc43583e10dbe181204cc1b9026e1cc4005822100ba2642047c8491cae053a02ec099013e0a7a005c0450e62036c398800b00ee01d4010811303723c6402e81bf05060584047841c837f1cc40058075022606e403b81bf0d35002e398811303723c6402e81371c72044416b8283083a058404781c30ef6027c30281b903861dec04f800b13220e7c1cb84f502b106fe09b8115055e09720cdcd5f183a22a466a408f94b616a42fd8463011d044e0898044820308d408041138226066c0dc813707e61114119419d846a05a20cdc8ab0225062611a8a4881bf1ddc06f41138e6200fc08984e1038d044e0cd841b037238e47548647026e1cc4110803f0ef601dc0c481131e3206fc0dc8221007e1dec04c8ea91c72191c418836d09620e9c37341898372088401f877b00ee026409b8ea91c723c6414381130372191c0c481bf1bb506260888053095a12c439c826103120c020cdc0530bca06740dc81371c720734398803f0b52084404c819b053d08460298ddb095a1ce41ac41cd8372070c398803f00ee1dea0cec36506ce06740e3c1b9026e014c3f5887b1e9628a4199877a833b06e409b81131d5238e43238f19033a06fe029839d1a9e071a0cec36703723aa40e1877b00ee037a0cdc1c106b1062630b835882bf1c24525842881d3178437240838bc21d8c0d488268077020c212841d007618ec231814b08f617fc16b833703120c84119839f0aa60d7453d85d50b76104c10882548077020c16e82d7022a06742a785bb150e062401d8dd5065100ee2128e69004a148c0748455070610742038a431dd60fdc041855f055237540e6839f0ad2298c0cd8a3b02be02140cb895f0d6206fc01d871907d2277457689d4837f206440f881d0bde1fc20cec08305ba0b5c08a8337083a10940c48233033a0ca4191816d08ca05bc771822704560f0c1ef419d81060b5c19b841d033a28347718df3052e0d741cf419d810606240cb82330aa60b5c19b82dd1dd60aa4212839f0a2a15a453d81a506b609440ce40cf819e2b020c4c51709c90566573839682971314672411d8cb60a5c3e940cf8d7e257a041c083019e11941cf81b5083a3aa471c8831072e0f6400089470239033e04180cf073e052c13e8477064e0cd428b8515083a10947548e39072e23fc178815903960f2c03b800b136210ac1ae41599d56152c02081588297020c169841d073e145c28a84250296009471c8831072e10ac1438f351d7a0bdc1ae41738ad214b20a5c0cf0b8e0a1a067c083083a3bac212839f019e101c23f84c5046a0d742158396819f020c20e839f0a2e14541698eeb084a20c41cb80cf0c7613142b38402819f10942fa845708fd020e212839f0a2e0b6c1cb8337010611e4238841d08f6033c090814b04fa2cdc26c414b85b6098c143824d11422a9c02a40cf88ca107416d8337084a3b8c143831b02da05cc00089b1128e033c1ed811d8ad2023a067c11b023a0f840c44083873e0e5c16d85170a2a1094041827d019e11dc193814b1dfe1d341c183811486066c2f182110445052e04180cf08ee0c9c23681bf08c2107413e839f072e0b6c19b8517084a052c44681cb0796129c4d8811b023a12fc2bd414b8a2e14540208eab0816052a0acced90821052e47f818f0ad2159c04740cf810609f41cf82db066e0e5c28b8515084a02a402080cf0b761d341c183811486067c01483270292084c47f40cf8106107413e839f05b60cdc1cb85170a2a109406789d11696052c237849d064e060c47f414b837e274c31d815908b626c44a383db011d033e13e839705b6145c28a842502361cb4067846f0c7a16d419340cf82360cdc21281bf046615a41f0855708b626c2041c39f05b60cdc1cb85170a2a098c212841d17b60a1c1578a0d052e0a541268589033e020c23685c708c206fc2a7838303360f2c21081530202033c10f88e9105e166c0a582270cf9066e02083b31d55020e19b819f084a145c22a83970a2a02a4020840d1dca0e0c0e68645005218f40c181870122066c55f8082881b1074209833d13a2))) (q (ReplayFast.packedGroup 6 0x65a1f5cc9100a6324c2b0899a87d3319c644844318d904e626b813884831ccc120866281fb038c07e43e5887628e21efc2df1c9d0f56089823287870d8401d43c1886e03fa1b8c4cb06e10efe3e2803a80bf035401586610cd2017c0038e16877b2d2c3e98e4e876b134c0488748861b1a7c029830c87670a0422443a780ee112a1bfc0e31d75024634a872f0d2e00e413d856f0e060fe2011c02301210b2e1df82ca838b004c0e2401d803a0dfa074c04f14d9020e041849301d106ce0d98493108e002c361439589fe1aa21c4c22108590e160db84c686ff003c1bf40ad844202b21c1c84b00161fe21c0c035085d0dde4f289e10cb20fa43b54373805e00e45ef43239312271c12e89768633134426e8d8282d30c6464c81691a990c660b4832317c20dcc1c98c9d00960c64382878f0c950dce19183190a3d0c8e1918be086e315841e987c306e61d021b5c56109a2331c387869109460e22191ccab06460dc4653432399560c64101891886332f8418c8c99006232b471486d90d3213540b481ce863305a45f080530646310418c8ca68647014c1b58c71007e2c5c65681690792327c293832286d705a4656852906472f842af8aee82d32f840b481ff190905a61918cab17c205a40fb8c6a8647080c5f0416997c2070427b8233043e0894116832318e2157c0298569194e32b42948bcf188200bc1bb82d902d232642708a6305360daa191c38305be14fc5f08aff043e08941168c710702043c1708c95195a08f401787050646098c712837718810c8e0688aff06420c8c29585e91d9231021c1ccad04662f8410f822518e214a4017870504121a8434781d304c6182411e4169844a31c4115822d0a7e087c57f838102d208946388c4117c232b471f8ca682d305a4143819712a905a65f0802f15fe05a41908cad0e0a098c29481d31c4608221bbc5290a7e2bfc16f8233045a08ac1c0810f05c20dda1c0c29317922c1400d848d0ad221ea1bbc4d715fe32540b48321064e098c2f48e9303a505ce0b989f486e713a436e87370de60dcc285843b07dd0b0e161854d0246098c16e43718ac232b2062c4eb018902e66e086db00960f4c05c83768317071430a86190a6e062a1b6c23d0466154c11743639c72226219fc561099d0cde2948e111c0902460d284b3012107b630a860d067e07b2142c71b0949083e0108011041e0812128c2031a9905760ae817e83f33d2c1ac41d7801615d20e8c4db005e09cc0ff81d0821f043c01c8c7a821f043c65c81d71a5613ac0fc84d11a4e34b42b0843883af075c5fe82510f8a347a128c10f197231ec1b188a883af043c65c8d21009a31ec5fe81f703ae1a5c32f85b11a51075e69684d71c0631ea087cbfd04a234ac69682850f56347c11e800b03ae098c0874285967e08cc1288d2b050a34b419b8c4f005e089467985290a7e157c02982d91a3e00fc1e6873a86d714fc71e82db1baa072a142cbfd1a2207fc63d82850eb909465fe820304660894679821f0a721a3c35084d11a5a14a4105800704a231ec1b1c1291a51075e16e81d71a210cde1198d2d043e08946798bcf1a4d0cce3338e1686230f246ed409380d21a8c3328e011c8a024c1888540861318342eb42f78c02071439a42f58c1a2b12178c2dd1cde0b6a167c5f70be20fec24a42cb86c215441bd839507ba338c28b851508d50ad625884ad14d106ee18483368077014c01d41b1801608f20bfc17f0666232a0bfc1b1119205fc0dd88ce82ff124c0bf884500160b3c3f741bb88760b2a0d8c17f108a06ec4668eeb119606c409d82a9065a23020ddc8cf118605fc42282f10b7622fc78c817f108a045c00587ef030e06ec46088cb056a2bcc36486c70dde0bd474788c685eb05fc422800b0fde11341b782f70a1d0bc6461817f108a045c00587ef1b3e3ba4463836f089a1bc4365813b05522bcc46042cf83620fb446642cb918222bc1b882cb119d06c602982f482ff230c19988cb0362233c17888c902fe0dac0298535127505fe46788af059e0ccc465863106da06b424d87230ebe05fc466850914fe181c420417f8666232c467863106da06b424d87250cd622bc16780530fde016c0bf8e7885e322bc1678333119618c41b681ad06c62c84588850900b60bc21b1c8af059e0ccc465863103620dac02988cd0a120f9c1b1436d8666232c22088ce86d70ccc17ac1b111860bd41de43638e0e231c1b784cc866f0dec1dd879107c50cd616685b28363230c46781b1066e002c1b188cd1dd60ef446588c7066a1fba1b1c1b10c1e0d8c6f788ca86c7233c0d88337118e002c3f783eb06690cde30c8ee7066d06c642281b1066711b446241b1919e232c22081b1119a154419988c683630d8c3f783ed066a06c21b1c1ad00a6233446788af08820d8c43588c686c718d41f38e5107690cde46483d10aa2233419b88cb06c60fb43f7800b108a233c45785ad0a120b3c2f34363919a233c2d6843b03621fbc005884516c61c8c457875f0a120b3c53f43378c1e0cdc74587ee866f15442ae865486130dec18441b1836206a4463855d11761544466862f066e2d8a0d8c8450b9a232c42288c70aba22ec2a888cd0c5e18640d888c31dce232421d8761066f15244574335836202c419b8441066a211219bc7610e561b2c46086fd115d0cd631885450c32) (q (ReplayFast.packedGroup 6 0x37b4483833108220e9442580e7021a13244888339074636cc6a3808901a5062e39586cb0ed2242a09bc2170316296a04dc4b70771021e4fa808680331b8c17b85d88023088c0da8dc507b204dc00c803f0016109404d81751d52004423283850b4a16741578397073e186c11c845906910e162e58286840b10ec77e884f07c9006600584250031073616983d482f708840bd41c58c160e220c7c0110409062e01f838480fb17f45294027831e01f200ec0270389006e00d801c8027004c0c541018926073203dc07b0201023e182808e859f137c16741e98ab607a203ec18300f90ae61d680ca82f705ec2cc82b888a3030c1bd8e911d1e0e5c54b8a28840b008403b8204889b136c26b8d9882171454085444b8f4e1b520bec56702f90f76029879a84cb098c1328886874f19dc5188828870b0f341d3435d9316014c404434b8c6618bc4c542c7937613ec1f140518f160142144c1b30346239a125c277044a119a0fcc53f0089075e20d861a830338bc1ae4157962e0db2064c45102ae032406d80dd0726060411082870512075c16080fb13fe062600582da830305d40ab415b8466087c2348ac682af11441b0803f019203740c482c700a61384022853f03f103262288361007e2c5c064866f0f620114039828717920db2064c4510f06055c2128451007e08cc064819d047a14540228b55158e01dc1b6415788a2008433740e5807e092a00bc017116d024e37684e10f8a1f641ee404781ca0d2c29484d700d200d40e98e251d2e10bc004868f0d2e1a4c05786290d4215f433380931c8a3c9c2e9815b02ae17b43b9866d0302011c06c41f184060daa0acc50100ae07c203cc3c9007e01e402b850103822a5c053838501ba05640f8433381aa135c567864b0d2e001c199444980a610942ce85a508a911160b5809d012e0ab420343ff9db60ffa12cc27d04b1078627781e086a309f41a842ed9d521b52132c25905da0fea123c265048e159221cc00b04fe0b72219c4330fe910de00d840286af0d5c119438581b60e12216c053084a1152215c2290e1500de01b874a882300dc44a43ff806e1a1a1d5c0370d11060601b8180874b00dc328435f8bf217cc09e42a1822a0a821abc09905b506ee409800b10dd02d638d8053016905f626f8369034900de3c487db06ae00dc0948487090628f44a940378fbe106c01b87b90f661e740be87df007e0f340dd87a307fe1bfc37d86eb0ea60d5c57085cf074e05d43df83ab152e1e920ddc17d082a1f7a0bec79d0f66134c01b87b9090a05f4301803d08221e8c1af86cf0db2370434c83a50b1e1e942e783cb08a605d447b864d0375104601e86f4806f1e743d984110fbe00dc269835f0db21a643a483568823104420a87a288231e241da83568123136c04842c3853a01120ddc489143e120c5118487144206ec50a42ab8556104212ac7010bf20b0a11cc6170472370a00cc00f00321dea096c1e7025908d6175825482e708d40b94429846a1aea167c235059d098611a826084ab08d412a407b846a01ea03ec23500f9026611a809885db08d41764193846a064a210c2351015104e11a84f8882308d434242c1846a0b020b7c23502dd0e1611a8384854708d4151440d846a16e2205c235128907c611a81f0880f08d43ac4001846a0002201c23509190fee11a848a87e708d42104369846a0fea1aec23506d10d2611a835c83fb08d41a4419f846a067a09ec2350279050e0bf81fd02850e2630a893883f7154c0fd85170a2a227c1c443e98b26014c41442c3846a2a342f98700854308d40da876484f300dc1a941d18c9212f2097c5511de609e2002c2c3190e0fa464884e1025e397c1618c8706c20fa464882c3190e0014150812f191a324c6458bdd01960e4c64483d3007e135c0e8893f106e2c5c0ff805b18da31f44478b070a7e1aac6e085af0e7e3ca2150c2c3190e001401f81d1049504be1618c87000a00fc0e8812f04970f24580412f87d232441618c87000a323401f81d1025e0e4c25a81ed879a2c5a097c2c3190e0fa464884e10802001661d8bdd191a0fa464882c3190e00143e28c88800b03546498005198e07fc63e82a11cfa00d41618c8707d2324427081ed18da04bc33a8c8a825f13dc097892283db012c1a380d51926001466381ff18fa39f413182a1006a14a471f8bcf04820b7c10f81f318e504be11a84f7044a394c52881ed0526177c0cb835d1a1d001664980350586321c1f48c9109c2135c34786970d5a199c64680d51406385c71380051916001c636864b054204bc27b82251246394c528856d05160a4c16f824b18e50fbe02b8a8287d332345ee85390a06195c649856109ae1a4c3488e010e6e381456186f707d10fae26b8e0485872f7416186571a990b0e16181d104790b0e0188c9309aa157c2b38569008a38a436c86d30cc238047028c6d0386319c15082c2838708d45418225003207b40e140b3912602cc410412f83a231f409d81ff025e1f920e8cc8d03a20fac1cf80d117ba0fac64386e918ce13dc0058053008a343c18f43eb81a22f7464984d70c9e319c02983eb1922195c2b0891887d7014c3d541d183a2014c64983eb0ac23244270851b054224321f5c0531335074664383eb192613545ee87570db21a6402980d10dd2319c28d84df02d2074463e882f03ae) (ReplayFast.packedGroup 6 0xa0c0088d83006a135c64b812503e626ec68d8d7904d20d1c27481d30d1e107c2bb812b882e35fa092c2830022360c034803509ae336400f8cc70d2e1a4433387370bfa0c940aa808b01a2046e11b855f0ded040e0818c96821704ac6c0410384f61cf471240ef824a3082048c0911b0103ae03486a51521039e3218d02819f0a2c149826d1a35029e20b8434813730545ef815d17a9016e02d890e811f08a40c94083999e31146738c6919c22b5c6744061807e029a009cc3719822f5a008c045001f003c0d8801100260a0c067846109be147427884f509e6106c72f8ea100c2105c041827f04c6003c09182330ad23bcc0c0820f057e0ac4077890d011e3b7465780050136039a067c061082e020c007801305a609fc14182630016109428a84490b3a106c08582330ad20d6c0898143019e0a8c25d8396819f001409187450336026c0738d5a813713543458e7501c63452041c4790023003c00584250106004c03080111dd6167423f851509be15cc224841705a615a41a485bd072a38e4754845d04a60db2041c01109be105c0098283001e002c28e84f309ea08cc0548ef31dd60fa40bf81450b3d00460078013050626440da8aad001600441b18ea902ad01862d18013801e002c21284df05ae004c2bf83c5052e10b40cf82ce8027003c16b81150016109426f82e90a2a004c54d817c802717f400784df05ae04541748eeb0a2a157c00584250552040c2b4817d0ace131409e8de508f611dc14d841b0a4617a40918e391cae25cc00280390336078c39080ce801f106c041800f01360b7413f8263093a060c28a8013112e0884030817d08da1a9c2f182fe8107020c04d40ab826604f2007c00f0136137c0298f4b10f610e444b822100c208cc16d8087030a037c029818f1592186a007c5030552018444b809b00260b7413f823d0a2a08840be811b0abe098c119835b015635d460c802f016e33f4112841b001d02ae2c685a3015603ac46e411b80c2004c154858d0a06269c4d580eb8b92213c12440e78b22303c09c8ccc8027004c4fa81708027225c16e827f0026026c28a823304420d6c0be401385ba03ac04d88970442018426f80e709ee21ec02982db05360d842ce846d072e042c1f780e9069205cc205857302363aac0098e7a81cf05c4075809b06c212dc16e80eb1a1e003e25f84b704fe026c44b822100c2137c029839704660b6c29d8df701ce0db44d88583001e37420b8c2dd01d6026c44b822109be0d842ce810b0c35040e54d842303a103ae2ca8de505b5026e26f851d09e613d420b84310bb6147c4c8846d083603ac04d826300a60a12075c4df0a3a13d4081409b9d42225c11084df0a3a13c4167842280c30b7426f826305060184750851d1cbe13cc27a809b00a611e420b847108ca106c2188f010a5e06345a683a707160c1a04dc51f00c30a0c030817708f2137c041851503d611c416d85691bca106c25f805305520e5c04d86c100a61b5411c89230409020e26f81d680f720bc6c5406189be075c03d806106f61e7c386406188e211e4553807b08e211e402982630b1a140c16d8083150e0e4c030407b82e201ea030c053055212940d381a100c101ee28a8283044205f425f847108f209fc131841b02d6105c1cb809b00020abc10b819507b637dc03d80f301d5085e2b38569047210841a482c3082508161ab836c83d70a0c0e8c22102f9069e41e86b510490686154805319de0d32028c4f500a608cc028836c818b31840628c46829f053c3e3890c83332bec16d418b840636420bec56902f905ee1fd84ab00423ae41b6416981e20a1a027c1eb009e0b1a0afc17b0f19054e0d582e71575036606c866b075505164a08e3b0d05043e0a18af700b904360a9840681af26a44c5846d1386272431881b110e2035c4dc82cd10f2266c36283610ebe057c2818ddc81cf074423e40d781ce035c23c89a881af262c086896b0566035c4e1846d135104364e4810d139605fc4c587690d921c9c0d082cd1386117c6f686af13810436086846f138504364e4817f021a1cac36588791315043622084c281af0ea406b89b9087a039e0d8887081af0ea424984730016045c4cd832d09023aa474740d39532190c34d8321047a0bcc2b4809905ad010e321804304f61d2401c868f0d5a034c07380d715323492073ca991899035e32180d70476394c2af8293016e33c206bc21f1c4a2a6467840d384da0a2c16b404381ae010c1a4829b05ad010e06b85690ace185406980431a15034e389836906be169a021cc5f089a3664034803502d2034c7298ea313760a4c0218d8f021e221c1a3837e81af095468582551b32317c11d80d39532087c4438e2481631da438b8e9a81130224230890e8113066448a817f122e069c48e847f0112244c0588e9b0e2a1c7c1f2891a816305fc48e890d0162022448989170c56069c06983ed1232011415483c30b1a081448d40d3874202c448b862b034e1264392866b01a6035c6d980af12220f8448140d387420214755890c816302244898917034e0e0c21e818b1901022648b81a701121fe448680531232245c1b0839f14ce140c48881e50a8e23b2044c089015e02c448189111b3a2432044c917121a02243b38e2b06720b2c48c4089828a245c0d387930e3e1c9439587150cd6113c74d83f70742)))) (q (q (ReplayFast.packedGroup 6 0x135c60d802b1ada034403481790a52184c5e78009017a1f1c16f821f04c626ec0f98d651a2e0d1c0258240806300c460d404985aa0a4c13340318062002c050886680633574068803119a6306c0248d770ef20286002806f825235ca036c3d107a60e346b24031983635dc036839f0bba00c2036cd5d09aa1d5c36c866900da0e641e58d6d18a6389c2218cfe80db357426a8d6d0eae1b643348031088633fc1e58e2718a500c66b68d5d183600c471486d10de61b3c36d80d11aca012c70687790f8e01b41e883f106ea10f46b9406d983635746b680311c521b64334806d18a60f3c713806319fd01b66b68d5d01a2306c0258779006238a436886f30d9e1b6c5b08085013e02845928d6907a602e41f888ef06ea01bc03681ad02120ffa056cd7718a635b41998c1a81370a4c2864091861a001a044c9b3088221a203ec415079d01ae1f48006809b001c6e583e8808f11ec02984770151001e0038047009a0044003804f80760112026c007073e011e1aa801f0d39001e0228047121a007c1aa8eeb000e0b72023c2a91805001e131882f000d010e0b7832680731fd44118835016220b201bcef3009d00b61318c3917b201ac61540278c6e0d2c4c6401f808a0dcc119821f000e009c6178225007200b426b8529008600dc0058047040601340e98e250d1e1b84350874f0416007c0c5404d84c609a416a82931a45011e023826304d20b541498bf8808f089410f81d311121a3c350874f0416309c00fc067079201e47798211003d00de1b98043185e089401c802d09ae087c02680471866138c01b81d311121a3c07286a10e9e309a026c373008600b461782250072087c101804d04c609d41348d6d1a4606e415a8856809b135c0e98e250d1e1b8435080e50e9e062a021cbdf0406328a01bc27504d2305403e8bf8805b3a646ca4027800e08cc0218c31006e004410f802d00a6009c148804d03ee0222026cce904f621647128cdd01ca3112013c21f0022010c01680530ad2154c01b8373044e009c5f38ce904f61d2434b8671009a020c65b80e30ede0e2a026cce9186204c402685eb019201dc0598960810707f413e82eb02f608d2026c4150105009e3e2844d03ee30cc612827b0e920d1c277804d0d1e36d40f0828b05b60b5c064809117f209f4013889901350246071857109ce1902016c7c509c2146411e838b09e6030430480c90059010e270804310f5022e149843715b502260238c328087089411681f90ad213dc27080111cbe010c18f80ad011637540a180051ae202446b540438f8a0894116856900a6157c0088373043e02bc0218bdf18de326c6528c3f068e012c71280eb01c20992021c043089a0dcc131827d03a6222434786970d261a843388e010112038c3b78d9318b62a4468340af80a607e411580c9033a034a048c21f00a6011c13d84e11cbe157c3a486970d2619c4700876f01c2038c044829308060964045c21f08d20c7c71c81fa811334941f58cf0808f09ec5f9888910b2039461340399a12080c5f9403797be07dc634402d801628a458183c0803f0e746ed40078466007c6c18c21040600bc18c80071a06087c1128cd909d60124082401f8022361c01684b709ea13dc6bc8cd90b8a007c10f8dfb1b6a1a3c3888c96805b30846c280111b0e00b42b38569006e00e466c8045009208cc10f8c970e2209ec3478db503ba0a2c16d8123027100e600380e6806f30840038d0303fe17140e18d3a805b001c6818519095e0f5c2e2890f08f211b4044401f800e340c0ec87710ea9001e6c28c97005a360c61082030a721a5c32f801f0a521a3c350820d000e16c46c0402d803e14a40088d870e921a3c350873d0411007e16f808b003e00b469d80371afe3cd401c81ff184100e61458d87192e1d2434a86b91a7609cc01c810b05a100e66c380471a7500de6c38c9701221d22016c01f1b0e022c16f8c970e9200b401b868f0d5a033c2e240379e6a35fc79c8e34805b325c00f8d87011600b416f80391afe3cd448d828b003e361c3a486931c0214a404582df005a00e46bf8a3b04fa3564517862f05c61a3c3568f35019e33646108db516ce02bc77784ed0b5600da01cc7490d2a1cbc34b867104f600e426b8ae11be20fe46ac8aed04fa255a057c01f1b0e1d2434786ad1b6a033c66c87c11841007e045802d18b20b7c26b80110afe360c64b8039015e34ec13f84ab04be096c66c801f01da03c414584eb039e101c34786911b6a1cdc0ef821f023502be64b80390022360c13887e10d2e19c420b8d7f0b863602045cd1b192e00e426b826903a61a4c700802d18b20b846ac82df02ea0c9c2f48404808f17046c0402d824a14a403481031b0e00446c180471a760804663868f0d42082c34b86670ce200d416f84d7192e09c4016808b015e036468d83b301c2247a06cc27116ce0b9407e80ef0352049c06c402d824a040c6c380690022360c0238d3b0402331c34b8c970bfa14a434786a10416087c32f82df02aa0c941408d1b005a346c0088d831a760804095402d85160a3466c8a8f1af200b4610412b848e04aa092c1031b0e004402382df1ab2325c0ae847b1ab2360c69d82011635011e0818d8705be2d9c0928d5905c2346c13f8a3b192e35fc13a8046824b361c0088d83024a087c54886a10d1e14e461041259b0e) (q (ReplayFast.packedGroup 6 0x154423800f0a0639241548053060608cc03880d70c2a087c0ea8027083a004c10383f70032218a02ec057001200cc00b86430062138403b4057800a018c194806300ba00aa002c017006600142708031808a28a4005805305ba0b6c043827d001100160228017000a01241cb8033001e018c02a800b00a618fc16e826300120c9c020841d07ee01dc02b81ef088621f432d847f079e0e84036801900f50016022801705520124002850300c601540058233026a00c4431400580de018c03b800900ba00140948cae80ef0114031805500160ca413183510dc620bc2cd4071808a018c724805306b2185c52d406f80920e5c0058055108e011400b800f00c60aa400f8053088637d406b817f0ac601bc32e828f083a00241fb83050a621db41e783a10ea2262431689c680df01241cb8045088601bc02b887d1a9e04a40198045002e003c0318e49008210741fb8019021e001200cc17f008a018c02a801f0a6211fc00c83cf076204044c489c70c4e26fa037c00b10ce0f3c1d0806d80c6015400f800b020e21d4431817f057202c4436404b873e012200bc0450096002413e80631c92005c0e0864300920e7428083271c4223fa00bc049008a012c004800b06a2018c02a82a91d6a005c005861c80cf00ac101800280c7018c004804a80c7019c11980631c9e0f8402a8477023d019e022823300c6030449e800b045e0b6c14d840c80c73924022800b05e1015623780450552002c0298055009609f414182db00c608cc193806900ce0cac0648513067a04846f6840707ee05443b64069843e11a406d809f15d2101c0a482ef0d65019e03180450092015402580531c423a2c033861a80c70114005804900aa012c16d827d160602fc51485051992014c745874d0c1a0abc03182a680cf182c09b40658a62054403b8261053a101a031c7ab0c710156236805300aa012c004808508be05fc5128a77069e29ba02ac065008a0aa4031817f00961d6c18b86c90d020114004808502ca00ac131800b10ce04a436b800f01920152032c46d1301018e23689ac8093059c4bf8045055226641d4800b0bb100f600f8053017500be22f8586805700ac0178c0f05f22ffc0078049183d00be60e802b0022307c0028c19076a20aa015c06300da00ac5e98c15007a3072015c063005600bc01f81ec807b0dac001402f8006305460e8561005d00ae60e8c15181e00f4001833f17ca158403182d90a461c740158bd280c7000c60a8bf100c6303c01e8c1d0ac20d4a031cc1d17e2000c2688c150ac214a429e80690e7e1d1c350869900ca019c05e84e30006305460c806f18220e74031837117a60c44609406f800613444dd8df5043e2fdc6dd81d304d20012033c00309a2158429e87470d32019a032c00309a22fc42948c150ac214f43a08737183e01bc24f800309a22fc460a856100d214a429e873f0e821cdc60f806f00e213a460886ad017a353c6fa828b17ee01946e680b680e3000c60a85610a1501be2df8c1880d3000c26885290a7a1d1c34c87c700cf380c002406380d20d1c274806280cb307c13d800480c715840f8803509a214a404680b7066e1cfc13186a10416391410f82df048607cc5fb402d888e06fa004c009008900660058507003100260048188801b014c00f800b03ca0254228890c801300345148e491626007c005805301be11d40de800900c610ac727802d065e0792004c05313ea037c0de800b1452003472484751626007c031842b1c9e086c197830d079e0024270851880c705fc02980d701be06f40c38a2904660aa400f83590f162d4400a823f06460f9c080821312ea1eb44da400d9c922c4c00f805301a2018c6a780450526110c17d80d7001a00445ed400d84c60034087847712e5003600185611a023154034800c80c708cc28282331de6007c05a8ead061900b6724800b14520b6c23a8b1300a61f1c4b9802d08ee0af2016c61f185a007c0688263005a1a34552400980ce13c427a84cd1452002c13183cf1de2018c07f8cbf01a200243d44063803e014c068891905763aac624405f803e0e741f4404b8c120112018c05301ae002c06886e3037636743e88088803f002c02282dd04c600c4417801e8063002c164805301ae034448d821912160e0c01881bd03560cd435e843f0a8e373c486891307762442018c0530c42140c0058219073e08cc28283cd121d00be02980d6805700ac13c864317e100ae12880038062306c0178d6d0abe35dc26b802b1aba1d5c6a686cf0db21b4436982f90f8e1b6c33486990de6380410e82d909423814251852319fe1c742218c531aca035402f800306f203e41fa402b9aee00ac032806f0a4e35a4072806318a61f1c025406f9aee01942af8c1b15de01b632187c680cb01946bb855f183600bc67f8267016d01960158d6d1aee157c60d80651ad20394629804b0f8e018c67f8e271d8e0faa032cd7709ae157c60d8d6d0a4e381c577873f017a1f1c04d8df519fe359403880b88097021405640499bbe0012018c23d005700c40158c5300921f1c002806506c2012a032cc1b001601bc433404b9ada00c41e48d69019601b44c940499aee001426b8c1b01a201bc032402b983635b46bb8333005633fc6bb84d71836002c06880bd0f8e110c6b2804b000a012403781da8093098c024402b9aee) (ReplayFast.packedGroup 6 0x11c4cf8007010a006c00682328037026c230804d015d00361ee83e08017001c02280470036003400f80210062267c0e680450006011c003801b001a007c0108231001e00bc018800b007e010450a403f808a000c00782a9010a0cec3648681007e05fa020c3cb089500fe1a7839b140e27441764031808e0214054809b015e1e64056402f8462024c03b80a9013602bc1bb80ad13ee09ac12e4021808a000c006801f0042159c2b482d7023a011c0fa80450006003c042899f0322243428889588043006c00680450006007c0078021000e15a454082d3010a3aa41438233012e0124037808f156a045c01783cb0da900be04d80af16ee0d3c3bf80568043011c4cf400d808a0b7416d8003001e0034020401b808a000c00780470c7a3bac6e78183030a3a8416d82dd08ea0a1c14b802f0691000e67280450006190c0188293003600841cf803f05fa0106023830b00ba00aa01fc6430532339456e8007008e021418282330166067433981c914b618941ee81410daa026c32680ae800700c4022802115ba0e7c00d82a9008e0b74001803904660d4449485530392063c7808053042a028c45a4003808a006c16e80310516008447c8ce515ba0e7c02382a50abe19cc185863d00061f1c42880408063011400d82da804300fc01c802100260154238801b00c200c403980970096019c022806100ea00c401c804705b60a4c17d88a0807f0d84010c05508e2011400d8021007e017c1e4800700b602d202fc05508e2011400d8021007e00e455b806b063e021c01880968043051c010803f05b60b740ad824f02321064143819d15ba02cc119405b810e1b5202ac03f00aa011400d809500ca01cc33980970c7a01a2025c071000d006e022801b003e012200dc46d1d6a011400d80071d52012a026c34f00ad012e02380850796118436a80570152026c1a780ae808300ac56f8cd0806f00942f18583153d00ce009830c806300fc03140279a9e00da00fc03d003e001c009847108f20c3200fc03d0037000400d831b05a611c423c83d500d5006e23c81b5000205b416b864708e21e9c0354001800211c423c806b05a608cc232824a800311e4000401786ee029404d80570ba202a2000c1b50036007c023816b0002005c0888117071e12b425c842308020c3a00bc017003f05dc44c847100d601fc0c68177003611c40da84bf1d420aac02683d91d3e0c2200dc2d708e201ac2a8801b02ee0f8a00dc115002f11c403587a70841002e02f81b300160282009c0170026154400d80470f1a18ec04683490466004417a857907c203343e2801f1c720f0c43e804104ee1e2c1db84530106012c07b8028803f04ec0094017802604ec00f8361002d007e05c839e802f004c09d8ea91bb21f14672855100361b5400b8e390ab20d9c1b2856b003e296c180814300ce243a00fc0811c9e2d2c49180290096095c2078585038d005e1b38ea908ca027c5a58d4f012d005610a80c5006201ea009c04500b60e741be836f073e0aa47a887810aa2006c003855f05ba0b6c1318079179a0d8400b8d550886087c07980130176007c013801502a60d7200bc0f3042a246c06280170063035461a836b186d005e00b803102a600ca05dc0d518c602dc625407995ba154436f803f0052014c12782a700f2032a02dc05b008902e6008803a80b7004411983bf0af10026433805b0011002e0d7800a816706541158928807305d40244005800a00e2057c005086502b600286cc810700140414061800a0182054c00508110296002852081430014144409f8efa0a8204ec77d0389026e0028342812f00141b64095800a3d72012c77d004902363be814a81131df42d040878efa031a03dc005062501de002816280e300141a2406f800a072a036c005068101a6002840a80cb00140524063800a2c5a02fc00503450176002859680af001451f4055800a3742029c77d0559012e3be829e80930014054403d800a08f2014c77d005100ce0028800806300143fd4027800a1f9a00fc005102d00663be81a4802f00143f24015800a2042005c0050fed00264068005800a11c400484790009002600f830d00921e1c00281b7197a025c022809d0186002c119886b07c23bcc00d815901f611143c582c105aa044c18d83bc800b0014022800b00a60b7416d80150442037406d8009001e147c0648513002e2ba4119840702d204fc0968428802f014c00489f5000a011400582dd05b60054007800d084e08cc02a801f063e0062006c24d050d002600a800900ce001400b840704660054110800b008a0b6c16e8055003e009c006830d049a0d6c0a6813f03ce386c0cc4027800a21ac1978a970095005e11980150442002c02282db000a015400f84c105320a5400b80198f160c3200bc01500aa007c1de83e106190056022800b05b60b74002827d002a005c0348232802f11dc00ac017008a002c16e827d002a0c74231800501ba0cac00c83f30219006611980051eae011400582db00aa014c14c812106b2063c13b821b03d20e444fa805e802f015423f832700aa014c31f804500160b6c0328004801b015401e4009808a0aa402a891707fa01540064005808a001403180550552242c48b891d001a39c40bf400580ae00240318327008a015c0048017006600c427080410016001402e827d04c6))) (q (q (ReplayFast.packedGroup 4 0x1c0058009014a0ddc03b82c50152026c18a8461002d007e00682930089001601084f51cfe00144ac81971bea09ba002c0210f8a01140118009000613d473f83cf074215a42b3800d00a233b416e8e4f003e04740028f090c2100a600580b4804711dc0044021800e002c1198ef30169004e23c8008801b0b5c022400b88da00264c880091dd6004c04840098012002c5534009808a002411982a9001a3bac1f0806c801718f400586728013011416e8263001a002400dc0030abe30dc5eb8c290a4e0e02005c02113220d9c005846f008a12740c18eeb0ad2145c16d87c5082a006c0c381850a2a003c119802301320c7c04e8042804701643dd80230051008602280b91321002e0038033001a002a00dc2db02320b72006c00d00262642006c991000e0c3431e80450a863bac00685170a2a1ca424e818705b6159c09e829b012d00360038ce515ba0c342aa82328017149403540038006002c022800f0076000c022800f01920b7400f804900060114005800f0785002e006803908da0034005801b07ba177200dc047133e011400680390006002c27b853f000e021409780e9033a006a006c00b0466154c0228003001e003414386e6801b011400184f701d215a429f829315b6022c247806e8017002c01c846d001600e423c800b0072) (ReplayFast.packedGroup 3 0xc2af801b17ae30dc0068035016e09347278bf4801b000c2af801b17ae30dc5fd8e7d006a10bc05b868f09522fd435683df0489001600082d3001600240018a2b1e0216ec0908ded003a19fc03e8005148a154433c83af070e02240b08018800b0004004827d049a11dc01584790461000601180010f420022000c00d000a15443c680010026053a006c029000d000600b801f000e002c0048001078e032c0cb83768003001c014800509ca002400183cf01ea003400583af008a0b7400081f505520b740108a87032e00b2010c0251d3d005e0028add001a057c21180e9002e15441f18e9f0242029a00bc00502be)) (q (ReplayFast.packedGroup 2 0xd840044001808a08cc00380090002002c05a83c707c1000611985530012001416d847900020aa4131800b0006157c00383cf0742118423b85b7133e003401383b108ce3bcc089800f1c3600dc3298014801f0014000800f0ad20adc055841c801b015c04d80b1015d001600082d300ba0004002828b04c6) (ReplayFast.packedGroup 0 0x1e800300020e7c000800900220d8402740038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23385 : (runProg 6 (evenMask 217) (s23385,get4 s23385 0) p23385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h68 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4778 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z985 18),(R (R Z5661 u96 96) u124 124),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2105 u42 42),(R Z6819 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z5010 u96 96) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5853,Z1321,Z1321⟩,⟨Z2401,(R (R Z7113 u74 74) u108 108),Z2401,Z2401⟩,Z3456⟩,⟨⟨(R Z483 u42 42),(R Z5192 u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1497,(R Z6167 u74 74),Z1497,Z1497⟩,⟨(R u113 Z2636 113),(R Z7442 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3703⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,Z6572,Z1799,Z1799⟩,⟨(R u113 Z2952 113),(R (R Z7749 u104 104) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4839 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R (R Z5719 u38 38) u96 96),Z1142,Z1142⟩,⟨Z2191,(R (R Z6841 u68 68) u104 104),Z2191,Z2191⟩,(R u127 Z3261 127)⟩,⟨⟨Z288,Z5046,Z288,Z288⟩,⟨Z1389,(R Z5982 u68 68),Z1389,Z1389⟩,⟨(R u49 Z2510 49),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3517⟩,⟨⟨(R u79 Z557 79),(R (R Z5236 u84 84) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6284,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2699 u84 84) u124 124),Z7604,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3759⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5382 u22 22) u38 38) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z6651 u104 104),Z1871,Z1871⟩,Z3009,(R (R (R Z4274 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z4890,(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1241,(R Z5764 u36 36),Z1241,Z1241⟩,⟨Z2261,(R Z6900 u74 74),Z2261,Z2261⟩,Z3317⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1407,(R Z6032 u74 74),Z1407,Z1407⟩,⟨(R u113 Z2536 113),(R Z7336 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨Z618,(R (R Z5279 u38 38) u84 84),Z618,Z618⟩,⟨(R Z1630 u24 24),Z6448,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7650 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3811⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5409 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,(R Z6688 u108 108),Z1920,Z1920⟩,Z3087,Z4510⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4940 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1287,(R Z5793 u38 38),Z1287,Z1287⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z7028 u108 108),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,Z3359⟩,⟨⟨Z406,(R Z5136 u124 124),Z406,Z406⟩,⟨Z1452,(R Z6130 u74 74),Z1452,Z1452⟩,⟨(R u113 Z2570 113),(R Z7377 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3647⟩,⟨⟨(R Z694 u46 46),(R (R Z5339 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u106 Z1749 106),Z6521,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2871,Z7696,Z2871,Z2871⟩,Z3861⟩,⟨⟨(R Z940 u17 17),(R Z5543 u36 36),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2027 u104 104),(R (R Z6747 u68 68) u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3164 127),Z4726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5668 u36 36),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2112 106),(R Z6826 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3247 63)⟩,⟨⟨Z258,(R Z5016 u36 36),Z258,Z258⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5869 u124 124),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7119 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3464⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,Z6244,Z1503,Z1503⟩,⟨Z2665,(R Z7471 u104 104),Z2665,Z2665⟩,Z3719⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z6599,Z1812,Z1812⟩,⟨(R u113 Z2958 113),(R Z7754 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4859 u36 36) u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z5749 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,(R (R Z6858 u68 68) u108 108),Z2214,Z2214⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z297 u86 86),(R Z5052 u124 124),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1394,(R Z5992 u68 68),Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R (R Z7166 u74 74) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3540⟩,⟨⟨Z580,(R (R (R Z5258 u36 36) u84 84) u96 96),Z580,Z580⟩,⟨(R (R Z1552 u86 86) u96 96),Z6292,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2707 49),(R Z7626 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5387 u22 22) u38 38) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),(R Z6656 u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3018,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4917,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1260 u17 17),(R Z5775 u36 36),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6929,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3322⟩,⟨⟨(R u79 Z343 79),(R (R Z5082 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1411,(R Z6075 u104 104),Z1411,Z1411⟩,⟨Z2541,(R Z7341 u118 118),Z2541,Z2541⟩,Z3618⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6460,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7668 u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R u18 Z879 18),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1957,(R Z6710 u118 118),Z1957,Z1957⟩,Z3095,(R (R Z4556 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4944 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1296 18),(R Z5804 u38 38),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u110 Z2383 110),(R (R Z7061 u74 74) u104 104),(R u110 Z2383 110),(R u110 Z2383 110)⟩,Z3380⟩,⟨⟨(R u1 Z424 1),(R Z5145 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,(R Z6140 u74 74),Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R Z7382 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3663⟩,⟨⟨Z705,(R (R Z5348 u22 22) u86 86),Z705,Z705⟩,⟨(R u106 Z1755 106),(R Z6543 u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u88 Z2903 88),Z7709,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3868⟩,⟨⟨Z961,(R Z5550 u36 36),Z961,Z961⟩,⟨Z2039,(R (R Z6774 u68 68) u108 108),Z2039,Z2039⟩,Z3177,(R Z4740 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4793 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,Z5706,Z1064,Z1064⟩,⟨(R u106 Z2119 106),(R Z6830 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5023 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1366,Z5907,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7125 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3489⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,Z6252,Z1510,Z1510⟩,⟨(R Z2672 u36 36),Z7577,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3729⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R Z6612 u108 108),Z1817,Z1817⟩,⟨Z2978,(R Z7800 u104 104),Z2978,Z2978⟩,(R (R (R Z4190 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4865 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R (R Z5755 u36 36) u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z6867 u68 68) u104 104) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z309 15),(R Z5061 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1399,(R Z6008 u68 68),Z1399,Z1399⟩,⟨(R u113 Z2527 113),Z7296,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3572⟩,⟨⟨Z588,(R (R (R Z5268 u36 36) u38 38) u84 84),Z588,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6346,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),Z7635,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩,⟨⟨(R u15 Z767 15),(R (R Z5394 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1901,Z6672,Z1901,Z1901⟩,(R u63 Z3037 63),(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4927 u36 36) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,(R Z5783 u36 36),Z1265,Z1265⟩,⟨(R Z2319 u46 46),(R Z6977 u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3327⟩,⟨⟨Z353,(R (R Z5087 u22 22) u86 86),Z353,Z353⟩,⟨Z1418,(R Z6106 u74 74),Z1418,Z1418⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7348 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3633⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6475 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7679 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3831⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5463 u96 96),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1977,(R Z6719 u68 68),Z1977,Z1977⟩,(R u63 Z3127 63),(R (R Z4584 u36 36) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4949 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1302 18),(R Z5811 u38 38),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z7081 u74 74),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,Z3418⟩,⟨⟨(R u65 Z449 65),(R Z5153 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,(R Z6148 u74 74),Z1482,Z1482⟩,⟨(R u113 Z2621 113),(R Z7416 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3688⟩,⟨⟨(R u110 Z712 110),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1783,(R Z6551 u108 108),Z1783,Z1783⟩,⟨(R u49 Z2921 49),(R Z7717 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3876⟩,⟨⟨(R Z967 u84 84),Z5577,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6782 u68 68),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u110 Z3209 110),Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4815 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),(R (R Z5713 u36 36) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2170 106),(R (R Z6834 u68 68) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3257 127)⟩,⟨⟨Z277,Z5030,Z277,Z277⟩,⟨Z1375,Z5942,Z1375,Z1375⟩,⟨(R Z2478 u46 46),(R Z7136 u74 74),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3496⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,Z6270,Z1519,Z1519⟩,⟨(R (R Z2695 u84 84) u124 124),Z7587,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3739⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5378 u22 22) u36 36) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6635 u104 104) u108 108),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u106 Z2997 106),(R (R Z7832 u104 104) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R (R Z4258 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4872 u38 38),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z5759 u36 36) u38 38) u124 124),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2241,(R (R Z6881 u68 68) u118 118),Z2241,Z2241⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z318 15),(R Z5072 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1403,(R (R Z6023 u68 68) u118 118),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z7331,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3585⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z5274 u36 36) u84 84),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6416,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2774 u38 38),Z7642,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3797⟩,⟨⟨(R u79 Z789 79),(R (R Z5405 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1913,(R (R Z6683 u108 108) u118 118),Z1913,Z1913⟩,(R u127 Z3062 127),(R (R (R Z4308 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4935 u84 84) u124 124),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1282,(R (R Z5788 u36 36) u124 124),Z1282,Z1282⟩,⟨(R u110 Z2329 110),(R Z6994 u104 104),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3351⟩,⟨⟨(R Z378 u24 24),Z5111,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6120 u74 74),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u49 Z2549 49),(R Z7355 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3641⟩,⟨⟨Z677,(R (R (R Z5330 u22 22) u36 36) u86 86),Z677,Z677⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6492,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2849 127),(R Z7690 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩,⟨⟨Z934,(R (R Z5532 u36 36) u96 96),Z934,Z934⟩,⟨Z2015,(R Z6728 u68 68),Z2015,Z2015⟩,(R u127 Z3153 127),Z4694⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4980 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5823,Z1307,Z1307⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z7104 u74 74),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,Z3434⟩,⟨⟨Z471,(R (R Z5163 u38 38) u124 124),Z471,Z471⟩,⟨Z1493,(R Z6160 u74 74),Z1493,Z1493⟩,⟨(R u113 Z2632 113),(R Z7429 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3696⟩,⟨⟨(R u15 Z726 15),(R (R Z5360 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),(R Z6563 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2940 113),(R Z7734 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3881⟩,⟨⟨(R u18 Z974 18),(R (R Z5608 u36 36) u38 38),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2095,(R (R Z6811 u68 68) u104 104),Z2095,Z2095⟩,Z3216,(R (R (R Z4768 u22 22) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4780 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z986 18),(R Z5662 u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2107 u42 42),(R Z6821 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3235 63)⟩,⟨⟨Z244,(R (R Z5012 u36 36) u38 38),Z244,Z244⟩,⟨Z1327,(R Z5855 u124 124),Z1327,Z1327⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7115 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1499,(R Z6168 u74 74),Z1499,Z1499⟩,⟨Z2647,(R Z7446 u104 104),Z2647,Z2647⟩,Z3704⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,Z6580,Z1800,Z1800⟩,⟨(R u113 Z2953 113),(R Z7751 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4849 u36 36) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R (R Z5721 u38 38) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2192,(R (R Z6843 u68 68) u108 108),Z2192,Z2192⟩,(R u127 Z3263 127)⟩,⟨⟨Z291,Z5047,Z291,Z291⟩,⟨Z1390,(R Z5986 u68 68),Z1390,Z1390⟩,⟨(R u49 Z2514 49),(R (R Z7155 u74 74) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3521⟩,⟨⟨Z565,(R (R Z5245 u84 84) u124 124),Z565,Z565⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6286 u118 118),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2700,(R Z7615 u104 104),Z2700,Z2700⟩,Z3760⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5384 u22 22) u38 38) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,(R Z6652 u104 104),Z1886,Z1886⟩,(R u106 Z3010 106),(R (R (R Z4276 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨Z88,Z4891,Z88,Z88⟩,⟨Z1242,(R Z5765 u36 36),Z1242,Z1242⟩,⟨(R (R Z2263 u36 36) u42 42),Z6920,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3318⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1408,Z6040,Z1408,Z1408⟩,⟨(R u113 Z2537 113),Z7337,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨(R u15 Z621 15),(R (R Z5281 u38 38) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),Z6452,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7655 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5412 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z6704 u118 118),Z1922,Z1922⟩,Z3091,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1288,(R (R Z5794 u38 38) u124 124),Z1288,Z1288⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z7029 u108 108) u118 118),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,Z3372⟩,⟨⟨(R u1 Z414 1),(R (R Z5138 u36 36) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1456,(R Z6131 u74 74),Z1456,Z1456⟩,⟨(R u113 Z2575 113),(R (R Z7378 u104 104) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3649⟩,⟨⟨(R Z695 u46 46),(R (R Z5340 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1751,Z6536,Z1751,Z1751⟩,⟨Z2873,(R Z7700 u108 108),Z2873,Z2873⟩,Z3863⟩,⟨⟨(R Z941 u17 17),(R Z5545 u36 36),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2028 u104 104),(R Z6767 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3165 127),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5671 u36 36),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2113 106),(R (R Z6827 u68 68) u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z268 u22 22),(R Z5017 u36 36),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,(R Z5874 u68 68),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7120 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3465⟩,⟨⟨(R u15 Z525 15),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1504,Z6246,Z1504,Z1504⟩,⟨(R Z2668 u36 36),(R Z7473 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3722⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1813,Z6600,Z1813,Z1813⟩,⟨Z2961,(R (R Z7761 u108 108) u118 118),Z2961,Z2961⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4860 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1161 88),(R Z5751 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,(R Z6860 u68 68),Z2229,Z2229⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z298 u86 86),Z5053,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1395,(R Z5996 u68 68),Z1395,Z1395⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7171 u74 74),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3543⟩,⟨⟨Z581,(R (R (R Z5259 u38 38) u84 84) u96 96),Z581,Z581⟩,⟨Z1553,(R Z6323 u104 104),Z1553,Z1553⟩,⟨(R u49 Z2719 49),Z7631,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩,⟨⟨(R u15 Z764 15),(R (R (R (R Z5388 u22 22) u38 38) u86 86) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z6663,Z1897,Z1897⟩,(R u63 Z3023 63),(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1261 u17 17),(R (R Z5777 u36 36) u124 124),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2295,(R Z6941 u108 108),Z2295,Z2295⟩,Z3324⟩,⟨⟨(R u79 Z344 79),(R (R Z5084 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,(R Z6082 u108 108),Z1412,Z1412⟩,⟨(R u49 Z2542 49),Z7342,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3619⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5317 u22 22) u36 36) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6470,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7671 u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3826⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z5416 u22 22) u86 86),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u110 Z1959 110),(R Z6711 u118 118),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3096,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4946 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1297 18),(R (R Z5805 u38 38) u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u110 Z2384 110),(R Z7067 u74 74),(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3395⟩,⟨⟨(R u1 Z426 1),(R (R Z5146 u96 96) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R (R Z6143 u74 74) u104 104),Z1478,Z1478⟩,⟨(R u49 Z2598 49),(R Z7389 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3665⟩,⟨⟨(R u110 Z706 110),(R (R Z5349 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u106 Z1758 106),Z6546,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7713 u104 104) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3873⟩,⟨⟨(R Z964 u84 84),(R Z5553 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2040,(R Z6776 u68 68),Z2040,Z2040⟩,Z3195,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R Z5707 u124 124),Z1065,Z1065⟩,⟨Z2135,(R Z6831 u68 68),Z2135,Z2135⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5025 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1369,Z5915,Z1369,Z1369⟩,⟨Z2454,(R (R Z7126 u74 74) u118 118),Z2454,Z2454⟩,Z3491⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1512,Z6256,Z1512,Z1512⟩,⟨(R Z2673 u36 36),Z7578,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3732⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5374 u22 22) u36 36) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1847,Z6620,Z1847,Z1847⟩,⟨Z2980,(R (R (R Z7825 u104 104) u108 108) u118 118),Z2980,Z2980⟩,(R (R (R Z4191 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4866 u36 36) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5756 u36 36) u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2237 u108 108),(R (R Z6868 u68 68) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z314 15),(R (R Z5062 u84 84) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1400,(R (R Z6012 u68 68) u108 108),Z1400,Z1400⟩,⟨(R u113 Z2528 113),(R Z7300 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3575⟩,⟨⟨Z590,(R (R Z5269 u36 36) u84 84),Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6402,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),(R Z7638 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1907,(R Z6679 u108 108),Z1907,Z1907⟩,(R u127 Z3056 127),(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4928 u38 38) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1268,(R (R Z5784 u36 36) u124 124),Z1268,Z1268⟩,⟨(R u110 Z2326 110),Z6989,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3331⟩,⟨⟨Z360,(R Z5105 u36 36),Z360,Z360⟩,⟨Z1423,(R Z6108 u74 74),Z1423,Z1423⟩,⟨(R u49 Z2546 49),Z7350,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3635⟩,⟨⟨Z669,(R (R Z5327 u22 22) u86 86),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6476 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),(R (R Z7680 u108 108) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3842⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5520,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1978,(R Z6720 u68 68),Z1978,Z1978⟩,(R u63 Z3128 63),Z4634⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4950 u22 22) u86 86) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1303 18),(R (R Z5812 u38 38) u124 124),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u110 Z2388 110),(R Z7096 u74 74),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3420⟩,⟨⟨(R u65 Z450 65),(R (R Z5155 u36 36) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1483,(R (R Z6150 u74 74) u108 108),Z1483,Z1483⟩,⟨(R u113 Z2622 113),Z7422,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3690⟩,⟨⟨(R u110 Z713 110),(R (R (R Z5354 u22 22) u38 38) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1786 u36 36),(R Z6552 u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2926 49),(R Z7724 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3878⟩,⟨⟨Z969,Z5583,Z969,Z969⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6786 u68 68) u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3210,(R Z4757 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4816 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5715 u36 36) u96 96) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6836 u68 68),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,(R u127 Z3258 127)⟩,⟨⟨Z282,Z5031,Z282,Z282⟩,⟨Z1376,(R (R Z5958 u68 68) u74 74),Z1376,Z1376⟩,⟨Z2479,(R (R Z7138 u74 74) u104 104),Z2479,Z2479⟩,Z3498⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1532,Z6272,Z1532,Z1532⟩,⟨(R Z2696 u84 84),(R Z7590 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3741⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6636 u104 104) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2998,(R (R Z7846 u108 108) u118 118),Z2998,Z2998⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4873 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5760 u36 36) u38 38),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2248,(R Z6890 u74 74),Z2248,Z2248⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5073 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,(R Z6026 u68 68),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z7332,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3589⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z5275 u36 36) u84 84) u124 124),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R Z1627 u24 24),(R Z6430 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2775 u22 22),(R Z7645 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3799⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5406 u22 22) u86 86) u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1917,(R (R Z6684 u108 108) u118 118),Z1917,Z1917⟩,(R u127 Z3063 127),(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨Z158,(R (R Z4937 u22 22) u86 86),Z158,Z158⟩,⟨Z1283,(R Z5790 u38 38),Z1283,Z1283⟩,⟨(R u110 Z2330 110),(R (R Z7017 u104 104) u108 108),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3352⟩,⟨⟨(R u88 Z382 88),(R Z5128 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z6122 u74 74),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7357 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3642⟩,⟨⟨Z682,(R (R Z5334 u22 22) u86 86),Z682,Z682⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6507 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R Z7692 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3854⟩,⟨⟨Z935,(R (R Z5533 u38 38) u96 96),Z935,Z935⟩,⟨Z2016,(R (R Z6736 u68 68) u74 74),Z2016,Z2016⟩,(R u127 Z3154 127),Z4696⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4989 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1308 18),Z5824,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z7106 u74 74),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,Z3437⟩,⟨⟨Z473,(R Z5164 u38 38),Z473,Z473⟩,⟨Z1494,(R (R Z6163 u74 74) u118 118),Z1494,Z1494⟩,⟨(R u113 Z2633 113),Z7434,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3697⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,Z6566,Z1796,Z1796⟩,⟨(R u113 Z2943 113),(R Z7736 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z978,(R (R Z5653 u36 36) u96 96),Z978,Z978⟩,⟨Z2096,(R (R Z6813 u68 68) u108 108),Z2096,Z2096⟩,(R u110 Z3219 110),(R (R Z4773 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4783 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R Z5664 u36 36),Z990,Z990⟩,⟨(R Z2108 u42 42),(R (R Z6822 u68 68) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3237 63)⟩,⟨⟨Z247,(R Z5013 u36 36),Z247,Z247⟩,⟨(R (R Z1338 u74 74) u82 82),Z5857,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7117 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1500,Z6236,Z1500,Z1500⟩,⟨Z2652,(R Z7448 u108 108),Z2652,Z2652⟩,Z3706⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z6584 u108 108),Z1808,Z1808⟩,⟨(R u113 Z2955 113),(R (R Z7752 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4850 u38 38) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),(R (R Z5722 u38 38) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2198,(R (R Z6849 u68 68) u104 104),Z2198,Z2198⟩,Z3264⟩,⟨⟨(R Z294 u86 86),Z5048,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1392,(R Z5990 u68 68),Z1392,Z1392⟩,⟨(R u49 Z2515 49),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3524⟩,⟨⟨Z567,(R (R Z5247 u84 84) u96 96),Z567,Z567⟩,⟨(R Z1549 u96 96),Z6290,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2701 49),(R (R Z7616 u104 104) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3761⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5385 u22 22) u38 38) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),(R Z6654 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u106 Z3011 106),(R (R (R Z4278 u22 22) u38 38) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4905 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1257 u17 17),(R (R Z5766 u36 36) u124 124),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6925 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3319⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5079 u22 22) u38 38) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1409,Z6063,Z1409,Z1409⟩,⟨(R u113 Z2538 113),(R Z7338 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3616⟩,⟨⟨(R u15 Z622 15),(R (R Z5284 u38 38) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,Z7659,Z2806,Z2806⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5413 u22 22) u86 86) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z6707,Z1923,Z1923⟩,Z3093,(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4942 u22 22) u36 36) u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u18 Z1290 18),(R Z5802 u38 38),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z7056 u74 74),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,Z3375⟩,⟨⟨(R u1 Z415 1),(R (R Z5139 u38 38) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R Z6132 u74 74),Z1464,Z1464⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7380 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3651⟩,⟨⟨(R Z696 u46 46),(R (R (R Z5341 u22 22) u86 86) u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u106 Z1752 106),Z6539,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2884 u24 24),Z7702,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3864⟩,⟨⟨(R Z943 u17 17),(R Z5547 u36 36),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2029,(R Z6768 u68 68),Z2029,Z2029⟩,(R u127 Z3166 127),(R Z4734 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z4790 u22 22) u38 38) u86 86),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5700 u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2115 106),(R Z6828 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z5019 u36 36) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1343,(R Z5875 u68 68),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7121 u74 74) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3467⟩,⟨⟨(R u15 Z529 15),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1506,Z6248,Z1506,Z1506⟩,⟨(R Z2670 u36 36),Z7568,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3725⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R Z6603 u104 104),Z1814,Z1814⟩,⟨Z2965,(R Z7766 u118 118),Z2965,Z2965⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4863 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1162 88),(R (R Z5752 u96 96) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,(R (R (R Z6864 u68 68) u104 104) u108 108),Z2230,Z2230⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z299 u86 86),(R Z5056 u124 124),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1396,(R (R Z6003 u68 68) u104 104),Z1396,Z1396⟩,⟨(R u113 Z2525 113),(R (R Z7172 u74 74) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553⟩,⟨⟨Z583,(R (R (R Z5266 u84 84) u96 96) u124 124),Z583,Z583⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6330 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7632 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3765⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5389 u22 22) u38 38) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1899,Z6664,Z1899,Z1899⟩,(R u63 Z3024 63),(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4924 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1262,(R Z5779 u36 36),Z1262,Z1262⟩,⟨(R Z2317 u46 46),(R Z6964 u104 104),(R Z2317 u46 46),(R Z2317 u46 46)⟩,Z3325⟩,⟨⟨(R u79 Z346 79),(R (R Z5085 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,(R Z6084 u108 108),Z1413,Z1413⟩,⟨(R u49 Z2543 49),Z7343,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3620⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5318 u22 22) u38 38) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6473 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7672 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3829⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R (R Z5417 u22 22) u86 86) u124 124),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u110 Z1968 110),(R (R Z6713 u68 68) u74 74),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3097,(R Z4574 u36 36)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4947 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1298,(R Z5807 u38 38),Z1298,Z1298⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z7071 u74 74),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,Z3397⟩,⟨⟨(R u65 Z446 65),(R (R Z5148 u36 36) u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,(R (R Z6144 u74 74) u104 104),Z1480,Z1480⟩,⟨(R u49 Z2607 49),(R (R Z7390 u108 108) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3684⟩,⟨⟨(R u110 Z707 110),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1761,Z6547,Z1761,Z1761⟩,⟨Z2912,(R Z7715 u104 104),Z2912,Z2912⟩,Z3874⟩,⟨⟨(R Z965 u84 84),(R Z5555 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2050,(R (R Z6777 u68 68) u118 118),Z2050,Z2050⟩,(R Z3200 u46 46),(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4796 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5708 u36 36) u38 38) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z6832 u68 68) u104 104),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5026 u38 38),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1370,Z5930,Z1370,Z1370⟩,⟨Z2471,(R Z7127 u74 74),Z2471,Z2471⟩,Z3493⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1513,Z6260,Z1513,Z1513⟩,⟨Z2679,Z7582,Z2679,Z2679⟩,Z3733⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6628,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2989 u42 42),(R (R Z7830 u104 104) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R (R Z4218 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4867 u36 36),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5757 u36 36) u38 38),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2238 u108 108),(R (R Z6875 u68 68) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z315 15),(R (R Z5063 u36 36) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1401,(R Z6019 u68 68),Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z7321,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3577⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z5271 u36 36) u84 84),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6404,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z7640,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩,⟨⟨(R u79 Z785 79),(R (R Z5396 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R Z6680 u108 108),Z1911,Z1911⟩,(R u127 Z3057 127),(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4931 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,(R Z5785 u36 36),Z1273,Z1273⟩,⟨(R u110 Z2327 110),(R Z6990 u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3333⟩,⟨⟨Z366,(R Z5106 u38 38),Z366,Z366⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z6112 u74 74),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2547 49),(R Z7351 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3637⟩,⟨⟨Z671,(R (R Z5328 u22 22) u86 86),Z671,Z671⟩,⟨Z1712,Z6482,Z1712,Z1712⟩,⟨(R u127 Z2846 127),(R Z7681 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3843⟩,⟨⟨Z917,Z5524,Z917,Z917⟩,⟨Z2002,(R (R Z6724 u68 68) u104 104),Z2002,Z2002⟩,(R u127 Z3151 127),Z4636⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4951 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1305 18),(R (R Z5814 u38 38) u124 124),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u110 Z2390 110),(R (R Z7100 u74 74) u104 104),(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3432⟩,⟨⟨(R u65 Z452 65),(R Z5156 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z6152 u74 74) u108 108),Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z7423,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3691⟩,⟨⟨(R u110 Z717 110),(R (R Z5355 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1787 u36 36),Z6560,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2929 49),(R (R Z7725 u108 108) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3879⟩,⟨⟨(R u18 Z972 18),(R (R Z5606 u96 96) u124 124),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6788 u68 68) u108 108),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u110 Z3213 110),(R Z4758 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R (R Z5716 u36 36) u96 96),Z1075,Z1075⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6837 u68 68) u118 118),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨Z284,Z5032,Z284,Z284⟩,⟨Z1377,(R (R Z5960 u68 68) u74 74),Z1377,Z1377⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7144 u74 74),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3505⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1533,(R Z6274 u108 108),Z1533,Z1533⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z7592 u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3756⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6644 u104 104),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u106 Z3001 106),(R Z7852 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4874 u38 38) u124 124),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5762 u36 36),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2249,(R Z6891 u74 74),Z2249,Z2249⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5074 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1405,(R Z6027 u68 68),Z1405,Z1405⟩,⟨(R u113 Z2533 113),Z7333,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3591⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z5276 u36 36) u84 84),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1628 u24 24),Z6440,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7646,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3800⟩,⟨⟨(R u79 Z793 79),(R (R Z5407 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1918,(R Z6686 u108 108),Z1918,Z1918⟩,(R Z3068 u124 124),Z4419⟩⟩,⟨⟨⟨Z162,(R (R Z4938 u22 22) u86 86),Z162,Z162⟩,⟨Z1285,(R Z5791 u38 38),Z1285,Z1285⟩,⟨Z2347,(R Z7019 u104 104),Z2347,Z2347⟩,Z3355⟩,⟨⟨(R u88 Z393 88),Z5134,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z6124 u74 74),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7370 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3644⟩,⟨⟨Z688,(R (R Z5336 u22 22) u86 86),Z688,Z688⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6514 u108 108),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2852 127),Z7694,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3858⟩,⟨⟨(R Z938 u17 17),(R Z5534 u96 96),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z2024 u104 104),(R (R Z6737 u68 68) u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3162 127),Z4698⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5006 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1315,Z5825,Z1315,Z1315⟩,⟨(R u110 Z2394 110),(R Z7107 u74 74),(R u110 Z2394 110),(R u110 Z2394 110)⟩,Z3451⟩,⟨⟨Z480,Z5189,Z480,Z480⟩,⟨Z1495,(R (R Z6164 u74 74) u118 118),Z1495,Z1495⟩,⟨(R u113 Z2634 113),(R Z7439 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3699⟩,⟨⟨(R u15 Z734 15),(R (R Z5362 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1797,Z6567,Z1797,Z1797⟩,⟨(R u113 Z2946 113),(R Z7743 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4058 u22 22) u86 86)⟩,⟨⟨Z980,(R Z5659 u96 96),Z980,Z980⟩,⟨Z2102,(R Z6817 u68 68),Z2102,Z2102⟩,(R u110 Z3222 110),(R (R Z4774 u36 36) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4785 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z995 u24 24),(R Z5667 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2110 106),(R (R Z6824 u68 68) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3241 63)⟩,⟨⟨Z249,(R Z5015 u36 36),Z249,Z249⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5864 u124 124),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7118 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3462⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1501,Z6242,Z1501,Z1501⟩,⟨Z2658,(R (R Z7469 u104 104) u108 108),Z2658,Z2658⟩,Z3716⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z6592,Z1809,Z1809⟩,⟨(R u113 Z2956 113),(R Z7753 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4855 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),(R (R Z5724 u38 38) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2204,(R (R Z6856 u68 68) u104 104),Z2204,Z2204⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z296 u86 86),(R Z5049 u124 124),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1393,(R Z5991 u68 68),Z1393,Z1393⟩,⟨(R u49 Z2516 49),(R (R Z7157 u74 74) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3536⟩,⟨⟨Z579,(R Z5257 u84 84),Z579,Z579⟩,⟨(R (R Z1550 u86 86) u96 96),Z6291,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2706 49),(R Z7617 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5386 u22 22) u38 38) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R Z6655 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3013 u124 124),(R (R (R Z4280 u22 22) u38 38) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4910 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1259 u17 17),(R Z5767 u36 36),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6927 u108 108),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3320⟩,⟨⟨(R u79 Z341 79),(R (R Z5080 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,Z6068,Z1410,Z1410⟩,⟨(R u113 Z2540 113),Z7340,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩,⟨⟨(R u79 Z645 79),(R (R Z5315 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6456,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),(R Z7662 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3817⟩,⟨⟨(R u18 Z878 18),(R (R Z5414 u22 22) u86 86),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u110 Z1955 110),Z6708,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3094,(R (R Z4554 u36 36) u38 38)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4943 u22 22) u38 38) u86 86),Z194,Z194⟩,⟨(R u18 Z1293 18),(R Z5803 u38 38),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u110 Z2382 110),(R Z7057 u74 74),(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3378⟩,⟨⟨(R u1 Z421 1),(R Z5144 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1465,(R Z6136 u74 74),Z1465,Z1465⟩,⟨Z2594,(R (R Z7381 u104 104) u118 118),Z2594,Z2594⟩,Z3661⟩,⟨⟨(R Z697 u46 46),(R (R (R Z5343 u22 22) u38 38) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u106 Z1753 106),(R Z6541 u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u88 Z2892 88),(R Z7707 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3866⟩,⟨⟨Z960,(R Z5548 u36 36),Z960,Z960⟩,⟨Z2038,(R (R Z6772 u68 68) u104 104),Z2038,Z2038⟩,Z3175,(R (R Z4735 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4791 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,Z5704,Z1063,Z1063⟩,⟨(R u106 Z2116 106),(R Z6829 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5021 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1364,Z5891,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7123 u74 74) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3488⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z6250,Z1507,Z1507⟩,⟨(R Z2671 u36 36),(R Z7573 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3726⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R Z6610 u108 108),Z1815,Z1815⟩,⟨Z2966,(R Z7781 u104 104),Z2966,Z2966⟩,Z4186⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4864 u36 36),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1181,(R (R Z5753 u36 36) u38 38),Z1181,Z1181⟩,⟨Z2235,(R (R Z6866 u68 68) u104 104),Z2235,Z2235⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1398,(R Z6006 u68 68),Z1398,Z1398⟩,⟨(R u113 Z2526 113),Z7295,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3557⟩,⟨⟨Z585,(R (R Z5267 u84 84) u96 96),Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6340,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),Z7633,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3767⟩,⟨⟨(R u15 Z766 15),(R (R Z5393 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,Z6671,Z1900,Z1900⟩,(R u63 Z3025 63),(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4926 u84 84) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1264,(R (R Z5781 u36 36) u124 124),Z1264,Z1264⟩,⟨(R Z2318 u46 46),Z6970,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3326⟩,⟨⟨Z349,(R (R (R Z5086 u22 22) u86 86) u124 124),Z349,Z349⟩,⟨Z1414,Z6092,Z1414,Z1414⟩,⟨(R u49 Z2544 49),(R Z7346 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3632⟩,⟨⟨(R u79 Z658 79),(R (R Z5323 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6474 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7673 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5430,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6715 u68 68),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3124,(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4948 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z1299 18),(R Z5808 u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z7075 u74 74) u104 104),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3417⟩,⟨⟨(R u65 Z447 65),(R Z5149 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,(R Z6147 u74 74),Z1481,Z1481⟩,⟨(R u49 Z2610 49),(R Z7395 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩,⟨⟨Z711,(R (R (R Z5352 u22 22) u86 86) u96 96),Z711,Z711⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨(R u49 Z2920 49),(R (R Z7716 u104 104) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨(R Z966 u84 84),(R Z5558 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6781 u68 68),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R Z3201 u46 46),(R (R Z4752 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1071 u86 86),(R (R Z5709 u36 36) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z6833 u68 68),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,(R u127 Z3254 127)⟩,⟨⟨Z275,(R (R Z5027 u38 38) u124 124),Z275,Z275⟩,⟨Z1371,(R Z5934 u108 108),Z1371,Z1371⟩,⟨(R Z2477 u46 46),(R (R Z7130 u74 74) u104 104),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3495⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1516,Z6264,Z1516,Z1516⟩,⟨Z2685,Z7585,Z2685,Z2685⟩,Z3735⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6631 u104 104),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R Z2990 u42 42),(R Z7831 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4868 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5758 u36 36) u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2240 u108 108),(R (R (R Z6876 u68 68) u108 108) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z317 15),(R (R Z5064 u38 38) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1402,(R Z6020 u68 68),Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R Z7325 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3578⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R Z5273 u36 36) u84 84),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6410,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2750 u118 118),(R Z7641 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3794⟩,⟨⟨(R u79 Z786 79),(R (R Z5404 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R (R Z6682 u108 108) u118 118),Z1912,Z1912⟩,(R u127 Z3061 127),(R (R (R Z4306 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4933 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1280,(R (R Z5786 u36 36) u124 124),Z1280,Z1280⟩,⟨(R u110 Z2328 110),Z6991,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3341⟩,⟨⟨(R Z377 u24 24),Z5107,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z6118 u74 74),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7352,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3639⟩,⟨⟨Z676,(R (R (R Z5329 u22 22) u86 86) u96 96),Z676,Z676⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6490,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2847 127),Z7689,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩,⟨⟨Z922,Z5531,Z922,Z922⟩,⟨Z2003,(R (R Z6726 u68 68) u108 108),Z2003,Z2003⟩,(R u127 Z3152 127),Z4678⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4975,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1306 18),(R Z5815 u38 38),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z7102 u74 74) u108 108),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,Z3433⟩,⟨⟨(R Z455 u74 74),(R Z5160 u38 38),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1491,(R Z6159 u74 74),Z1491,Z1491⟩,⟨(R u113 Z2624 113),Z7424,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3692⟩,⟨⟨(R Z718 u74 74),(R (R Z5359 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1788 u36 36),(R Z6562 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),(R Z7730 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩,⟨⟨(R u18 Z973 18),(R Z5607 u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2083,(R Z6807 u68 68),Z2083,Z2083⟩,(R u110 Z3215 110),Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R (R Z5717 u38 38) u96 96),Z1129,Z1129⟩,⟨Z2189,(R Z6838 u68 68),Z2189,Z2189⟩,(R u127 Z3260 127)⟩,⟨⟨Z286,Z5043,Z286,Z286⟩,⟨Z1388,(R Z5968 u68 68),Z1388,Z1388⟩,⟨(R u49 Z2509 49),(R Z7151 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3510⟩,⟨⟨(R u79 Z556 79),(R (R Z5224 u84 84) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1545,(R Z6276 u108 108),Z1545,Z1545⟩,⟨(R (R Z2698 u84 84) u124 124),Z7596,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3758⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z6647 u104 104) u118 118),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,(R u106 Z3008 106),(R (R (R Z4270 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5763 u36 36),Z1235,Z1235⟩,⟨Z2252,(R (R Z6894 u74 74) u104 104),Z2252,Z2252⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u79 Z331 79),(R (R Z5075 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1406,(R Z6028 u68 68),Z1406,Z1406⟩,⟨(R u113 Z2534 113),Z7335,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3613⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R Z5277 u38 38) u84 84),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨Z1629,Z6446,Z1629,Z1629⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7647 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3810⟩,⟨⟨(R Z810 u96 96),(R (R Z5408 u22 22) u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1919,(R Z6687 u108 108),Z1919,Z1919⟩,Z3085,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4939 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1286,(R Z5792 u38 38),Z1286,Z1286⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z7021 u104 104),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,Z3357⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5135,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1447,(R Z6128 u74 74),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z7374,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3645⟩,⟨⟨Z692,(R (R (R Z5338 u22 22) u86 86) u124 124),Z692,Z692⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6516 u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2859,(R Z7695 u118 118),Z2859,Z2859⟩,Z3860⟩,⟨⟨(R Z939 u17 17),(R Z5538 u96 96),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2025 u104 104),(R (R (R Z6741 u68 68) u74 74) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3163 127),Z4706⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5008 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1318,Z5828,Z1318,Z1318⟩,⟨(R u110 Z2398 110),(R (R Z7111 u74 74) u104 104),(R u110 Z2398 110),(R u110 Z2398 110)⟩,Z3452⟩,⟨⟨(R Z481 u42 42),Z5191,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1496,(R Z6166 u74 74),Z1496,Z1496⟩,⟨(R u113 Z2635 113),Z7441,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3701⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1798,Z6568,Z1798,Z1798⟩,⟨(R u113 Z2947 113),(R Z7748 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4060 u22 22) u86 86)⟩,⟨⟨(R u18 Z984 18),(R Z5660 u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2104 u42 42),(R Z6818 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z3225 u118 118),(R (R Z4775 u38 38) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23385 ok23385)
