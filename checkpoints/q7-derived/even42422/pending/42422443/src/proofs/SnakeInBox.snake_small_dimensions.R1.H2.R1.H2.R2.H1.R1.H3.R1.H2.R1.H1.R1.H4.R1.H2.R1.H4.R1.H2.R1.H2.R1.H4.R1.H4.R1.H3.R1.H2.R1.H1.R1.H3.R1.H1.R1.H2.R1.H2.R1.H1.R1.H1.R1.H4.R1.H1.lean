import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s23354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927843788759089210) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 860290892048072712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071978770998018190) (lf 12349243412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117027414004498644) (lf 103361341423676) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13624254603) (lf 85766739034136) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 846770194809847850) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134423) (lf 127554355527716) (lf 14430134423) (lf 14430134423)) (lf 139104664395965)) (node (node (lf 14161240211) (lf 8043708243428550230044) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 127556167499880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 134151828045866) (lf 778319) (lf 778319)) (lf 3162411)) (node (node (lf 103914654638229) (lf 1135002771931070510) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 9003001974662858768392) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 846774591044419634) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 79169669234704) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 860285394758287372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 663569) (lf 9002812830075578630164) (lf 663569) (lf 663569)) (node (lf 16577650871) (lf 127550328799300) (lf 16577650871) (lf 16577650871))) (node (node (lf 95117487743109) (lf 954858784151683096) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147563759878158) (lf 15570108511) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 104576584825608357357895706) (lf 846766894463025188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535)) (node (node (lf 1237015) (lf 8264925063722461151272) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 738665111048454152) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 15570763880) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 270351) (lf 954876376337989704) (lf 270351) (lf 270351)) (node (lf 57729796874311) (lf 91268860657676) (lf 57729796874311) (lf 57729796874311)) (node (lf 892973) (lf 103366441599036) (lf 892973) (lf 892973)) (lf 89619861536784))) (node (node (node (lf 10134560903) (lf 9150341744470226436112) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 12819005460) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605092909203) (lf 81371108769812) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114361) (lf 990902974870585418) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892722831) (lf 1008923970718318616) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 1044940129527726140) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398294557) (lf 1044925280483409956) (lf 51133398294557) (lf 51133398294557)) (lf 3219847)) (node (node (lf 1261025489527668744) (lf 8265105207707556298792) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 68723570860061) (lf 801715505026449416) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 15570108484) (lf 7852630117) (lf 7852630117)) (lf 3490127)) (node (node (lf 1237135) (lf 1117015860944044104) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 990893082487259148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317522337872) (lf 134152767569988) (lf 202317522337872) (lf 202317522337872)) (lf 774708756574732316))) (node (node (node (lf 79791760605864921497911300) (lf 1134986279256653840) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 860290893927120932) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 91270471270436) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 720655664502898824) (lf 9150359765465805717532) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1387172460260261908) (lf 1044943972181205062) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 121510733455517) (lf 11140956198) (lf 121510733455517) (lf 121510733455517)) (lf 3391773)) (node (node (lf 14698373275) (lf 981879282807144492) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 891787497708224520) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 16375513168) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 303139) (lf 9298167936022699835476) (lf 303139) (lf 303139)) (node (lf 7315529741) (lf 990868890010124300) (lf 7315529741) (lf 7315529741)) (node (lf 2007157) (lf 891816085010546748) (lf 2007157) (lf 2007157)) (lf 954857689941966892)))) (node (node (node (node (lf 1204357) (lf 123156241842248) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 909832137216704520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663631) (lf 111060607123476) (lf 663631) (lf 663631)) (node (lf 8121147479) (lf 990895279363031100) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 1008892084880637976) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 1564856) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076798001593970114710) (lf 6936777502612443775012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606779068)) (node (node (lf 1946361877) (lf 9150539909450900865052) (lf 1946361877) (lf 1946361877)) (node (lf 136351858475176) (lf 134148204101727) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 11945934898) (lf 1827023) (lf 1827023)) (lf 3408175)) (node (node (lf 103914386137229) (lf 9150539919346505515054) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 7453151215494289850380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077480) (lf 891810587452407858) (lf 136355080077480) (lf 136355080077480)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 6198808649475800924176) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 76972189843468) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223377) (lf 945857086750343188) (lf 6510223377) (lf 6510223377)) (node (lf 206716307161192) (lf 1044950569250865220) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 702640716170477700) (lf 116553870278680) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 860290894866645042) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733373595) (lf 846766897147379748) (lf 121510733373595) (lf 121510733373595)) (lf 2023663)) (node (node (lf 5838921751) (lf 963862685005971496) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 828753600028393480) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 108864268189756) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 778267) (lf 1135020364117164104) (lf 778267) (lf 778267)) (node (lf 44535120437257) (lf 97865930522636) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 945859288189517884) (lf 7449731119) (lf 7449731119)) (lf 783715955024183312))) (node (node (node (lf 13355835527) (lf 7600833256674315042832) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 105013293121556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206032956583854226) (lf 990873288056635412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445854497302812360888) (lf 115455969345616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892706439) (lf 756690504137375772) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 108858027065412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321749) (lf 9003001990056021557284) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 3959644179) (lf 9150566937645734903848) (lf 3959644179) (lf 3959644179)) (node (lf 4094009373) (lf 846777894142705672) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 115462009143366) (lf 7852564517) (lf 7852564517)) (lf 3293523)) (node (node (lf 2214830097) (lf 8043735292514105196622) (lf 2214830097) (lf 2214830097)) (node (lf 5436432397) (lf 846753701128798220) (lf 5436432397) (lf 5436432397)) (node (lf 7852679219) (lf 111063023091786) (lf 7852679219) (lf 7852679219)) (lf 1134996726765027356))) (node (node (node (lf 756683911430455428) (lf 8265096187314162008080) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 909832139095752740) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206611) (lf 93469494558756) (lf 134705007206611) (lf 134705007206611)) (lf 68727732019261)) (node (node (lf 87970662154376) (lf 837755297430192156) (lf 87970662154376) (lf 87970662154376)) (node (lf 65424633258007) (lf 990902975072010314) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103322218653) (lf 101166210482214) (lf 139103322218653) (lf 139103322218653)) (lf 3359007)) (node (node (lf 51131384569877) (lf 8265069181109560524844) (lf 51131384569877) (lf 51131384569877)) (node (lf 21475328032) (lf 1044909887320522760) (lf 21475328032) (lf 21475328032)) (node (lf 16577781959) (lf 127558113624156) (lf 16577781959) (lf 16577781959)) (lf 3178857)) (node (node (lf 1351843) (lf 9150593986731289870426) (lf 1351843) (lf 1351843)) (node (lf 7315628045) (lf 990868891083964428) (lf 7315628045) (lf 7315628045)) (node (lf 8389566549) (lf 990895278289092668) (lf 8389566549) (lf 8389566549)) (lf 1135001675037114412)))) (node (node (node (node (lf 1335431) (lf 1008919577168183374) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 105012488142856) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523123217) (lf 127553281785876) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130803) (lf 108857020432452) (lf 16712130803) (lf 16712130803))) (node (node (lf 24740957921293) (lf 981877083783626776) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119165653132) (lf 1564740) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711950549) (lf 9002812838871671652388) (lf 16711950549) (lf 16711950549)) (lf 1007727)) (node (node (lf 117108525670547) (lf 9298140883638609985564) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513960) (lf 666607516205088776) (lf 16644513960) (lf 16644513960)) (node (lf 1585320401457250336) (lf 134152364916786) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506487)) (node (node (lf 6936696433977169445004) (lf 1008906378532159542) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 9002677717688710758412) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943819) (lf 8117459203021131530290) (lf 16040943819) (lf 16040943819)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 8264843985735028801552) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 945832893937762316) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 846758099175309332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554745) (lf 1098999263142838340) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 774704907479523460) (lf 136347495497752) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260750) (lf 1098983324385181746) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 990882084149559332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445859000902036996286)) (node (node (lf 14429642887) (lf 1134999473396187176) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 103363220307976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 127555966140476) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 1319067) (lf 1117009263874179144) (lf 1319067) (lf 1319067)) (node (lf 6107553867) (lf 9395896332) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 1098981675520393276) (lf 16040911023) (lf 16040911023)) (lf 963859940119330832))) (node (node (node (lf 7305658333200028598407) (lf 7822203192758487072784) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 990896931314827284) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 8117513229723985657876) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 134148204101712) (lf 8255135803) (lf 8255135803))) (node (node (lf 44531361882121) (lf 8264898035527627112476) (lf 44531361882121) (lf 44531361882121)) (node (lf 3422855189) (lf 120952655151172) (lf 3422855189) (lf 3422855189)) (node (lf 8389369941) (lf 97867675353126) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 10537361555) (lf 9298275998224501112872) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021037) (lf 1044936277747367944) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 13556645962) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 270361) (lf 9150548944137946316878) (lf 270361) (lf 270361)) (node (lf 7315628107) (lf 76971183210508) (lf 7315628107) (lf 7315628107)) (node (lf 16846332147) (lf 127555697705040) (lf 16846332147) (lf 16846332147)) (lf 92369916067880))) (node (node (node (lf 92368641532036) (lf 9298122862643030704144) (lf 92368641532036) (lf 92368641532036)) (node (lf 24741897609229) (lf 1044940127917113380) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 97867541135396) (lf 14832803989) (lf 14832803989)) (lf 14020088513050138345532)) (node (node (lf 5570453523) (lf 927827290380369948) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 127556167467088) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811344028) (lf 12349423658) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 9150539918246993887276) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 8560181037701221892104) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 134155988795496) (lf 1908841) (lf 1908841)) (lf 3408241)) (node (node (lf 1351717) (lf 105013293342740) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 828752501322055700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 891816085681651772) (lf 139104664576213) (lf 139104664576213)) (lf 963865988708352046)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135030262339436640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 666609717040283660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223433) (lf 6936777493816350752788) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 990902974870536260) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720907) (lf 94562832187416) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 1826896) (lf 1433647) (lf 1433647)) (node (lf 16644833494) (lf 990893084097871908) (lf 16644833494) (lf 16644833494)) (lf 1720442135784570974)) (node (node (lf 116558702747794) (lf 8264916056523206393896) (lf 116558702747794) (lf 116558702747794)) (node (lf 67623924949035) (lf 9002677715489687502856) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 13557497930) (lf 942187) (lf 942187)) (lf 3375425)) (node (node (lf 8117414155484147122316) (lf 1135009369000837178) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 6936714439023520940044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 8560280139982768406578) (lf 15772246187) (lf 15772246187)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 7600815242275805528080) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 105012756578316) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 81369229721620) (lf 133605361361107) (lf 133605361361107)) (node (lf 17249018101) (lf 1044943972181082182) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301985295) (lf 981897974504865816) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 12819300460) (lf 3959873587) (lf 3959873587)) (node (lf 1810525) (lf 8117459195324550135844) (lf 1810525) (lf 1810525)) (lf 141304157634784)) (node (node (lf 10330320810210796666888) (lf 8265096200508301541416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094124077) (lf 120955406614536) (lf 4094124077) (lf 4094124077)) (node (lf 7315726437) (lf 13556596804) (lf 7315726437) (lf 7315726437)) (lf 3424585)) (node (node (lf 1269911) (lf 1117010363385823304) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 134149814779916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315726417) (lf 115461069619268) (lf 7315726417) (lf 7315726417)) (lf 107213926793240))) (node (node (node (lf 22541666230281) (lf 963849490866438160) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664843) (lf 81371108990996) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158293) (lf 9003001981259928535060) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 1098999263142969436) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389081661512728584) (lf 774704902646890524) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852236837) (lf 7248535620) (lf 7852236837) (lf 7852236837)) (node (lf 123709890978005) (lf 111061815083046) (lf 123709890978005) (lf 123709890978005)) (lf 3424537)) (node (node (lf 12550627475) (lf 7822257251347178405932) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198956) (lf 7305757404690416893960) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047274535) (lf 14093533264) (lf 7047274535) (lf 7047274535)) (lf 3473761)) (node (node (lf 794657) (lf 9150593980134220103758) (lf 794657) (lf 794657)) (node (lf 7315529797) (lf 1098955282677530636) (lf 7315529797) (lf 7315529797)) (node (lf 16577880243) (lf 1098993770148298834) (lf 16577880243) (lf 16577880243)) (lf 783720904101576748))) (node (node (node (lf 5033517067) (lf 756690501989793816) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 12819152934) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 108862657576996) (lf 1761367) (lf 1761367)) (lf 139105067049149)) (node (node (lf 14161191059) (lf 1116978477548503068) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 115455969452114) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 11409162282) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 103914386186389) (lf 9298167914032467279916) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 1044909887320621064) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 891813893235064882) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539313)) (node (node (lf 125905692598437) (lf 12818677855) (lf 125905692598437) (lf 125905692598437)) (node (lf 131405532684431) (lf 9002749779680795328532) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461525) (lf 8117477222917199183932) (lf 139104664461525) (lf 139104664461525)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963872585778118714) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 105012487815176) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 103364025614356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980628) (lf 1098981670956695612) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11476787339) (lf 927827290380009496) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 105014769844266) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16577650887) (lf 11006738468) (lf 16577650887) (lf 16577650887)) (lf 1153060609606975708)) (node (node (lf 14161436819) (lf 8265069172313467502620) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 127550597431391) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 6936777505910978658346) (lf 1843423) (lf 1843423)) (lf 3326251)) (node (node (lf 121506840682645) (lf 7822347324439237607470) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 9003056017858387312648) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108541542568) (lf 846774591849726002) (lf 128108541542568) (lf 128108541542568)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 927820693310210064) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 105015709630476) (lf 1384489) (lf 1384489)) (node (lf 6510223433) (lf 846777894948012052) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 7248412740) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 100060390408216) (lf 95118293082253) (lf 95118293082253)) (node (lf 1360147563759845390) (lf 1564780) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 121510733439179) (lf 7453331372673524531236) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 1677910035) (lf 8043618178033072422952) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648923) (lf 8117306057544056471560) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 1507436) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 778273) (lf 963883575726948424) (lf 778273) (lf 778273)) (node (lf 44535120453641) (lf 6567788564747913576460) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 891816092660973628) (lf 1957999) (lf 1957999)) (lf 734172510832263184))) (node (node (node (lf 11208302727) (lf 9297915697060171284496) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 860285395295158292) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056162730178) (lf 1098959680724041748) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17249018089) (lf 111057922818122) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745222795) (lf 1008926169741606936) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 105015977803836) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389369947) (lf 1098968476817162276) (lf 8389369947) (lf 8389369947)) (lf 3227907)) (node (node (lf 1269787) (lf 9150548923247225389096) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 801715505831755784) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 884804) (lf 7315693637) (lf 7315693637)) (lf 3162451)) (node (node (lf 1564815) (lf 1135030259721961544) (lf 1564815) (lf 1564815)) (node (lf 5436432453) (lf 101164465881100) (lf 5436432453) (lf 5436432453)) (node (lf 202317388120144) (lf 108863999836230) (lf 202317388120144) (lf 202317388120144)) (lf 783715955829489692))) (node (node (node (lf 79791760605869319544422404) (lf 7822347307946563190800) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6862972516324592599178) (lf 105014366863396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832804051) (lf 828753601907441700) (lf 14832804051) (lf 14832804051)) (lf 16846119099)) (node (node (lf 79724123619464) (lf 9297933718055750565916) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 108864469827654) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 134151559610406) (lf 139103053766813) (lf 139103053766813)) (lf 3440925)) (node (node (lf 1286173) (lf 1008900880974020652) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 909801896486141960) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 120960372670546) (lf 15638257831) (lf 15638257831)) (lf 3195235)) (node (node (lf 319523) (lf 8265123247394833252438) (lf 319523) (lf 319523)) (node (lf 7315628101) (lf 76973062357004) (lf 7315628101) (lf 7315628101)) (node (lf 68727597867093) (lf 909830483788464188) (lf 68727597867093) (lf 68727597867093)) (lf 963864889196724268)))) (node (node (node (node (lf 1335429) (lf 136350381572168) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 945860934235734024) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465169) (lf 9932767252) (lf 5436465169) (lf 5436465169)) (node (lf 8121147447) (lf 9003002003250161090620) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 774711497837576216) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 1507423) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101255893) (lf 801730898994544676) (lf 15101255893) (lf 15101255893)) (lf 1139548161054572732)) (node (node (lf 46731190542357) (lf 9298113862040845713436) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 76974940848136) (lf 16644513974) (lf 16644513974)) (node (lf 12986944728738600452128) (lf 11946033202) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506479)) (node (node (lf 121506572181645) (lf 9298113871936450363438) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 666609716033650700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 97861904138290) (lf 1925227) (lf 1925227)) (lf 3506553))) (node (node (node (lf 9463472261) (lf 702640711539064848) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 891789698409218060) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 990893083024130068) (lf 1728595) (lf 1728595)) (node (lf 206716307144808) (lf 115455969345604) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 774698310208405636) (lf 117653516124184) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 105015306387506) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003407855819) (lf 9002857874867945439268) (lf 138003407855819) (lf 138003407855819)) (lf 2023615)) (node (node (lf 12282159251) (lf 981877083783888936) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 747672310303211528) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 111063291478076) (lf 1892515) (lf 1892515)) (lf 3260741)) (node (node (lf 188431) (lf 963886874261880904) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 12349177868) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 990895284463304764) (lf 16040943823) (lf 16040943823)) (lf 819744752043212816))) (node (node (node (lf 11208417415) (lf 7822194185559232315408) (lf 11208417415) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 81370236354580) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8929206034056095482002) (lf 1044916484390387732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 120953527566416) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 7822176177757792567324) (lf 13892968591) (lf 13892968591)) (node (lf 4094058533) (lf 111057050353732) (lf 4094058533) (lf 4094058533)) (node (lf 8389402717) (lf 1044925280752042020) (lf 8389402717) (lf 8389402717)) (lf 3293449)) (node (node (lf 6107127819) (lf 9298140890235679752232) (lf 6107127819) (lf 6107127819)) (node (lf 8389107757) (lf 101164197117960) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 120959567364166) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 270365) (lf 8265096221399022469198) (lf 270365) (lf 270365)) (node (lf 6241738821) (lf 8117414146134136815628) (lf 6241738821) (lf 6241738821)) (node (lf 8255332403) (lf 990902981044699210) (lf 8255332403) (lf 8255332403)) (lf 774711505823563816))) (node (node (node (lf 79174032212100) (lf 9298113855443775946768) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 105014366961700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 6936741473815424745508) (lf 121510330785941) (lf 121510330785941)) (lf 68727329366109)) (node (node (lf 1204243) (lf 7822257242551085383708) (lf 1204243) (lf 1204243)) (node (lf 1396180759362289686) (lf 1044946171204460618) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 139103053717661) (lf 1044936279760633894) (lf 139103053717661) (lf 139103053717661)) (lf 3473695)) (node (node (lf 51131384569869) (lf 7896161321232462676012) (lf 51131384569869) (lf 51131384569869)) (node (lf 21475328032) (lf 74774039003144) (lf 21475328032) (lf 21475328032)) (node (lf 16577781927) (lf 14764834908) (lf 16577781927) (lf 16577781927)) (lf 3211625)) (node (node (lf 1368227) (lf 9298167939321234718810) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1098955282677858316) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 1044938474622844988) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 837765199141748782)))) (node (node (node (node (lf 1204363) (lf 1008923975214694486) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 74774039224328) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223439) (lf 9932996628) (lf 6510223439) (lf 6510223439)) (node (lf 16712130791) (lf 1044943972181000260) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946296333) (lf 1008898681950502936) (lf 1946296333) (lf 1946296333)) (node (lf 103365704237196) (lf 778308) (lf 103365704237196) (lf 103365704237196)) (node (lf 15034138836) (lf 846777896021753892) (lf 15034138836) (lf 15034138836)) (lf 1007711)) (node (node (lf 117108525670533) (lf 9298167905236374257692) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 666607517010395144) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 12617973820) (lf 17248821469) (lf 17248821469)) (lf 3359035)) (node (node (lf 8117288054694580748428) (lf 1135007169977581622) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 6272631652368769122316) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 891810590002561074) (lf 16040943787) (lf 16040943787)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 6346436645261274316816) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 990868890211549196) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 846758101054357524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130793) (lf 127550597431364) (lf 16712130793) (lf 16712130793))) (node (node (lf 1171471) (lf 138546787188760) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 105015978426428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 1044925280483311652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050873)) (node (node (lf 14429905047) (lf 8265069178910537269288) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 9127362568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 12617351228) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 1319063) (lf 1135023662652096584) (lf 1319063) (lf 1319063)) (node (lf 50033081278475) (lf 120955675049996) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 108863999754308) (lf 16040714415) (lf 16040714415)) (lf 1008895936393117712))) (node (node (node (lf 1122313) (lf 7822257235954015617040) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 990873288258060308) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 8560235087493820203028) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 9003002015344788996178) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035172900632860393480) (lf 9150341751067296202780) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852154917) (lf 127556167467076) (lf 7852154917) (lf 7852154917)) (node (lf 6241820701) (lf 12349390886) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 10537361547) (lf 7822203208151649861676) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 101164197445640) (lf 139100906021021) (lf 139100906021021)) (node (lf 134155989721252) (lf 120959835799626) (lf 134155989721252) (lf 134155989721252)) (lf 3375457)) (node (node (lf 6509830169) (lf 9298122896727891165262) (lf 6509830169) (lf 6509830169)) (node (lf 6241738765) (lf 945832893065232396) (lf 6241738765) (lf 6241738765)) (node (lf 16443662547) (lf 12348915792) (lf 16443662547) (lf 16443662547)) (lf 1008898686447255592))) (node (node (node (lf 1138699) (lf 8265123208911926280208) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 105014367191076) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416725) (lf 12349374500) (lf 16443416725) (lf 16443416725)) (lf 14020088509751603462204)) (node (node (lf 10134659219) (lf 954848888547246108) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 12818677840) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 103365502009386) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 9298113870836938735660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 9002902895471056437256) (lf 614467) (lf 614467)) (node (lf 8121032777) (lf 16375513196) (lf 8121032777) (lf 8121032777)) (lf 3457393)) (node (node (lf 3020234789) (lf 12818571332) (lf 3020234789) (lf 3020234789)) (node (lf 131405532717255) (lf 6936714443421567451156) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 8117459208518689669180) (lf 139104933028069) (lf 139104933028069)) (lf 981880387217866798)))) (node (node (node (node (lf 1089541) (lf 702640708586242064) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 860277698176778252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 663625) (lf 801722102096216084) (lf 663625) (lf 663625)) (node (lf 16577880247) (lf 111057922768964) (lf 16577880247) (lf 16577880247))) (node (node (lf 95117487743115) (lf 954857684640038936) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 14094426194) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644833492) (lf 1044936279626416164) (lf 16644833492) (lf 16644833492)) (lf 2105595)) (node (node (lf 116558232961156) (lf 9297933724652820332584) (lf 116558232961156) (lf 116558232961156)) (node (lf 67623924883483) (lf 90169080578056) (lf 67623924883483) (lf 67623924883483)) (node (lf 106994141370981130044981282) (lf 1507408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 8117414157133615890572) (lf 8265096210403906191418) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 738667309266403340) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498567338) (lf 9003001997752602951730) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 7822176171160722800656) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 76973062479884) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 945837291111743508) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303956283577) (lf 108858899562566) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956875) (lf 1008919572671741976) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 134153237889140) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321755) (lf 8117477209723059650596) (lf 6510321755) (lf 6510321755)) (lf 3162371)) (node (node (lf 1261025489527685140) (lf 9150539916047970631720) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4094124061) (lf 127552476479496) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 655428) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 1269903) (lf 1135024762163740744) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 7305712370893166362636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657385143260479568) (lf 120958627840068) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 95668450738200))) (node (node (node (lf 40133852274697) (lf 981863889644355600) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361732267) (lf 1098983322371915796) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045637) (lf 1044916484659019796) (lf 64327672045637) (lf 64327672045637)) (lf 16846315739)) (node (node (lf 10035389081661512712200) (lf 7822194192156302082076) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7852236821) (lf 134153237332036) (lf 7852236821) (lf 7852236821)) (node (lf 139103322218715) (lf 11140726822) (lf 139103322218715) (lf 139103322218715)) (lf 3490073)) (node (node (lf 14698111123) (lf 9297996777246626889772) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 846751502105542664) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 14764703824) (lf 6912794663) (lf 6912794663)) (lf 3490145)) (node (node (lf 10805813393) (lf 9298167932724164952142) (lf 10805813393) (lf 10805813393)) (node (lf 5436383245) (lf 909804095912099852) (lf 5436383245) (lf 5436383245)) (node (lf 16846315731) (lf 120958627971164) (lf 16846315731) (lf 16846315731)) (lf 819749701120606252))) (node (node (node (lf 9597722763) (lf 774704900767711256) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 12819185706) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248672278) (lf 111061680865316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224719069)) (node (node (lf 12013723795) (lf 1134992876326420508) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1098993770618060882) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 120957688315946) (lf 794719) (lf 794719)) (lf 3309863)) (node (node (lf 103914386186381) (lf 7822257252446690033710) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 74774039101448) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 101167015788594) (lf 136904835915945) (lf 136904835915945)) (lf 3178869)) (node (node (lf 774711505958748292) (lf 860264503768612872) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1071978770998051014) (lf 91269397528596) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298276040563618513108) (lf 909830486070214716) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 981884785264377910))))) (node (node (node (node (node (lf 1106053) (lf 1008908582051905594) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 74773166587912) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465225) (lf 9932668948) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982748884) (lf 9002956967253887303740) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13624270987) (lf 954848888546885656) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 1098983323848310826) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430036119) (lf 134151425392676) (lf 14430036119) (lf 14430036119)) (lf 1153060609606975676)) (node (node (lf 7748434236364146507923) (lf 8043735265026314502172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 1099005865245966440) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 12349489202) (lf 1827035) (lf 1827035)) (lf 3457325)) (node (node (lf 103914654638221) (lf 7896161322331974303790) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768226848834) (lf 81373255860236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425576) (lf 8117414167024857743410) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 954842291477086224) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 846753702135431180) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 101165002424340) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693419988264583272) (lf 134148203872324) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293049477) (lf 954865381221548056) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 884831) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 846766895268331556) (lf 138003542139091) (lf 138003542139091)) (lf 2056431)) (node (node (lf 3691192343) (lf 8264979106917989695528) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 8560027915313891016712) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 16376070260) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 221207) (lf 981897974504865864) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 93467883945996) (lf 57729259986953) (lf 57729259986953)) (node (lf 909391) (lf 909830491170488380) (lf 909391) (lf 909391)) (lf 756694357259911184))) (node (node (node (lf 13355786375) (lf 6862963493724590800912) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 101165002645524) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8043744303020015894674) (lf 8117477200926966628372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018041) (lf 990902975944425546) (lf 17249018041) (lf 17249018041))) (node (node (lf 13892706443) (lf 1117015860944044056) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 103361341546556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241869853) (lf 8560280132286187012132) (lf 6241869853) (lf 6241869853)) (lf 3285391)) (node (node (lf 3959660571) (lf 9298122875837170237480) (lf 3959660571) (lf 3959660571)) (node (lf 499741) (lf 8117369107938839773192) (lf 499741) (lf 499741)) (node (lf 7315693605) (lf 16375513156) (lf 7315693605) (lf 7315693605)) (lf 3195219)) (node (node (lf 8191210140627507527822) (lf 1135043453861691464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787979) (lf 1098979473544347660) (lf 6241787979) (lf 6241787979)) (node (lf 1990771) (lf 1044943977549987910) (lf 1990771) (lf 1990771)) (lf 819744752848519196))) (node (node (node (lf 92918464454791) (lf 7896161305839299887120) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695816810658) (lf 90166329376804) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416787) (lf 6936723459416915230756) (lf 16443416787) (lf 16443416787)) (lf 9298289549712696230074)) (node (node (lf 87970662170764) (lf 7822203199355556839452) (lf 87970662170764) (lf 87970662170764)) (node (lf 30239992635415) (lf 108858899685446) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218709) (lf 6936777503711955402790) (lf 139103322218709) (lf 139103322218709)) (lf 3490077)) (node (node (lf 33537050976269) (lf 1116987273641525292) (lf 33537050976269) (lf 33537050976269)) (node (lf 21475328032) (lf 74772159954952) (lf 21475328032) (lf 21475328032)) (node (lf 16040911047) (lf 14093746258) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 352291) (lf 9150593984532266614870) (lf 352291) (lf 352291)) (node (lf 6241689613) (lf 1098955282677628940) (lf 6241689613) (lf 6241689613)) (node (lf 8389599349) (lf 103359462277180) (lf 8389599349) (lf 8389599349)) (lf 981879287706239020)))) (node (node (node (node (lf 1138823) (lf 138546787188771) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 990896930509520904) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412361) (lf 115458653700116) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896951) (lf 1044938474891575356) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155085) (lf 92363808899096) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 12819333180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711868629) (lf 8117369123332002562084) (lf 16711868629) (lf 16711868629)) (lf 1153060609204125884)) (node (node (lf 5704458261) (lf 8265105201110486532124) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475176) (lf 81372987424776) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585320401457348640) (lf 127555295051826) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424565)) (node (node (lf 121508719730837) (lf 954863182198407222) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 7748299120674179547148) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 1044932977064706098) (lf 7315742763) (lf 7315742763)) (lf 3539321))) (node (node (node (lf 10000343173) (lf 7822122127965194256400) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667058085896) (lf 909832137485139980) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 50033618214931) (lf 1098979474081218580) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554793) (lf 1098993765584617540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 774704907479523466) (lf 119852807815192) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 855780147877691534) (lf 990896933328093234) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410684874907) (lf 909817289648930852) (lf 120410684874907) (lf 120410684874907)) (lf 1958111)) (node (node (lf 14429642899) (lf 1008898681950765096) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 97865662087176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 12617121852) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 778263) (lf 981901273039798344) (lf 778263) (lf 778263)) (node (lf 57729796874249) (lf 103363488743436) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 1044938479991849020) (lf 16040943791) (lf 16040943791)) (lf 837759150552727568))) (node (node (node (lf 13355901063) (lf 8043555114444149587984) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 909808494965243924) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 81371108868116) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 1098999263142838352) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 7895963154052764991516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094058517) (lf 12818448452) (lf 4094058517) (lf 4094058517)) (node (lf 6510321693) (lf 9003056033251550101540) (lf 6510321693) (lf 6510321693)) (lf 3326217)) (node (node (lf 6107389979) (lf 9150593959243499175976) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 891813890416492552) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 127556637229126) (lf 16443580645) (lf 16443580645)) (lf 3424599)) (node (node (lf 6509830173) (lf 8043744299713359953998) (lf 6509830173) (lf 6509830173)) (node (lf 7315480645) (lf 846753703007846412) (lf 7315480645) (lf 7315480645)) (node (lf 7718199347) (lf 111063023321162) (lf 7718199347) (lf 7718199347)) (lf 819747502097350696))) (node (node (node (lf 92368171745412) (lf 8265105194513416765456) (lf 92368171745412) (lf 92368171745412)) (node (lf 1417261) (lf 945860936114782244) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 765702101975515172) (lf 134704470319253) (lf 134704470319253)) (lf 14020088513050675347516)) (node (node (lf 5570207763) (lf 8264979100320919928860) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362191382) (lf 111063493083210) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1135030266232520916) (lf 1044926379995037734) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3490079)) (node (node (lf 85835946946058649289785356) (lf 8043735273822407524396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2621472) (lf 1098953083654275080) (lf 2621472) (lf 2621472)) (node (lf 15503777959) (lf 134155183489116) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 1400995) (lf 105012488036360) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 90169885884436) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 103361341325372) (lf 139104933028083) (lf 139104933028083)) (lf 95668450951214)))) (node (node (node (node (lf 1335435) (lf 1008923977362178134) (lf 1335435) (lf 1335435)) (node (lf 127004935774343) (lf 1098983321566609416) (lf 127004935774343) (lf 127004935774343)) (node (lf 53331750412305) (lf 134150351650836) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130775) (lf 1098987168514752580) (lf 16712130775) (lf 16712130775))) (node (node (lf 3020038157) (lf 1116985074618007576) (lf 3020038157) (lf 3020038157)) (node (lf 846771849111306380) (lf 13557555274) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 136354475983060) (lf 101166076166180) (lf 136354475983060) (lf 136354475983060)) (lf 974959)) (node (node (lf 85771907383428) (lf 774711499716657192) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 7748299118475156291592) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304993) (lf 1507396) (lf 15101304993) (lf 15101304993)) (lf 3391803)) (node (node (lf 8117414157133615939732) (lf 954865381221662778) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583311200390) (lf 90169349013516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 1044932977064804402) (lf 16846250187) (lf 16846250187)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 6862945479326081286160) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1044940126306500620) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410953392339) (lf 9002857866071852417044) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130745) (lf 1099005860212703300) (lf 16712130745) (lf 16712130745))) (node (node (lf 3154255887) (lf 954876376337989656) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 12819300420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 90167201792036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050849)) (node (node (lf 963870385950048390) (lf 9150512894450206359592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 108860778528776) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 134153036005436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293511)) (node (node (lf 1319055) (lf 981902372551442504) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 127552744914956) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 111063023042628) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 92369915805720))) (node (node (node (lf 13745036271623) (lf 927820693310603280) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 1044916484390510612) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 9002956945263654748180) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 9003056058540317540434) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389073414974177288) (lf 9297915703657241051164) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852154901) (lf 127550328922180) (lf 7852154901) (lf 7852154901)) (node (lf 68725718556701) (lf 103365233573926) (lf 68725718556701) (lf 68725718556701)) (lf 3522833)) (node (node (lf 12550643867) (lf 7822239236948668891180) (lf 12550643867) (lf 12550643867)) (node (lf 139100905906333) (lf 1098979473275912200) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 13556875338) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 270353) (lf 8265123242996786741326) (lf 270353) (lf 270353)) (node (lf 7315480589) (lf 990868890010025996) (lf 7315480589) (lf 7315480589)) (node (lf 16443662515) (lf 134152767570000) (lf 16443662515) (lf 16443662515)) (lf 1116985077504344104))) (node (node (node (lf 2885787659) (lf 9150593946049359642640) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898317) (lf 90167202013220) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206549) (lf 103365099356196) (lf 134705007206549) (lf 134705007206549)) (lf 139105067245789)) (node (node (lf 10403094675) (lf 963856087936204828) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1044950569250971730) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 11409063978) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3326245)) (node (node (lf 85837127663781805736230924) (lf 8265123224305089069100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 909801896888844296) (lf 680003) (lf 680003)) (node (lf 8121032745) (lf 846777896961278002) (lf 8121032745) (lf 8121032745)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 115461539487826) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 738671708118220820) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 8560181066288524214332) (lf 139104933028053) (lf 139104933028053)) (lf 1008901984982138926)))) (node (node (node (node (lf 872488965) (lf 756683904919994384) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 860280996711710732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416017) (lf 801722102901522452) (lf 5436416017) (lf 5436416017)) (node (lf 16577781975) (lf 115454224498756) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049483) (lf 981879282806915096) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 14765514844) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 101166076493860) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 954848892909928580) (lf 7822203205952626606120) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446281242) (lf 828752500516749320) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 14094368850) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 270363) (lf 9150539925943575281722) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 7453223273088327909388) (lf 57729259987013) (lf 57729259987013)) (node (lf 1024109) (lf 9003056040948131495986) (lf 1024109) (lf 1024109)) (lf 3408255))) (node (node (node (lf 4765048839) (lf 8043537100045640073232) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 860277698713649172) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361377491) (lf 990873288056537108) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114409) (lf 1098987168514834502) (lf 16712114409) (lf 16712114409))) (node (node (lf 9731956871) (lf 981901273039798296) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 105015977476156) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 909817291930681380) (lf 53332555816989) (lf 53332555816989)) (lf 3187075)) (node (node (lf 1261021641035644936) (lf 9298113868637915480104) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8389107771) (lf 9127690248) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 14093533252) (lf 7047258181) (lf 7047258181)) (lf 3408207)) (node (node (lf 1564827) (lf 1008926169741606984) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 101164465553420) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317522370664) (lf 127555697705028) (lf 202317522370664) (lf 202317522370664)) (lf 10939334680))) (node (node (node (lf 40134926016521) (lf 1008885487811231760) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431499) (lf 860280998322323492) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995510293) (lf 9003056024455457079316) (lf 51132995510293) (lf 51132995510293)) (lf 16846315707)) (node (node (lf 79724190736521) (lf 7895981168451274506268) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852040213) (lf 134148203995204) (lf 7852040213) (lf 7852040213)) (node (lf 123709890977949) (lf 120957419880486) (lf 123709890977949) (lf 123709890977949)) (lf 3244315)) (node (node (lf 12550627467) (lf 927836086473392172) (lf 12550627467) (lf 12550627467)) (node (lf 138551150084252) (lf 8117414143935113560072) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040927463) (lf 15570108496) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 15100813469) (lf 8265123246295321624660) (lf 15100813469) (lf 15100813469)) (node (lf 7315628113) (lf 8117477196528920117260) (lf 7315628113) (lf 7315628113)) (node (lf 16846315699) (lf 1098999267706437724) (lf 16846315699) (lf 16846315699)) (lf 837764099630121004))) (node (node (node (lf 10403029131) (lf 783712100156669976) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 105015709876266) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248573974) (lf 11006509092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304224719037)) (node (node (lf 14161207443) (lf 7822347314543632957468) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1044956066809110620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 127554758180906) (lf 778331) (lf 778331)) (lf 3326247)) (node (node (lf 121506572230797) (lf 954858784151896110) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704851525) (lf 1098953083654373384) (lf 5704851525) (lf 5704851525)) (node (lf 136904835899561) (lf 990893085037396018) (lf 136904835899561) (lf 136904835899561)) (lf 3277173)) (node (node (lf 1026915284316102818) (lf 860280996443275272) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 999912930287337614) (lf 6936741465019331723284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982863588) (lf 990895278289190972) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1008906383028650038))))) (node (node (node (node (node (lf 1138821) (lf 117658683621448) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 891817738707189768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 108861583835156) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 8560280145480326545468) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 981870486713761816) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 12819251250) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804116164807) (lf 828760198977306660) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 8265096193911231774748) (lf 1220629) (lf 1220629)) (node (lf 12416630952) (lf 134153237332076) (lf 12416630952) (lf 12416630952)) (node (lf 1827031) (lf 103366038880306) (lf 1827031) (lf 1827031)) (lf 3359023)) (node (node (lf 121506840682637) (lf 8265096203806836424750) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 666609715228344332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093864) (lf 9002857882564526833714) (lf 136355080093864) (lf 136355080093864)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1008885487810838544) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 105012756250636) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416017) (lf 101165002522644) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161204) (lf 990907372917112900) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6346382602072256233604) (lf 113254932742168) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 16376127604) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139083) (lf 8117414159328276348964) (lf 138003542139083) (lf 138003542139083)) (lf 2056383)) (node (node (lf 5838675991) (lf 954855485617012776) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 91268592222216) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 12617023548) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 221199) (lf 1008919572671742024) (lf 221199) (lf 221199)) (node (lf 57729796874309) (lf 6936741460621285212172) (lf 57729796874309) (lf 57729796874309)) (node (lf 909359) (lf 103366441697340) (lf 909359) (lf 909359)) (lf 774708755769425936))) (node (node (node (lf 11208351879) (lf 774698305577123856) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 860290892853379092) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929188018558074372242) (lf 909808495837659156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712016057) (lf 1098989367538319434) (lf 16712016057) (lf 16712016057))) (node (node (lf 11745222791) (lf 6715371533333206204444) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 108864469516356) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 990882085223497764) (lf 68725718605853) (lf 68725718605853)) (lf 3350935)) (node (node (lf 6107144219) (lf 8265123222106065813544) (lf 6107144219) (lf 6107144219)) (node (lf 1024061) (lf 8560090965708674318344) (lf 1024061) (lf 1024061)) (node (lf 7852564549) (lf 13288210502) (lf 7852564549) (lf 7852564549)) (lf 3277139)) (node (node (lf 2214830105) (lf 7896161339924160348238) (lf 2214830105) (lf 2214830105)) (node (lf 7315529803) (lf 846753700323491852) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 1098987173078532166) (lf 7852679251) (lf 7852679251)) (lf 837759151358033948))) (node (node (node (lf 92918464454789) (lf 8043735258429244735504) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 891817740586237988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 747687703466000420) (lf 14295916693) (lf 14295916693)) (lf 2072701)) (node (node (lf 87970662170760) (lf 7822239228152575868956) (lf 87970662170760) (lf 87970662170760)) (node (lf 65424633258023) (lf 945866978798223434) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890928797) (lf 801732000385220646) (lf 123709890928797) (lf 123709890928797)) (lf 3522845)) (node (node (lf 51129237020685) (lf 1135001672419442732) (lf 51129237020685) (lf 51129237020685)) (node (lf 2621500) (lf 945830694041976840) (lf 2621500) (lf 2621500)) (node (lf 16040911015) (lf 134154512400466) (lf 16040911015) (lf 16040911015)) (lf 3342691)) (node (node (lf 417827) (lf 9298167937122211463254) (lf 417827) (lf 417827)) (node (lf 7315431437) (lf 9002956940865608237068) (lf 7315431437) (lf 7315431437)) (node (lf 8121131093) (lf 945859281344299068) (lf 8121131093) (lf 8121131093)) (lf 1008900885470511148)))) (node (node (node (node (lf 1204359) (lf 138546787188803) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 1044909887320743944) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465225) (lf 120956211920916) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 1098981670956924988) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 954855485616750616) (lf 15944059559947) (lf 15944059559947)) (node (lf 103365704237220) (lf 12617244732) (lf 103365704237220) (lf 103365704237220)) (node (lf 16711950551) (lf 8560090981101837107236) (lf 16711950551) (lf 16711950551)) (lf 1007735)) (node (node (lf 5704491029) (lf 8265123215508996046876) (lf 5704491029) (lf 5704491029)) (node (lf 136351858475176) (lf 828743704423596040) (lf 136351858475176) (lf 136351858475176)) (node (lf 12986944728738600452128) (lf 11946262578) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424567)) (node (node (lf 121508719730829) (lf 963870381587365942) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 666609717912698892) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 1098976173398458418) (lf 7181262891) (lf 7181262891)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 7895909104260166680592) (lf 11074084997) (lf 11074084997)) (node (lf 1333122667058069512) (lf 909804096918732812) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 102158438020456222141603906) (lf 846758098370002964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130805) (lf 120953527566404) (lf 16712130805) (lf 16712130805))) (node (node (lf 774704907278172292) (lf 123151745351704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260774) (lf 105015306715186) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 90165322743844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958079)) (node (node (lf 12282159239) (lf 1116985074618269736) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 12349145096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 120958896275516) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 10551960966120767406094) (lf 1008922871206674504) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12101532530700077023300) (lf 9395798028) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911055) (lf 103366441926716) (lf 16040911055) (lf 16040911055)) (lf 927831143100301328))) (node (node (node (lf 13356032135) (lf 8264916043329066860560) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 945837291984273428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132995625029) (lf 1098959680724140052) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 1099005860212703312) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 8043537106642709839900) (lf 1187857) (lf 1187857)) (node (lf 7852236851) (lf 115455096930372) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057693) (lf 1098968476817391652) (lf 68725987057693) (lf 68725987057693)) (lf 3375377)) (node (node (lf 85232590957988797898440714) (lf 9298167911833444024360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399599773) (lf 101164197216264) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638241445) (lf 134153707094086) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 2214797329) (lf 8265105228598277226574) (lf 2214797329) (lf 2214797329)) (node (lf 5033730061) (lf 909804095509397516) (lf 5033730061) (lf 5033730061)) (node (lf 16577896691) (lf 120958627840080) (lf 16577896691) (lf 16577896691)) (lf 837761900606865448))) (node (node (node (lf 92368641532038) (lf 9150548910053085855760) (lf 92368641532038) (lf 92368641532038)) (node (lf 33538124898341) (lf 990896932388569124) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443482325) (lf 8117333094534983532580) (lf 16443482325) (lf 16443482325)) (lf 14020088513050675216444)) (node (node (lf 5570256915) (lf 9297996768450533867548) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 111057922941002) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 97867943788586) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178789)) (node (node (lf 85837127663781805736280084) (lf 8265096202707324796972) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 891787498379329544) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 15570141288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 1466531) (lf 105012756471820) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 6567779561946705330196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 1098981670956597308) (lf 136905641320661) (lf 136905641320661)) (lf 954858789453594670)))) (node (node (node (node (lf 1335443) (lf 1008926174237950042) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 860268902083624972) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465169) (lf 828760197903564820) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 111056043720772) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020136461) (lf 1134999473395925016) (lf 3020136461) (lf 3020136461)) (node (lf 103365704188044) (lf 778320) (lf 103365704188044) (lf 103365704188044)) (node (lf 16644751572) (lf 101166076264484) (lf 16644751572) (lf 16644751572)) (lf 974943)) (node (node (lf 954848892909928580) (lf 7822194198753371848744) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 8559955857719852957704) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 13289062470) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 1008908577555415098) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 828752500785184780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 1098976173398556722) (lf 16846250155) (lf 16846250155)) (lf 3539325))) (node (node (node (lf 1105927) (lf 756683907067609104) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 1044912086343999500) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211795902611) (lf 909808493555908628) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303956283625) (lf 134148204101700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301739535) (lf 963883575726948376) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 12819300432) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1098968476817063972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018081)) (node (node (lf 18143619751945) (lf 8043735271623384268840) (lf 18143619751945) (lf 18143619751945)) (node (lf 499771) (lf 9127460872) (lf 499771) (lf 499771)) (node (lf 1876069) (lf 13288128580) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 1564833) (lf 1008923970718318664) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 9396125708) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976937) (lf 12348686404) (lf 7449976937) (lf 7449976937)) (lf 94568939094040))) (node (node (node (lf 13745036271621) (lf 954842291477479440) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082665643) (lf 105013293449236) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734814781461) (lf 990873289130475540) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 9003056064037875679324) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512728588) (lf 6862963500321660567580) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 4093943829) (lf 12818677828) (lf 4093943829) (lf 4093943829)) (node (lf 8389369885) (lf 11140628518) (lf 8389369885) (lf 8389369885)) (lf 3375385)) (node (node (lf 14698127515) (lf 8264961094718503436332) (lf 14698127515) (lf 14698127515)) (node (lf 103916332482716) (lf 846751501300236296) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047274567) (lf 134153975529546) (lf 7047274567) (lf 7047274567)) (lf 3440993)) (node (node (lf 6509830161) (lf 9150566958536455831630) (lf 6509830161) (lf 6509830161)) (node (lf 6241787973) (lf 76973062258700) (lf 6241787973) (lf 6241787973)) (node (lf 16577880275) (lf 990907379091210322) (lf 16577880275) (lf 16577880275)) (lf 1134999476013858856))) (node (node (node (lf 2885902347) (lf 9298167898639304491024) (lf 2885902347) (lf 2885902347)) (node (lf 59927477723179) (lf 1098983323445657636) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098999269653364884) (lf 11006410788) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139105067245757)) (node (node (lf 12013707411) (lf 1008892084880998428) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 115461539594322) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 108863060230186) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3162407)) (node (node (lf 86322065875085) (lf 9150593961442522431532) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 909801898767892488) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 101167015690290) (lf 7047028777) (lf 7047028777)) (lf 3506545)) (node (node (lf 95119098552453) (lf 127556167467103) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405532717199) (lf 8560027921910960783380) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205973) (lf 909830484191166524) (lf 136905641205973) (lf 136905641205973)) (lf 1116988376039227438)))) (node (node (node (node (lf 2483101701) (lf 774698303697911824) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 12818939916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 794705) (lf 8560090972305744085012) (lf 794705) (lf 794705)) (node (lf 16577781943) (lf 120952453726276) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720901) (lf 1008900880973791256) (lf 86321394720901) (lf 86321394720901)) (node (lf 1360147563759878182) (lf 15570821224) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 67626072694811) (lf 1098979475154960420) (lf 67626072694811) (lf 67626072694811)) (lf 2105583)) (node (node (lf 116558702747780) (lf 8043564134837543878696) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104750433446215706) (lf 738665110243147784) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 14765457500) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 270359) (lf 9298113878533520130106) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 738667311950757900) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389500973) (lf 1098976173398786098) (lf 8389500973) (lf 8389500973)) (lf 3506559))) (node (node (node (lf 9597689991) (lf 8264898028930557345808) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 860280997248581652) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410953375891) (lf 1044916484390289428) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641238713) (lf 9003002008747719229510) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745239183) (lf 1008922871206674456) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 103360468910140) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241869909) (lf 990882084149657636) (lf 6241869909) (lf 6241869909)) (lf 3195139)) (node (node (lf 1261025489527685128) (lf 8043744278822639026216) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4094124061) (lf 134149546344456) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 14764703812) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 1826971) (lf 1117012562409111624) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 909828289194442764) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317522370640) (lf 12348915780) (lf 202317522370640) (lf 202317522370640)) (lf 756694358065217564))) (node (node (node (lf 40134926082057) (lf 1116971880478736400) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649227) (lf 12819136548) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 1098959680724369428) (lf 64327672045589) (lf 64327672045589)) (lf 16846250203)) (node (node (lf 88520417976457) (lf 8264916049926136627228) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387172460931465236) (lf 108864469598278) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 139103053766869) (lf 127554489745446) (lf 139103053766869) (lf 139103053766869)) (lf 3375389)) (node (node (lf 14698111115) (lf 954857684640268332) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 8560136001704948105224) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 884816) (lf 16577798375) (lf 16577798375)) (lf 3539297)) (node (node (lf 15100813457) (lf 9150566961834990714964) (lf 15100813457) (lf 15100813457)) (node (lf 6241787917) (lf 909804097791148044) (lf 6241787917) (lf 6241787917)) (node (lf 16309182643) (lf 134152767570028) (lf 16309182643) (lf 16309182643)) (lf 927836092177694764))) (node (node (node (lf 11476770955) (lf 837755296490422296) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 860290894329774122) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134471) (lf 120957285662756) (lf 14430134471) (lf 14430134471)) (lf 141304224522429)) (node (node (lf 12013756563) (lf 7896134290838605381660) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 120953527591004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 11409391658) (lf 778327) (lf 778327)) (lf 3424553)) (node (node (lf 88521223348365) (lf 1008901980485648430) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 9002956938666584981512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093924) (lf 1098979476094484530) (lf 136355080093924) (lf 136355080093924)) (lf 3309941)) (node (node (lf 1026913085091496068) (lf 12818907144) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1071978770998050958) (lf 97866467393556) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863572) (lf 1044938474622943292) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1135007172595253302))))))
set_option maxRecDepth 524288 in
private def p23354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b32776c1e91dd93bbe0f48eee8a1f075c28740798b1e01e2764c3791d913b2e1bc8eca9d9f177c7674eb986f23ae208cc1e90231390e1bc8e429d530dc47544e8186be3a02745c4e31d150abe1b182ae856b0d8c15a41ff83d207fa0fdc1e903f507f60f481fc84c707b4131426783da099a132c1ed04c912be28284ae87830de41e043bb86f20eea1dcc37907713a1e0f78e8687fb14241fe43fb8a120fea200c50908010bf61b082fc86030d84180430386c20c0a221c37b08850cce1af8332865b0d7c196432b86be0caa10fc1eb043d086e0f5821a844307ac110426983da09a2160c1ef05810b160f782c488970dec225444586f6111210cc1eb04310e661bb83988913141c24442fb86c20bea17fc36105fd0b260f782c8858707bc16142c783de0b1a135c1ed04d50e5e1bb839687270ddc1c9439586ee0e521dec37907790efe1bc83be88930dec22444b78a0a12da259c505096512c628284b0896b141425a4e7f86f239fa28bc5030a2d3c060f68f009e7315447694eab83de3aaa0fac36103e93a6e0f58e9a9e6f039c023821c9e6b1d5c36cc7870db13cce07c811c9e63009c1bf4f2f8a5217f237fc7870dfd1c3e3c3870e9e5b011c0e24f2b8432086c002851d03fd3ca623880709e4f07bc32c865305913c9606380c300310dfe1b7837e8a1b13ec2864165981e34bc0b28bb28d43057435046878cae138c343444786f6111a791c1cb067605140b74e2788b2389a714c46108b238a2373c7250dcd3c8632c832c9e3f0984196451189f6144278ec7570f0b1e1c3c24e538ac61602718cc591c62115c7294f1b8d3a1a8c34144478bbe111a702cc351c0a115c6f74f199a8a305422b8d66888f040c223432f86be0cba381c7170e053c5e34f86889e2b15ac2b386b0933b242419d899c9e270a045ca4f1186f603e42234f0f8cb20cba786c37b088d3c2e2ab803b0af2018c3b6c76d0d971d443654f0986ee15841cb4f0783d6158c10d4f05816a0a8a198c35f06613c0e1af865906613c062cc808b04d13bee0ed80a301c90ace1b182b2840307a42a88200974b2e945d68277176d2fa61578bdd8b6216b429a4bd597ba3bec5ea83cd17d13bee5ee8efb07962f5a77fc3ab0a7a0dfa77ec1e904620bfc1104efb87a22f765ef8bdd07c62f3a77cc03502293bde66b82291a813bd61af85d10baa0cca717c3d3079e38ba03cc1e500f20952779c1e905163bb2396c7510e593bc62a885fc9ddf00cc0fd4eed80660802775c64106213ba63408ee788de17fa772c5270a521992771c51f0a42199270bc56d1c2d3b86087816e87ff140c06083fe9dbf169c05a82a08ee31e4c3ca87709dbb02fc0724edb86960daa287c4fb0852143a346c0a3013a1a3402380189db32ebc1458d269daf3b0435986b09dab077c74440e98b4216744bc40e381d206d40714ed383d200d40ff4ed19da215242a28e369da332d42a08cb69d9f040c22546c98d921ca2766c2ef1c2d3b2e04083ba9d93055c0a983ba9d8f141c747801902a20712383c79b0e0d3b165f6822517f53b0e3aa86e18f2a1b82760c6550ca614d2744c0bf01cd02c62c885b4815b02b400380b0843b07ac10e4e4381020ef270bc1eb1d112f8e6af83cd1aa12f6e5ed8e2317a2385a5edcbdb079e0f345f14bdb9c860f9c5ed4b7596ca2dec1e68b749d7f069c06b4ebd8cae138c3444bd187aa0f345e84ebb8b4e1702732c5090196399275cc081077d392e27183550d15387e70f8e2307ca2f8a70fc3e307d22f425f0cbe11c960f9c70f4eb7817e038a75ac4fb03b23ac42878eb38e421d6e3ae875a9d6307641b64eaf80621d1c00c4ead8ca2053418e4eab8bbe040c162419b8b9e14d43098600833306640d8819a9d53156c01e838a9d4f0894752ce790f2301843a5c6f10d931e4436446d78e961e6c36b4ea3845639e20fac62102660bfa011c02303ca09c42a581f49d4318b431b86b09d3f04fc314878b8db61d743c5411f8cae12ca08cc54f03f901c608f8009023101be038800500dd3a7631986438c861ac274bc3791d2d3a6e2b1823905ea012c10f4e998e8e045274bc59901160ef2740c66106591d1e07a80f303891bde2bc87470ded39962d983fe85630d8c15844038a1216cc201468d82ee05fc04e81c501e63992345c68b0d361a32732c1eb015200640bb817f1cc91cd60f78e808dfb14241ff46c78d8e1bf2398c6fb0ea21cd235ec6bd0e611d1e3c787688e031e3c38046c58d8a1d1a3b5c55707111b06360876a8e671b0439946f98f221be2156c36305593a563c786f69d2707a41004e918eb21b463ba86d09d1f04b409880189d1b04bc09580189d17195c0ab84b29d13013c10f4e8781ee0b12302c06500ce00622ffc6050a4217fa742cba504fe33fa741cb95190609e46344e8181ee17541624e7f82a6055c1df4e7d9cfa37341f38db49cfb0f541e78dbe97972f2c5e683e51c112f2e1f383e3179539ee177830a9cf307840fa4e7783d614a415e82208d431a8434d825d066139d6350869b02aa0cba739cc7505a6341a737ce6f1ce60b3c16c8c869ce7327c1658d7e9ce331cc16c8d249cdf324c6ba82d31b6139b66998e6b8b7234c2734c41b083e10244d34e67808e399602581c49cc708c414b4e618062047272fc28104ee2e9272ec27704fa31a272dc1d906d1) (q (ReplayFast.packedGroup 6 0x410630f83029c8312ec1d884071c8140fe093860908f51a6638a8698a07b152c1bf47558eaa19ca81dcb2f1a4208ac63947598eae1d643c2876f207318a434a85ba9d5f01fc0f68eaea06f01fc05750358c161892761c1cd028e12f4761850ca067049430582eca0632ed413f8c80a05f2eac13f8c72a05b15cc4a84e458266122270cc6090c4d04065ea876b1c320f9c72240fd820203f40e2502b886a1262488c4cb099a12ec488502989961334264890aa04f001c006806c9f13074c7c45025800a0034057502383a240861a38368a03f0d7c0aa81c4a03b137428b501b82aa0cc236ece770db93f6e13385ab1fb540662d980cb0801405e63a8bad04e233ca80ac31f06d63f1638a871a9f773d5c20f841b13811c161a98fba8507094c19c82830e0a1c7c1b54ee182aa3c3a76fc5d50c0116260ea8edf0e0e1c641b644c1828e130477045878b0e14742c44ebf83921b4c3728ebe9d233a4406b471183ae3f12307c1290c1e06bc38882ea8da31b4406b5005a00a056c1605013807208227fcc5b31ff1404615681c10605403e02d813ea00b3aac80282c2a01b165c134500b8212071c0b74ebb839a107c75d50098c9a19c2371c6e302e9401e1698b3ea00b17742595003805a01aa17dc12b05f51cfe39f8758a003054408881929fff0ae47564ffd81ee0b02225c44b08ed3fee79282b29ff3032c1594ff79cca3c047894ff5801e04527f9c15b03893fc634d869f096a3fbe0dd86fc8dcf1b9c3374fed84b20ac27f5c6c10a353fa610582af055a1aa40e083009e27032c7894fe7840615c41264fe59efa0db27f1c74702353eae1af8faa9fc300b43ce80189fbf06ec0734fdd8db21c741b64fdb8b321bf27ecc15709ba065a7ebc1d90ebd3f5607b811a9fa72f8c69d4fd18a3e14b43004fcf8aa207f27e6c1fb03fa001c28f826697932f247004fbf84ba3efa5e4cbc907ce3792367c6cf07dd2cae5bc8b21044e2caa7e5c36b1f9305c47e3c6e50e413f162d280b70da93f0e6af827d18f93ec67d88fc19abe356c1f18d3a842f085c7dfc2bb0031054e0a881530c093ef604f8ec68e9f09440a2874e9f2705440a980188e9f0d047c946dd85f20b12368c6d10db91cf63a7873c9f7705547814fb982a204440ca4f358a223cd40a04fb78d3a1a8c3444fb38d6a3eca7dac0f908ce046a7d9c6590d113ec625c8eb49f5f0ec47d6c5a907dd3eae32e832f0bb317643584fa98b520a827d3c0351d253e9636086f09f473e5c06b4fa18b2e09aa7cfc66106613e7632b84db0d113e6e0a2833b02e13e661a6836a8d9f1b3c06b4f978da21c7c1b64ebb899e142a3a9c7590ede1b443a98707016a169c75d8f05045203627cac6a506613e4e327831e9f2307642884f8f86d619c47c6c7670e353d5e35a8f569f17016c06c4f898a223cd409f4f87855a0acc2d682689f0b069c7b74f838dea1cba250c651076212827c0c6e10e360da27bfc3691efb3c7c09f4f7b9d1a0c027bcc663096d3dde050809b00313dd625b84b5086a13da7a4c5a51e913dce05a8f6e9ee300c40544f6f86d63d3406b42bf8cba0afa7b6c0bd01cd0afe0ac82bf06653dae05f8f6984ae0ac23cbc7790b7d1b8e37186d902751b9e37387969ecf077c06080e69ecb010c10e4ebf9d7e05c27b1c56304393d86093813e9ebf055c25a4e1d88b238727aec56d07313cf679e85be9eb7058433184b49eb3042c0b74f5789d2077428b4f558972145a7a9c1cb06d53d461b58f4f8e421d6c2884f4d8da61c82283c507086a3a2a7a5c0bf05613b0e76181708ebf142c3af872306d13d2605b83ee9e8f15342c24f458ede17027a1c081015d3d061ec8bae8ef31c8c3bc4f3f805e2f8279ec73b0a213c7e36d87208eef1d7c3918e5a8e771d6c3bb46cf8e761b3a789c5b305613c2e2b085849dff0a2c77746c58d8a1caa3aac7670ea93bf62878e9101b13a9e1148c809c5f1c843ad8f3a9c3f1cb437447038e061baa5f4c03517c3153c0ff4bd19a461e7e68a83e717551e7601f804103891d8e0d787628dab035c2df86d50ef11e6e01781fa8f33115460247958206177c1634793811a038a346c0310d191e3e77e821c8f0f0d8c5f44781874a3c2a3bec01f1d4d1dd670f8be08ee70d8c78f476b87aa38ba3aec0211dfd1d4613e8f128e830dc43b54725878e2f4212ac1e504a90e161b8838487170dc41c5420983c60822103c1e3040d10c61ba8430870f0dc41c3438986e20e22217c375085d128627e84a087df14041f747238e4a1c8a36ac7250da906be3ae81ae8dcb1d7437247178eba1d02369c75d0da51b6e3ae86da8deb1c5c37a46cd8e2e1b323a4c7510e911dbe3ba87728e7f1dd439f47058eea1c12386c7870e191d363c3874c8e731e1c39c47678f2a1e4a3a7c7950e9d1c563ca87148ec31e6c3b046c38f361b0a39dc79b0e751c4e3cd87128ecb1dbc3be414f8f02053a376c78f0dd91aee3c786ba8e871e3c3a146998f3a1a623b1c79f0d311d863cc86988a371d8c28d46ed8ec2146a375c7670a351ba63b2851a835f1bb40d746dd8dd606ba361c6e9035d053e36e814e80071b0c00146bf8d7e000a35dc6bb000511ee27f847a88fb13fc23e43f18a020fc2219c3750865142e27d850a9e7707642864f2186be3c8208fc505023d3c5e3528f169e1f0d7c7874ecd8ada) (ReplayFast.packedGroup 6 0x11e42494a0785de0b12500c623092d27ee3108e4484bb09740ae832a8f1b004c05746cf8d9e03ac3c689fb05960b4452349fb94860b5c554478d8d9e03ac3c68a2105a2285a3c6c6cf144603ac3c68a0714111e364fd878d140229441f18a5694471b3c0758aab05a2292250ec0130155286e3618718942b19047744a0b83963f2a504ca4305ba2ac2503c2d305a2296a3c6ca5705a22aba078c0f10f19280616883e3155927ee1af818f0d020d6a3c6c5cd08651dfe32086008e9319042ff47238c4e1ba61b686c78e461e320f3c6c70e5d03ae5038a3f03ce286c83f8a6d14c60d7c1b0836305823ff416180eb002628f429485c50a5a14842ea826b14ee29744fd874906b6063c3748a6f0cd629ca3a4ca7714da298c51e86670dd3115c539858d0e920dbc01181e30efe1ba42f585590c4615fc538474988ae1d24219849d079a3ae453449fb94ee28f416d8a6083cf28fc83f802303c60d7c1b083631412282c55182c10586417400985c50a5a09ac4fd81e714b62bec542836f08ae163455d823d047e28545338b0493f72824520835f06c20b0416185210a5a0d8c009826b0b8a41745518a3f13f6289c77982db157927ee23089fb1de628024fdc36f0046078c5118a1d047a08fc2c689fb14ce28d2500c46106de008c0f182db156629fc11e823f0b1a28045608a678eba156470f4a3f947e151c2a08ad6947f0d7c1b081e70a8641e45834a39801a02aa516c02b210d284600480130151283629085290afd0c3e1b08647061d282e1af836120f1079e15b81e694130d7c1b08ffc940f0d7c1b08ffd14820d7c1b082dd05861754553458f8ba63c32011ca790b1e008a501c189015d1c0e31e857e8d9300841bf86c900c1163e1b083631e0e08e4544402394f2008c5018a0680f3163c3818078940f07ac1b083631e55280e1188a8893fb0d7c1b0836304ca42241314023804627f429f853d14c527f6569854b14e1008e0118a788ed3049c70c86f58f1604ea375c4a308851b561b083068b6f00ec031459b8a5a17f22aac5d301f211b47864469800a003c08d4023804611a42aa85b708d20b4c543455594c60b4c555402380462a1c234c35f06c20d8c205c2c3058214a4007822083cf0d7c1b08adb20f22aaa011c02303ce2b4a10dc07f04d508660c7828e83cf2c041ec8af08047008c52f81e71406415c11b8ab483cf079c5089057046e2ae20f3c3cd152a42640f3858d13fa415c11b8a7c83cf0f3454a81e70b8a17341b083630816088c10c821b20ae00342938a0b077e128c1f18a0c88174264014908d06c20d8c2348a0713fa282c1ce82731cf21bcc396837f07c60f9c2268a0d081627ea234c36106c6010c110852715360f8c1f38a9d2106287a0f3c3cd00520dbc2aa81e706be146c37587330dea166c1118e7904da09cc2348f0114fa08dc4fe459ba11a0d841b182190436415c01b800d0a4e281c50483bd073a0fac3a04555a11a0d841b185550aae08840218a0688d31a9c1af86af06c20d8c13684690a4e166c110800d04c511a61af836304da09cc1328a7a8047079c846835f06c20d8c01182230456086410d8a6314ce29dc5398037001a149c294855506de0eac1358a5d0b1a0f3453483bd07d61d0439984690a35008e8468023158e2b8c84683d915bd008e01186cf94c616de53983d914d511a62e68a6d06c20d8c1f183e714de286c234840b8946020422483bf001e149c110438b80420f641f383cd0b6d008e1d2803b003e008c56b838b0dde1bcc35e86cb0e82018420b8acc87170d7c73c82d1059609b45248abd06ae09fc0c48a268047007c1d2803b06e2008c3ae87270e5e1af436686f50e82018c0308e79039e102c05b80950b42169436a4023803e0e9401d835f089a0e2c01183d907ce0f342db8e7905a20b2c1368273147e29fc83d8a1c8b6f0e9401d86ef0de61af4365874100c601840e780b70b6e1b3a011c01f074a00ec54187690d7a1d0401186f30d9601842058af280470d7c73c802305a20b2c1368a3914ae41ec56147698aae0e941b087690af2188c1858ab88717155c1b881e706be0d841b18a2d21322bb41e78a3920fa01fc136826b1cf2162c293852d0dde088435e86ed001e0e2c2e684791e1a2bda84cc35f06c6425e2cc808b04d528b61f383cd212e01fc0458a2ca12f0d7c1b1826b0b322a527f5cfeb0af142562c686eca12703b42e384308e971d2c73c46bf8e661afa848c6ef0d7a1d02847c5cd0dd942361b08363211715b40278220a113149c0068220a10f01ac842c00d01510e162ab8384a107128c75c5081808a0e6283fc35f06c2040c2ef82c8a0fb0d7c1b1906ca0f706241ab50798baa0b0a83bc475031601c283ac013023541ce2a68600a0e31904185506f83163982836c07f04c541ae311830aa0d30e942ab906780760e2a788c47f1e21419623f90638ac20e62830c46d20bf03e408d505d86be0d8416182c10a4200240ff505b805e41662a881fea0af0d841b180430431415632787609edf07547b74f839f0639e2829c529072e1102828c1ed03d60aba220c441091117662ee85d8984f309c6ea82dd192d3fb600c8f251fd9413e0ef8516a09b0ac4159825b041e14d27d6c0b91f59412e3049049824e11f2823c1610cc612ca822c0bb017a006218ec1450c9e0c72821c3511e05))) (q (ReplayFast.packedGroup 6 0x26ca0a6c14d0e7a128287ac4b703721222879c10d119543c60938f7ea1df1e143b385e521dd3d9624c8f650935370e6e88dc3073a36da7b2c43513f53cde7b28f36a177154471b4043808601aa851c10b02e53d7e2718f5e880f2124203884e8c4f1bd4313465189fa19427c3c133060536768538f86991f04248514c1f8416091a473c9072176239a5fbcc1f17ee323c66647379b3a330c5fa82d51915018601d90690e6e0182877c66d0d1e189a647c2d505ba323a876c1db1e551b5e36b813ea1d7133c1a68776a1d306e418147838ece1e0a5fbcc1f17ed439e26d84b49c470924105830b049d32be1a2908c96432c8465783ab19812dee7118b7aa1cb132c4b950e383a243860848345158204f286fc0ff038939f6060807d01023cac85f83fc977f39f45e18bbd079a2efa815d02b093537261e68dc8a1bb05840ac84488f23007c55a83a500761e4286dc13f0f16189a86cc1330601435e2388ad2a1ab003c0354e3b86a61a22711ce23073e38ea52ec55b14b942f607f90bca1a70c446de50b18c8e42c2868c1090271067e0ef869f0a2d05ce0b9819d02e905060128e78827b05040cf813ca19f06940b750cd872e031c15650cb893612642318488a193056430250c7831e0d7241cc839218b104c41f4f7f83a23dfa65ec08101552e7e65a8b9f079e32f2861c041091143064468109119142ae11e879a998f05841994cad995a32f465a83cb198d429e06190aa829f1a9434f90a68007053c00150bf809a12141cc50bd86460b1a85dc1d30c16049428887571d771b6438787851d7604ec16a8626a173124c85bc449091142d60f38b00a167090c84450ad800a42b2858c6410aa542be2ce896687df0f541f750ad80fa05ec057507b800e41ea541c36915061c72855c07f055942a609d81a502d942360ec8f508f1342343c44f3b838203823bbc7771e751db63b68060a14f139434146e38212071c37150a5831e02b2554caa90a21428e08688daa14311bc24d509f8c82126a658c60b0c5132b684f8cb107a232b284fc3cd07c632ea84ec0451e11426e6f583d91bfd42660aa832ea12b02fc156508d8ede16ea844c6470b0d421e15385b492b70d1c19b895aa0ff02fc5cec1db01cd2e6e5ce8cad07aa2e6a5cec3e7079a2e72392c72517b60f646f15057a0ae37b283ec07f015541ee006806aa0bb06c40dd80e0a0af2f341e78dfaa0a7076c0c8491b868e246a826c045072d40c601a81fa8d1b076c07042c98a4214741778a23001e0b221b9c1eb0d1901e61b980789fdb41447f6501d97ba4132307c4ff0c1d3cd60e98f34842f07bc10b466b8a8219aa36ec04b0db93ebe8188d6e8e23105c3884f7383aa3dca287c1d70a1d2c0629e8b00894302e47d7414d829a1282722c6211c89404e1a48f52956b007c55a4a2184522882220c61908810c761a0831c9e23119c7884fd983ba40727ccc1cb1f313a2e0ee8fd88ee719843b9475d86de1d72282c5051d153ffe0f781ed1fe70d647e5c35d02aa0cca7d4c3d9169d3e6e25183be823b1d1c08e4f85805a046a7aec55d0abe1ac275dc60b05d538e6122854f04991cfe03f807b05610fc6285873f07e11d562ce87551d7538860ab84b29c2301341ca4b79837206cc0c94b71801e04b48294b6f8aca0e5a5b4c04903892d960ed80bd03892d865b08b6516f20e945b84b6596c22dbc5b283a116d12d867088b609c2708f40374e1196f238445b84b6196de2d82708cb79075a38425b8cb711c412de61d48b789b3b367416882dd1b2d367662782d31839307e7098d9d05ba307a709c2d305a231725bcc3ab073e38e25b8c3ad0746384a5b7cb7116f20e745b74b71874e0e6c5b84f3f84823cfa7a2c5d9058d3cae28480c103893c7e0e8813a9c8b11947224df99e3e0f8c1e68df89e3f37a41e88de293cb13ec27f89e49e3b166404584e3077d39366248cbf05ba3932783c5ab0a693a4628b81b1036a12d435286fc8a1f02d42148e910a1d3ba62cf85be9d9f02dc20b85a507e13a8e04484a9077d39de03f82689c5f1a7c35286829c3314147f94b0783be0392582c1cb1f352c061ce8f3095f717545034af78baa17f2579c551046207fa578c23d00d92bb612b904295c714840ff477f8aa21dfa56fc2ef06112b6e03f82668e6f1b3439b4ad785de0b0a569c18d00e12b360f2853921292b1e1628332958704ec560cf1f06d119ae33585ea957b004c08e477d80721df255dc0f70229081e2ac80390452081a55ac53f1d4510b60ec8e2f06d90e0e21683830d752ace021806c95631754557c0f7058d2ab62a88aab805e3a4a1c4c03d0ab60e22554cf1d0c512a6e1458a7e952b0ccc1ad4a858baa0b1a541c7850c5129fe2a88eec94fb02e47d44a7b806a080239dca7b06d91a6639d85c08ca3194434c8ffe94f73d1438f4a799f1a19ba53bc0f71df129ce1bd8ece94e301141ca4a6f89ae108404981c9069a3e147e54a6d8c12049c1b6871d0db21d343c2813f08fa0e943144a6b8cc605841984a6983d607a41234a67809e3d72531c423082623c2530c2ef1cee0b1252ec03d040d296e2b18a2294af411c259815706b5294632b84ae9493187429a4a478b320efa521c355052d28fe0ab84b6947b126c30a8492946b0b8c1624a278c46126a511c2ef043d28862ac9012942f155c1d285789413) (q (ReplayFast.packedGroup 6 0x2f6a5efc22719a52f6e7ab80ae97af04947be4bcf97b60f261e483d907c20f1c5e74b938b660de45c99138974f0f1c6da43c587ae0f1469c47799d06337c7428271176d08b611686ff0e390a061408778973316441dc43c997320f241ed8e1a97332f5c1e18bde972700545ee4281850209dc13e8b928ef31de45cc8273174d1de613f8778a363107c496406d8016004403651af808a2dba888c1d10b793c661cd83a71be9395626284cd13b923c620d88f097a711645e94c5d9caa115c62e4799a35e1e6478c5087a10e305422d8c04a10f117c22e8d449e6711c488848f1881223c2753c0bf01c116f62de836c9c67164c1494dd98f2e0db2675c567210d337e74182731d091de613c828118d516f63bc85bc999b1e5c1b54ccb9a4234541d58b2e9937017c09f4a6d83a229b2631c1ed03d20a3a614c547199930966128c2d08aa30a2594cc63163a2ca45a84c639996318c1148c9a999708ac1128cea96ef2dd41e183d916ed150e2a1853d1995151629f85450a9638ca5bfcd7308c2304a594c22716512d9e2a4854b1a892c6658c846108ae376258ccdc108b236e258acb6716222c5422a8b1896cf2d9c230845716fd2d9e5b6845916cd2cee244849488d700c42358f32964f337c59d8b271635337e66f8ea718c1337e115822519bd46be78c845908c234f23c6c0090f192c9e1158227164d468e8d18d3b235e2cca8d1d1a3235e0e6c59a51a3a3462cda8d7c3a3075234da8d6ccd3165e089463951ab9abe09cc67c519da33a2cdc6ae83ab1a7546768ce83a7075a2cca8cecb3b075235028aac33b233933b620d841f101133a66748c97044a2d3a633c5ab1d724552595cc671655330661f83a9162d319e66082290456319a660ccc1044a33b28d4d1a916be2d5c1d38b5aa35346a41d683ab1bc946a66f583a91bfd44de1539136a34f0fcc058514f83de453a8bbc5df22ed46962a18ed0a3470e7c6a34d179a2a345c1cf8b2ea33f31f413f8bb084df09bc8cf4cfd990233f41398d6e9e9f0f1c1ec8d389cbb33d41398c769a9b39747a78d410736353272ecd3b1a8e0e746ae426f9cba33fc1378c82a34333cc13c8d329cbf09d472f8cfea33f33cc699827318e946760a28a0aa337370c1d383a11b651b1e363836ca33303f4222519780160054057519583b207444574b0591ee2c144cb519383a2072c4404c5198a2115461e47998f3230327a7c3a1074e34da758cf4f1d61464612c809b0521463e24d84370931463612b8351051d4576046828ca1bf1a940ac90df06653af61448edc97ab0d5475e46ad8d5e1ab42c9826b22ba020c0e2476b89be1a0a080cbd502021dac1f483e51c35462e2f290230d8f1b1c315518980d609228c3c1ed03d20a32104c79513f500f601e82089eb313547ac474f8e261d3a8c2c02b015105d608481748dc31b8438d9022a307093c17a8248a3030e044fd517f85ae313a8bec07f051d35d66118d7505a2324a8a7d0df00313cb635786ad229e3cb41104043849e091c0158042a2f703dc88c5179942244628bbc103089145d626d8682a2e72d541cf8dc09c7b389471e839f16f945c6015806aa2df06c428b516d89ea145a8b5c38f00a142a60e38109215145a60d2913c8e971d2c0315167801600540545085800a42128b2ca11058d43d60cb8471032122ee35286a921e9101620f88af080a22ea86fc6af0d5a03ec86f516381823bea864c15d219145860ef80c101c9457e17f823706054576043914ca2b707bc07f8604a2b31264099830a879f0f3c62051578baa0b128aac0c107f9454e05e8050a2a31a94144832f22993a9600f8ea4a29f012c899514d8b2609aa8a5ce7b049145262a69112a28f076c05180e0a28b15941c94f3b83663cea097c0bd025e01422dac51d0b6935fe1668d7ea28736c461182d51ae9447e352869f223d263e0938125131d23be19b8345068e23ba88dc1b3223536966d28daf079a36828a0c127220944fe0fc8552a21307b40f4829082eb0d148848fc702e914c607b85308b6b147c2da45318a62411289ec1cb068a44ee8848fc702d914c629882c4a2671abc35286ad0d3e44ca89cc591077944360e5910ca20701f403d81c4809301241cb447b80fa440a215c42b08f544de2c98266a26b021c0e251339e2a0882898c55d0ace0932897c177015d44b608788889fbf06c47ef512b82420c0a894c59304c91bd630481270dea18a221cc4e108713aee092860b1d7540460f681eb03de4042260c3450981449e38b8720884b15742c1440d884a1032884c1cb22114496294852d0b6904ee0848345038e04ea891c133092d448608581d1069a135409dc3690e3a1c8436c86e50275447e2f8868491af0d1419b88d6a23b17f4737511b8382039a09cc05302711e262f2859d0f12189288cc0310229445e0f581ef05f944562c98adaa19f1a9434f86848277433c09d51138aba15fa783c5af1e0d444635786ad023910e621c8e20a21f139428b478b8f163c7a886c4d30bc616741a686731f1a0da2882c1d12209442e08685e70c4d44261a28368a20f082c18290d8a20b04241a28ac28f731edc3dc8534a20705f40575101805601b287fc1ed03d6425287ecc8f1136043c43d50fb8ba6180287cc6810bfd21263048628881b21242068846a1ef0d4c342473d8106099a250c9c50bce) (ReplayFast.packedGroup 6 0x126a240c6a907e61222217c01b09fa145423184ed09de10840ed8708822f006c00083b9022e11fc21781c30d5e1002217c1170902000427c81c5010a3e6a08bc01b0002095427e84f9022e11c475c83b90bd611541ed89ad13de0e6c515848507ea071208bc2550036000408b43878a0213f427d89d50916272208bceb9077e02142f583db0a8e13e450c89ef004e07143628485073628aa00dc0011526095427c84a3094e12a41c3854714260edc217848b0a2a144c24784dd0c3227dc57a89a715262bd44fb8379006e13e408b801b1d1e07141fa83f709124754524401b84aa151c549801b005a1b14507c3a9141d27d62a389f513da0ea43624619806e13e41ec89f91f5910be1bc8001070e284c217848d0c31269e52a80270d8a0f6c1cd83a9146e2b845078485157d1866549803709f62b2456e857f222618642b089a6885f09541c384a3085e11541ec8af88bd70f6c518442f870e0f642518af9070e09541ed83d9147610bc27b818f03162b1416d8a58885f10bc3a1877b0b8e151c3338a270bd5284e00083871c860f641ed8a3a870f129c549803709f22b544f983870a26123c7d641178016005c08b4643800e2af21c3c73304aa00dc54984a3070e2b3c22c8a4b13e62b54253800109f213ec1db8ac91426190a564c41b1011190e1bc86191d1e12242b083f30c8615fa509c03123c51cce28084fb0e650e1e1c3897509be13ec20d89c30b3a2b6230cc55f0c3214d24d3cf97219525d627d8745883626ba1c3c4a7152600dc27c8513091e2b544f98fac800325d425183b50a4e00041ec8a93006e140427d83870e67106c4d343878a4e123c2bf8ad480032a4c12a850109fe2c0c57c8ad90a8e115421787450e662b24362800100420e1c509904d15c92b261cd83a915ca427450949758a4e2a4c01b897516062b24246857e959300dc5498b0315b2149c12a8ac909fa13ec4ee84ef07b6118451d818b14b125d62938a93006e2ba44ba848f0afe2a924bac4fd09f613b427783d907c2168421087091452028c4ba4ae989fa13ec2458ae7883626f2564c48f0afd2a961ec8ad4952716e45524a7588fe118c2518f9b0a5a110a526c3a1159128be2308a2f15d22b9c2358a4c94cb00bc5784037806e2a4a29bc3dd15b10e160c4917a806f00dc1c2452387b22bfa1c2c3d907ae2bfa01bc3db14ea095453285250a46147c29b84f923ca2bf422a86c5085e006c01080270e8a1ccc1c283d90786296457289f914262bbc0c580370102390c00c80f3157d2bf625c851f07b20f0c57e51e587b228ea53ac25514ca29d201bc50109fe00dc022838715c91b1622a86c494eb29d422d845507b20f6c1e191e494eb14dc1ed83d707b20f0c53a91e50d8b0dfc362842ea3cb147c57ecaff14762bbc8418af8885f13f427f85c7085d29d60148add0a9e29d256ec3d91605299628f851d14ca2a4c1d483a70736283c570904d217e01148f289f707b60f5c1e18a3715fa2bac56e84a91d7147968b883db146d478e51483e115b12b7606f8f2a957f00ac75c83f5010212a40e280df0151299656e8ad907c20f745148ad114ca062c0c78a4b05b62afa532c54f14ca0b747948a4a9c33062c7944b098102006256ec3a907361494291851f0a3a0f6c1ec83c3147627e45728a1315de390c1fa802b008a42fc75c80810032386406f806a84ab095456e470180f6020437e43858a0213fc1c242a38d7a41a212ac3d916110526380807704aa052435d40b981720a8a894d129212e1bf28f0c5ed0be63c1a8efc3610c2e1ac2176c6070d520bb410182b2948f022c523456d809e15b28eec6150c9128760048a1ca3b7002c00a80aa9ccf399c110456d8ada0e5a4b2c5e512c94036193900ca3b3176416144a1894217a42f289b098af315c62083cb188d474e74b91d30779475e14480ac8baf176c2eb86b0a3ab186435885db0911474e06182b0a3a308fc08c4f0b8c8e3c2a2e7c5d10b9e1ac28e7c63f21f147362a88602a397196419951c99d7219842cc83309d6307642118eb08c27184c3088534a38f0db40d5871d0db2403a06cc1d501b13e5e0e0840081b33e5c06c500f839e403a8e2c6b30d05170634a85c0a387075c2148510973b03045ce51c18b4a1e5a8d9d1b3124d45161c9914522e715a43584fad9eba15fa2d4c3470b51371e8b98dc69333299c15985b322890ad60f582b48e1707541b545a9866e2662151c5a91f5a1c2c15147838f0619b28dfcd3b1ab6117460551bd848a158c2bf51bb86860cdc4ac4c5d98ba38d28dcc343068e259a024c5290091421e8438d3f1ada118460751b788ba34f28dac4171edd2f7e6908bdf18e546ce2b9893aa33734fc6b18457181d443e2ca83b8a20f169420785c0a02b17d438ac4eb0d151c267ab841f10e50c7e7368d2c833b0ce412985a7033a0a840d081a72029067638487070e2a1c6418f819d06d5439e53e8fad0e171c5c38547978f2e0d9a86cc5610b0505ae2ae870282cf059c0b58c029a9735a46a5839d1a7d430e4e1834d11ed3df62bb85c29b87370c8cd8dbd0736371236ec0fb0db933ae2c98cea8a87152c2a1446b831611aa7afc6b5221d3b8632b90e69d0b185c8834b718c322dc221cc65b08713a0e32b8f5e8883188486c412d825a110270dc3531dc10e0e1b8838299bf01148614bdb8056)))) (q (q (ReplayFast.packedGroup 6 0x6c0d484fd091e277c4d688bd0002178434b81a3035a00dc43341a9891e0fcc1bd8000806f0eb486d401b806e006c438408982c2198c1974037806e006c27f84fb1182006c01b89e509fa13ec27f89e300020224486810d076e279c282855513e206a21dbc3470cce13fc01b84fb003600044f2810d0112243427e89e3089a0edc30185d10ba638842ce8a59031a2b121dbc0010a9a0fe456c8a59158a15540c68af9089e2bfa0d4c4ff09f6204c40a84fd13c613e432b91e1076d0226085816309fe13ec409881509fa278c226869309f206a40d1808913ce195c8f0807113e20ede52286310d6102262f08088806f006c01b8fd9076e006c000844d09f2125c317863d09da0ed4840851d0a5216bc301865709b61ac40db8516876f00042f086930352068c27f88f51156042c04486c51376136c4174089869a18ca01bc08900370edc01b80c109fa006a1dac43d141e2b5201bc3b7036a11340008037091e145c1bdc4db0bfd00de1fb83b706f600dc1fd83b506f218740e184f90002173c060800109f6186429a854d09da108442e40378d46121c01b437b8386070427c86b109020fd41bd4481891212ac1fd43f7876e0fdc1bd443d874e0eb450243f38a6e148a1dbc3f3087a00041bd865f0c5e18f41db84f90a6e196c35884a70a450ede1db837909f62b2429b83f90901197e22683f30935196e4f983d913f1120657f84a309023a3c57c8ad908ae0f6c52c803114750fce247844d00020fcc2ff463389aa1b9c7ac43f38c66000421e848f1fb2178434b81a3035a136c2178517209e06c408f847f08020fcc210882b1042189e08586268c6710f4247865b0c66136c28b904f0362047c23f840107e6108442f4633891e18ca32dc48f085e18ce22685fb8bfe00022f1c54d0bf50fce00083f3229213b643283a7149912be2a6857e887b13ec0d681a309fa1a5c20d89bd091e22b488589be87f30f642dc8ad486f70dec57783c315b10dee1e383d915950dde2ce89b284ab056c00c403783760fd425b401b8836108442d400189f6000400d84fd15cd00062f18001003609541bb837b006e13ec3198ac908790dde27f84fb0dfa0fec060847f10da10744db42558dd2178c00d8001006e13ec319865f06ee095437e865b0376206432b84b684ab178c000801b0c66197c25784ed04aa1a941fc8a3f096e06c438446e989da17a412a44af895e12c43528fee8bd705847bc45e380361cca276c01b0002140427f84fb0dd217ac27689cf1396276c21a84df14a113b627685eb0036000401b85e28bd7006c0008a93006e140427e84f909fe13ec4f189d513ba12344de88c313d217ac37e869f0d4a1abc7d68aa08dd3006c12a84fd09f613b437489dd091a17944f445eb89f613f428089d5018221cc02d85ea8dd3006c27682550a0213ec37489cb091a17944ec46e9806e000400d84ed0bc713ec2f186fd07f603041bb865b0c33202420e87b28bc700dc00084ed152613e434f86a50d5e178c2468fad15d62b541e68b028bc7006c4ba443d887a3c1a276c4ff09f613b400dc00109fe1ba400d84910bc61b1430c88168d8b10bc27f841b1375186600d86b70bc63f6437480010a0213fc30c81b1036a145425a86a50dfa22dc89088fe8c331ba427f8619083622aa30cc01b0d6e145c37485e31fb2186427f841b11e9186600d85e304aa1adc7ec800102163ca44d38a4a8bc71ba4044442f8d6a26aa00dc6e90002140427f801b0a26022426d84d9085e271c30c885907fd10be36282550bc610ba362c50109fe27444dc8859083a0ffc437442f84aa140427f89bb13a6107442c83ff0d89006e37484fd09fe006c000842f1fe23a42217c42f0dd322ec37449ab89b645bc77048bb8002095445d89a787ae11541ed83c3145d22ee00088ba8cb70fec37e847f071a06ec32d84b691772b2c1e38ad88cbf22ec1fd465b8cb6197c29a4859952600dc27c86a50d5e3eb45528b028dd32a4c245848f083626c434b81a30dd218a2000c0010a6f0f5c29b40018002148e2918ad0905f113427e84ff092e1adc28b904f03ba20bc4da885911ea0edc04984d314663dc4529482f89fe10741be882f09a62b42438c44d140110be28084ff085d219e24584fd070e277c45e89ad0bd6014c02d8f6710cd2196570839b15a9045e06084008003000427e84ff0c66045c00d463389fe13ec27641178002140427f8117085f106c4d141178002045c25184d9085e0954253851309b6137428a84ff0c660fdc3848817883626aa384c70907b20f845678a2908b2292c0188f328e132b6422a8af88c6713e427f84010386030435886330c321b1420e89bb0bc626e2362c8710bc621ba30cc9ab083a2192217ca9304aa13fc57a8ae115aa11541cd89aa822f000427f84fb022e10bc276c41b136d10be25484a709460004549825509f21454289842f07ea0fcc27690bf210207144f989f5004227b2276c4f90ac215a44fb86b0885f13e41c991450ac227da08bc001011313f427f801b883626d2000c0010036022475c91e28113006c000842f022e02241df442f80360de401b82550a0213f427c84fb036606d40db8515102e275421784810802120c1c6861913ba118422a8a4f030613b230cc4fb0036145427e89bd07522a4c24688c313d217ae34b81a3035a3a7a276c4f11dae) (q (ReplayFast.packedGroup 6 0xfce267831d069e1f0c1aa85e90fde12e4299801707e61fd435a864f09161a1c083844a87e70c741a787c306aa12e40ec84bb0fe6055c00d83f30f51193e248848b0fee1eec3f687f10ae615522f4c4c9097e1fd43f986b50d0d0d3e1a781090f750d3e18e83d3069e1faa1e9c1ef03da0d44790434f868a072c1b487210dca3c8c26687f5068a072c1b487210dca3c8c0a2913d011a058c00b80150a5e002c04983e507a61ea48b083bd022a30da18ec4cf0ff20d3c3e1834d0eaa1c8438c86e50e26193c3f989ed0fd60d6c18e85e9020e0b5436f464f828e131c37087ba8bd30d340e5814502da02348c3434f8ff20d3c3f5864f067a07a42f4866f0e361d9c88481890b3a19b464182dd182519be3fc902103aa1ea405191088bd307a40f685e90cde40822f4c59d069e1fac327833d0e361d9c33686710bca17a43fb87ef0922132c3fa44cf942e133a337c1d50f52028c14644cf8a6614942fe860314161fe41a385e1099e1f0c1a787eb0c9e1d5438d8767099619ba3aad0230f750d3e0f781ed069e25d2267c7f9068e133c3aa4a1794321f0c51483510fd6051450b87bb144e28ae0469108945328643e181ef03da3c843f58145142e07a4146808d0f76289e0e58109227528661aa8c62942f07bc0f683351e420cdc3f54a138146461a507c5fb17bd282e24887f48dbf07bc0f486df195527b60b089ec94130de40608361026618848af8f2b22b601f40724a05801600440354a03908e4252500c2bb066527e62d9913893ef0cbc19589f58b2e2b6a4f9c62f0c721ac24f8c45d08ae375a4f7ca7906cd0f160b383c51aa60f0c69f41679aa2356c1e58d3a82cb059c0b249ed83de07b4331833293d3459c8c349e7896e12c432b84f693cb0d1c1a2890a93c724e446590eb1279277e09986212195208e2108409104527764ee8b57074a37aa4eec39f073a2d7a4edc1d11fba3c7a4ecc5a11999275e2268a0893ab0e946d949d3851240324e8cb4d073a2d424e7c39f075637124e6c61706010de61bc89cd1a7235541ec8be2939b27346a183c31abd27361bc8f4f079a34ea04bc147098a0d2404b49c99bf237ec6f683cb1c11271e0e8836c937f1ad4272904e937314f458085571c3d26de2758476936b076c0518ea6935733c463982731a450ffe2d283fe8dc30d34370900a934f17ac27949a38396051c0b741bf837e1ac217ec61705f925d60aa832a922b08d410f403d8ab600f2486c649120b1a8c34246e98dd21b7a480c1b903660652201c0cb080523fe7e28eac91eb2a143ca80ff023d230e2ed84429183385c7fc48bd97362e7a45dc41b236122e66198ca905ba383a45bc8b705b21b7a45bc8b717f20b3c5f748b7859a0b6c64848999ff22dbc159488b8bae1122439c7790f9521c625d84cd09922412437c5690c2a4202436c4cb099224f21bfc54b06fd219e7c981db038a039404c8e8c90b73fe489c885a8b37147c2cd486587762f3a42dce97055d21662e984488a8715142a18cb50a7232ca424c5ed0be614d21bfc0291f060dfa423cff91d2d20be13382631057165c1974827847a416a3a2c52d0e89207e06080bb0779190e04e8642903345f414b4817850e2b6a36bc1270dae412a40ac0bf0565204e19a8e5f17491d463a88c8304f62eda404c809102620cc02f881e9027017402d888a90132454423805911311e463108f868f1734441688c148e9f1984199474584b61e1a399c3e707c2362a253c595094e0efa384c4a308911ba616982d905ba306236fc6df05a20b5c6c346df986a0b2c61043419e9a03520b8c4d702e21b7c3a7828e82e305141a08170841308240fa46e784c6031489446af8a3e14b4301462984561e422c2c5290a42161221dce97179d0ffe20b8ccc812f025c505415b82b610ec25841a183be02041ff86af0b5e39f206dc1db0329035606a81a101b5170638e871f0f0a1dbc2e086288da3051c2638a0a8d8b02dc8da469985aa321234bc53d07561b22349c263010644d2333c5a7238610a434c44a5894a110a32fcb19184918ce3198beb17b20f645f2465ba2ee27ea09ec13d03a23f72319c63307b60f9c72846339c6e0f8471243a19bd637941d08de08c4f15ec2be85348c3b14ac292857e8c3314f461445fb8a5614942c045f78a4e147c2bf42b583da0ad22aac1270f16212229bcf930321148e00980070229144e31e8f4689fb1d1c7c244f983a20754413416782ce2e140b48bac80eb079403a86ba89db11dc24944ab8062280a243c3690e3a43bc38d448181da11642e38432887b14fc1158ab51f4a285a1f9d1c31d660db21dbc15703ba13740ca43b580623f521c3c0b50da106b62fb85ef0a69068e1b185b10d61006e0ed80a3032d000627f81ad034613f428086970002178400d83b7076a27341c3848f1172275c1f9862712010fce28083b5003613f41db84ff139a123c24583f300010fe62b0839287e73d5c2ff43b587e60edc00d80010a0213fc1fc848f0c7a268c2768a7107690fe61db84db09b217ea12ac4db023d057e0af825487ef00ac58443f58ac215fa1dbc01b0e650dee24585fe8037006c1f941a98d6e1ad42ff401b800211bc00d403791ee0424457401b8036000431c85130935006e27d8037003600041f9846f0e8900de00083f308de00dc00d84ff102d00de1f9800108de) (ReplayFast.packedGroup 6 0xde48a7469986f23efa343c3792191054e1bc81528cd30de4783461986f23fb2302c379208917f61bc901c8acf0de4757453586f22f7210bc379042d14c61bc8fe08a1b0de47bb450786f21e1a1b9c37906e514061bc8ed689f70de4763419b86f2066a27cc3791d81133e1bc8e8c898f0de474744c186f2181200cc379003112961bc853487a71a64638406d83d207ac593822300d90d3e08f835a837f06f40df431d866a22da18cc6570ed505ae2a6816a850701fc14143179ffe005218ac15914010bf62ed84a485d3152c30c42e583b213e215cc1d506d90ad603f89d28003000454b429d86f20a6410c8f248537319c08b417583a205d2141d15122290a060f7853080c30e94030407983ca01e213ac4d31ca9092e2b38f2c840b072c26041c983d207b409cd1ab18f900561e98205002a284c0e482750fce396c390875b03b204e428684c909761f843f28507049509d600a8f570271092e00a81390a66005c28284e302ae3c34345846d01b508160f481ed051e072410283d3049608640f781eb03da1e9c05a85a703aa0dac6798cd5151e1c6418b83190d860b943b081210f5e1f6a125c1ef03da04e4790824b18c61f740e491db069d092e00a81ef03da04e479082751eae092a13ac1ef03da04e4790801504ea3d5c4024275843207bc0f681391e42169c00a81db039214bc0ec8fd7199a12e42d0827501461f7213ac1971cfe0402129c0c10df9092e20f880483930cdc0f781ed02723c8463183430fb905c600881e903d6002c8c440a780d22c9a048c06b0495005600a81ef03da04e479087c7014e02440b8821904a6318c3e0417183de07a40f68d03056a31aa053c1ef03da04e47908015066e1f1a048c0170016045200acc63012207bc0f681391e42005400580a70f4e1e8c13a40a785360054297919722c20ef45e740918572033c00a800b05020a7405382fd012205c43ed81250f6d05c60a282190572072405a80cf002a002c0538093144a05c2140c2b90392033c0f781ed02723c8410c801503d6002c3c889e9014e0c5414082e909fe2a0440182530fc50a0617e80910fc6049c3db4091839208640f481ed01220a0414142fd827207bc0f68f2105f90c5609c81ef03da3c840a282fd869e1f72174c219016a05c2173c6b51f390ae60f781ed02723c8406789e90dc10a7606789e88537318c17381ef03da04e4790821903d60ba43ee87c10fce05140e68315040a335418c829d05360ae417e87da862b07bc0f681391e421b8217ec4fb03de07ac72d87210e3206bc18a876085d307bc0f681391e421b848cb834e85cf07a40f6828f03de07b409c8f2103d21b846818c6b002e002c168811518050ad61688bfc82730f4c09c417194360d9209cc1ef03da318c3f481390e160d3419581550f8104e60b88c630fd20b9c09c85330a4a17f415a8d34827307a40f583050fb61edc0928347056a408c0e8820505d234d438e82d10c7e1b6409c824885cf318c3f48171043207bc0f58a690ae21edc0e8831d05fa1f6c2d3836d1a2616f46698a8b1a0a1c6433482e70ec10c7629981ef03d2149488e42e983d231d215ac1ef03d239ca13dc1ef03d60c1417e420583de341a0b8c1e903da0a3c0b8827b0a661494297852b0fd21f743858a8f06ce1c8438c820503a21ee20b8c27b043207bc0f581ed0fae1f2c3e782b502e21e9466a8a8f19e6341c05a81d50d0e0a7418b87210e3206bc82a812105d2181c18187cc82e3461c04681e901461efc0e58170840b08640f781eb03da33546798d07040a0a7414d83170fb641540d783158c0e44aa15ac7d7067a1f3a13dc2b50fae09ec3ff81ef03da0cac0aa87c9043208140f5834519a90ad61a38219062a0ad41028c630f950c560f781ed0656055413d89ed03d21f6c3fd87c522ba1b4215ac1eb03d227b40f781ed065a192c195815519ca319414787e50f82131c16989ee84f707bc0f581ed065a0cac35190e884eb029c1a74219863a086487f87548433086418e827503de07ac0f690ff20a20ab42d186a503760ccc3d681e903da076413d87a7067233e463e8273199909ee84681e903da0cd414742758432075c7a8827503de07b4685831519f109d618e821903ae3d4426781e903da0cd415a880104ea0a3c3ee427583d207b413a871104ee09f4636427583d207b413a827b18d9086610c831d099e20442d2850103de07ac0f690ff20a20ab43d987550d521a9405981bb20220ccc3fe880503de07ac0f681d51a1633e466d831705cb0c6417282e70ec51eee8e583568f5f181c18147a9816e03623aac219063a133c3d487550f651ea610c831d099e10a420b88108f471eb419d87a28eab104c3d7470b867a1f72370c6e10f820cec3ee46e186720d243e346df8f22125a15ac1ef03da0cac19681bb0d4a0ad21ffc1d507fd1a1e19e870a899f032c2d982b487e707a429281eb0a56160c32382448433149418e90ff03d607b482882ad036a14cc5c9821922ce2f3a10cc69f03d207b428b8bcf0432476a18ec4cf063a1f642d083f303de07a48cb81890cdf304c64182d11a1d193e0ec84e9883e3d42267c31d0fb207a40f6877887e70c743ec83d383d207b4137434f83d207b480b431d899e0c741e987eb069e1f0c1aa83f3066e193c27487770fe9193e0f781e90bd3382c65382d31b09))) (q (q (ReplayFast.packedGroup 6 0xd62330c6610949104e431841310d12a66019907c952f11943bf4a938d664772547c45708c22f9a545cb87172211545c6467f8cfe1ac21e7c3cf188d187e5c38b8f079a2e2230dc61f0c3612920d1c6b30532086431881a30ec52a062ca86b094f31adc28b4a5ba31e041231dc6310c761ac2528c013026919462d28650949b18d432286b0874329341d08b5907362d5a1d0c3a3075237821cec3a11e3237fc1ce8df093bb27745288de094b301fc4fb826294ab1acc3424a53891a299a400c6a30d36192220acb21082a2c7c1d68cb2882b0e9c1d48b2486c7061c0be81c4842f02fc1b1809f02aa386c40082171426131c20a4899808a15b444c46878d4a005401580df00ca1a1c361832e94a337d41d58b58949f36c416e8c228c270d8c15385630c2528e651c8e02949b37c45ad839f1bc9184e2bf86130a0101ae3ce806a890b12141ca4a4b85de422a524c3c3194529163fe82208157219c05546ab81ee00621e9c6ab07a527364e6810d021e206a4e6c825021220b2206c6b309f21a0a203c40d080d25768cf8d5e8a33131c244441581f604d2208c9cd0a320c02206c40d082a2572206c40d082225a2355c2dd0f1509ce63f8cfb04e635aa28cc69d0d461aac4394415882a258a219d02f1a450f0628c858b086612741e04a3fa08e425a51dc37106ea352251cc2dd186128de2ec82c49467103c4814a318b2a0f02517c7951eb629ca515c2d705b23052514c15d02b20062402c8052049289e6a691af233928967e98f4f1aaa0f0c6a14a1b88463e4250ccfcb06591f362b090be8dd31ba43e68bf2942f097c0ae8f950561284e02580470389283e0dd8ec91cfe16ac2004a0b8206177c5034a05850e29fa500c5c7086127ce2a38f308ff300b43fc49ef93de27cc62a845b187527ce2278451188527be6288c5893db021c0e249e9839643424ecc5a1215d12ce1de83bb0b2a12ca3fac0df01ba1fd40e245038d5215a41298396809b140c02647878a061e1a3b5c5030ed51f5e28187d693a7140c4f949cb8a064762445c50311150de62818378922b140c7f149098a063a72349c5030d25068e28181a289fb140c27e48e78a06466245bc5031e8921ce2818fac90cf140c88145d78a06175a2e7c5030b9d21262818e669023140c8ef411d8a060472402c50316c9200e2818f5c8bb3140c2ec48018a06407a2b3c5030acd03f628180fc8a63140c29847ff8a063eaa3cec5030f391ff62818f1486e7140c1b945018a0614023fdc5031d411fe62818e988e8f140c3a346b18a061ac20e2c50303891fde0e5833b1f023c8a102c1cb068a3e0410247f58a0605dc74c47f38a0601341cb47f1885224ca3f7c5290a42160a2adc55b0dd91fae1438adb0a3e3bb2307c28506420b240fe414b8296183a3f1d0b500791f4611c8a5a8f83004c13447bd800a3fd23d5c005043914262b189148a07140c28487aa8f6b158c2c147b18ae615dc46947ab9cd22a623d2c41713951e8647389088de3001451c46c189b6413a2fdc409238114ce2658fd68a4b153c3e0443181da115c218427b8a9a18fc57b417187d2350a053c2dd182d01b655a86ef0de201a674a86c114420b8c3f54011802207a40f5800b02e201a403687a50bf6029a036c06d02e201a40f481eb04f60924029830b002a0cd40f781eb0f221ec487887a084f701a430e406d82e201a4292852b00da15fc534406d83d207ac50787a480d301b42998171002207a40f5800b04f61e940348647164d09ee3238171002a0cd43d0827b0f5604940f481eb0492014c7bf42718f220c2a0b8c7b504e205c23dac27100da0c4429947b39a1635841698c7c84e301b4008800b00d609c2300c1251efd09c610c81e903d61ecc30082710f6a169c12481d50ae21cec21387bc84e300540f7801703d207b40058271190a31c416a8bed022a06240c68b9518fe0fa4641427180b61f44680878b022a046c0c4844d177209c41bf8d448fa3016c16982dd19de2ffc08a811b031211345d4827106fe34223d9c1ef03d21fb2300c1e903d62c9c32387ee8a6707bc0f480919a4a31cc1698d0480db14cc00a8335043207a40f6809100da1e947b987e3011a21ca036c0910a4a14ac2c1806c812302440b8c5250a5615fc0b84091802207a40f5800b0c8218f404845338a6600440f4852503d614ac00587b30fe2180424583990afe01ac5b08b2704921f423f8c01103d207ac295848f0c8218f45028399165229a46a687d08f67108420f87b28fdf07a40f591ac8fdb2c6c8038b2c8fd741ac2bc47e3843202d400a83350fc51fa660a8bff05a62fb23f1ca2b1edd1f860498f6e8fbb1534301404d809a2da23edc0931d7d1f662f2866d1f1a0d9a3ebc53103251666045859904cd1f3e2d289d88f9b32ac16a8c888f97032400c47c9883e32ba3e3c09f20a51f1621481d71df91f0e20b90c48f8308fc769446d8a9a11b42e9863f0c011efe29585630ac2014400c47b98cae1a123d7c07d225d17ae72185ea8f5b167480447a78d521a7c32447a386aa06623c3c56303d6153431b8ea10b9e165c252476b8aca45ca1bcc37910cd1d8e1bc88488eab0de47fd474586f21d12313c3790c4d06b61bc81ac87ef0de41fb415f86f2057a29bc3790a6d1c461bc8fbc8e170de47c9461386f2184a370c3791ef51b461bc91e08d87) (ReplayFast.packedGroup 6 0xefc75184ad19be13b20b0c06f19464404022802b15660584323863d19f505866a6816117be46c45b241619a9a028c3208dcb2362089c04683d7085a23dc734829b22aa05844cb4a0f8622319225bc06f1946037c880879d008a00ac813847b015e283c1e2415f82be12da704c6771005381e2dc8c12954f290455382d5150d373e0c2817b03890bee1b080fb05f5314628e8f2e954b300c69a82d51a0d2a8660582db1ac127be6e78bec81f703ec628461f8b72348a22fcaa113de117c55244e182ae13840c943cf8c3e0f3c1ea83e7186d37fe181815d1509375e2c883b8981b30142278c0c9a9f301c6eb8d4e9bf3455c2ea8b8781fe03ec5c382c29be716441df4bb79802349416a8d0497670b5c6f9417197662ebc0b88d3e97672ecc1f183e5176d2ece6b583e7176537d63bc8321161137ce1688d069be31acc32444f19152042447941ad835a1d8c2784a8198e630041688d048b23164454044a38946421a6f5c5910b2a2932251c4a30f31379e25184449bc319047734dd785ba31e26e7c2db19091fa63f48c809b972e8c63e4dc9957e0c1a6e2cb1f18e936ce2f985008d5b0ff41fd9019036a07043564ce799220b1a5d1cc0b05ba3582531ca6310951fa660882dd1ae10f4e1e987e88e672e8c3998ce69b63133447d4dad8d223e3a6d3d02b023d361e42d8a329b0b022452348c1918240626aad139094e1ac268ec4e303311b9e37387788b07149c28f858294c710a44b74a33948e022484b490b9a6a300c2308d269073298c51988f68fe3345460084571a390cf6475833d121506de0db8190844f089c6a047c390721f0c3f84d539a1635846a4c2d51815089e66b822718ed34e616e8d4480f3172403c4d2b982232041688d0c97d706cc0c847cf88121f3a29bc0150a6d235e1a188d691c70d0c47149fd854a27f23d6c4c30f591d5682887548e8b147c3a245fd958617f2283cac30a0d2b8e01a8ae2953317745f54a17850e2a62061c0c3142d1b0635a86c09a2300a481e4d03882e3d22561d0ff00211ff610187fc829307940a4461d83a22b0a1f9c3f30c3934062bb91068d3307bc34c4cfb980231cc16e8d2493c32784268891299e340a44f0890699df0b5c16c8c2c819b03340e2427f98ee350c13f8bae98cf319c1ec8dc898cf37341e18dd298ab319c62a4ce5980a31dc1688d0899a7351463b82dd1809331e7018de508c230c25f9c5d517e504b60968496996b0b641678c8c87db34a41f68d2c99570f8c6ad4ca9852232441354ae395c62aba552c453154a38b2651cca3176e3d045d84ca39946329e69d83e71abd328e1f083db1a8531966328d1a98cf319c1eb83dd1b7d32461488321052d3226635850c98db08c430d4c6b8932463c4fd46e1a22e1b82633cdd31b6e0f8c6e74c659a460f6468a4c63850a2a5262cc3cd1b95131e6d78da707b2368221bc55f0ac2126c24c84c7091210dc3df4c559bb636ec1ec8dce98a303fc0e24c479546287e1f38a1e987717548e64ac7802605745634c359a420e9c68a48ed868a0cdc47649e189a6135c4f04c2982b21432612c3471f1d308e1608b71058530864e188f721863e6426b8fc702e518962f2862498330a5c11e80e296bb30645ae415b897224440ad9028954338c45508e2713dd30667038ca7087a37ca60acf09213a3db25fec3a31b652e6e5f18b9a87a7041c1e94bf983a2121e1a3848697e7174c0824bef9f62258a5f5c32505852f96509821c96c7026404f801892f30f1c5b144c997ca13244bc4be7864a22da5f2c77712f12f8e1a288d897bb173c8394bad9f6225da5d5c1271fc9238e1a3834511c52d266d68c9304562d225d2c46108b2379a5cfc3d907c22f1a3ddc7bb06b9111e82384470cc51ff601187fc973742344b1497992f2227c4b7912111bd132626490e487db0fb46954b9582be12c25c9c4bb099a233a5c4c4cb17112e461b084cf0032071407f8302971f133426488ca971b251c26288d09713135c4684b8786be07125b7c0150ec61a125b4c0310239277e4ef84988f5707f40fd851d0f5512a604084a907752d967d8892c84fb344c639827d1a452d7e78490ad0fe52d6e846894e890b013424281c496b3287c551827f14bd2d5e3dc84f696a30eac59e4b4d9a622cc41148cd484ef33c469182771a25204e40991a117492ca672e8d42964b0c442194b21952227fc1d58a9e963f300c16e8d3496332c6c1d48c76873f2c6c63c839f18ed2c263a88c75175a09fc6994b039c862892580c2bb06b12bfe29e85391a8509e66788d2304f22eaa57ec02717d92be6138849895d3037c5744af79c4a387461c4af59052016c4644af19082016c4974aef8196266480c461b8c360c0a575c62106152b965728244810f021c1344ae981ba1d1c260454b821a043c43e45478a8e152c8d28cce8cc30ccc32e866095cf38e4779824495cb158c42447af80621eba56dc5f715b52b8656d813895bb0a9c1224a7194e2370a388c0990e2109962cb82648cc7198c6634ad98ade129256ac867015d2b460ac81c501f60cca528c48d00e10c9e0068a5084cb0c9c1324acf8b9e3bc20c9c1db03252b2e3518325060519fe33c867e93fb27f40da873d0a4e2122564cc9f190e0b545f84ac5a03210ea55fc6b310212af63c69118954b11744f74aa193de11847184869864e)) (q (ReplayFast.packedGroup 6 0x1b629f806c8d430aec35048b5916a105c412432d80e20cb2402c8050de10fde84283f6857b133415e4de58c7a37925e5ce9717952dbe34d8b6e97cf0d0c4ad49fd837627f23a2cac30e890aa62c982a88d5707bc355406d845201b221bc52b086d2d7e2b08b5e8c2707ac30942178132085a1bcc36106f11a1e06e86868fb30d1c3ec49b986e226e25b7c6a517cd1c2e3598b6e88271c2c20947a5949e3a1c737470b88521e920cbc70b032d33be0898111003114de0ee8536996f3ec444f4c9f996e338a07fc2c5058603fc78142a985521cf25f8c41f0842213a1b9c20300460dca527ca4f19de327c16d8bf09af740ec72991ac992735ec6494d25806a0472682cd131a4a0b3c6824e9f9a26349416d8c009d3b03ec16042bd89ae0af21fec6fd07fa16bc1cc4e9985ba2c6a4d3c9a706b53a061828249054e44ca5fdc22917f5360e5868c11074a301a0aecf9f1d0206c40dd815d05e601445c846a18d42006265bcbfb05ba318242ec41b10b90afe15f835a8e9f2aec3a74ab5841a360a30cc20d0c311d3e08a835b01ea1d3a1f6c3ed1569288e0048a070a52288a36fc6df061532ce0c081790f39152600490d485d315241748cb70a7632ca192c2f3064a1ac23e5c41f0f953a4606284009d1f115c69d4e8d86be0b0273fc259053939f62ba89b089fb13f40c843f7802228441fb4e7384920c42738c6b5209d2fd643888ee9707032424c4b7d8092422a4cccb7d17ea0e9c1d48b8280933c4c02440c79332031c06583949ccf123c1854b139872312c1d58b12809301242b6851d2199373661c82dd1c4908966428ce3044a2cfa225c48b089527ae0bf8dcc857b13144f5425d857a0972356d0970d5930766968d6105b231f2423c847212d267e4cf82d705963072424c8490491380e2308d3a853b0a741564d83854e1862650ccdb1aba08a459b49e593ca30c470182d51b052176210841f10b9292674b828c89db32842768a489cbf077c75344519a7a35142288d3e88073c4c52384029cbb466c22991b69cab102442a4e5184920c14845440b85de102a629c2cd176631c2438c03122322aec07a832a84eb21c46298274956b31d46988b311a522ad401d90908a0f0bdc18540cd94260bd406640499e2615b428380490559393e1188ecc9c9300d47ea49e593ca307416d8d9693cb0b341678c4e865b2794477832d08bd09c6138849484bb09746fb4e3584160922718c4eb0f452a865508d2c83cf079c5104e2d94ee3be407983028c37166c30d830a9c5306ec0da81909c4f31f46ae822b166d31fe63f8d6904562ce270fce170236133c07b8302837f0bc41798329037e07125facb6d075a38d243bc2cd17e91f2e2108876818b03143e548e9866e23a25bece4f1c4a0eac5be44ed86fe13b46504b8d97262e32276c37f09d91e5e2d387969c3b123c1884e17800e41d2708c82d0676214a650cca11b020b4c6f74e099ffa3a1c2ee901a865307141948d209c0320b41ff88fc9bef133c181444388fe110a461c6571185378e2e089c68a930ba42a4853f1c69366e21088609987003c5114cb589a6134446a427590e209d262ec8a9124e016442b432d94d645dc196832b0bb64372629c4bf09a6243a5ecc65913952f4e20f8fb0970f45dc53587948bd32e1c2f440d581260352398c73100792e1e65a8cc90596366a3facb8705891ba637487f519860b6c5fa45958b2a390a055c17f01552a3e62e8e2918a6115461f4a8b95162a3c5e98bd8878f0f641e38de29bcb11cc83945139c12144a64bccd7007a34da4f6c4f90d09275604189ec93a31ffc64b49cf93aa273c4e84ddb87b6392422b8c4c9b7b390c5d34d87868e253a48dc34312350e361c6849282633ec448c40c9826203225e1cde51bee0f347004b7387362dca44ec89f10f63b0c44e408b8116361a064c0c922d52f067d8884e93ab36f44ea8b4a810b02141df4b5596aa2f041f283e71bb52f065e183e31781383e32c83569b7f066453d868a9797406c535910e978f2f2c5e38ded07d237a262cc5211d25305e16782db182d2ef66df8bbd07c63162705c6a30add37360888177009a00626dfcdbf1bb60f2c6e64db5a11a24626bbc42d127117c62f885f909492ef66dd83d11b692d566df8dbb07d22ef2587cb5505ba2c3a221c5d7088532566bb8c9505a637026dbc03317c1319e33184f2974f319c6df8ba71b6d37562cf89b2872715b41c94d7b86fe36823eec7dd1af515a640184a4872711041c98e110ad20c0264bcf9f09492d3e6e88b4f0456325a3eecdd505a6325a31bc6370c5a14042e787dc9bff167c2e14deb817e1cf2527ca4f1925348607d82c699bf39c46894beb8cd20fea4cdc9070676266a5efc3db1bd92ace238904e947315cc4a64a0f868e0d1447d44b7896e0e6230fc61f1721267e6c182d118611fd616c917e8dd328e4652433d867a0d3419d899e84eb09d448346d58d7a0e22191c2f10646071230fc0131bfe0712276c2d90596363a18ec31d0dd112de772876a895b06e45f5416182c22a2436a816199464404020806f00561fd40b044a98c3e3482113cee30b6a29320b0cca300de037c880879d02c2283c651806f01be1adc28b9101008a037411384a91449089e1fe81170b563a8a0b0cca3096e01bc06f91010f3a283c0b0902718ca209c31a8a251bd6) (ReplayFast.packedGroup 6 0xa24051830b06b62b2c199831503de143215ec6b3219e2f6452a4213883e237c44f821302120f7c8b4861c842704ec44f4211883e22ba026c0e304220e5405181db009a09247ef907f07da0af418286b30426092c38289cb07a50fb61a9840b07a50e5610880a303b60134124907f01ce0e5429d8849211627f4293826f103e2d848dc83ec8a770e54026824905de0c721cacfdf0422076c88d8f2b20fe013412480a3066a063c1ca8e5116c20f4c505845f08ee17ea1cac04d057b31d4124421393ea2952108c04d057a0e541828213042240943c682490d6614ec5228f27063914ee124820f17f50e56109804d072912261a2841b17f90e561248e7b0639084e1098489009a0af410883570cb2293431a824914161acc18283950b6616b42f58dd71449122610982bd04220d5c32c8fdf239601fc0268249226e2932196c07f1fb5084e02682491fbe084418582ef04161eec2cc8a2484230cb40268249057a0844359828f14aa2fec32a820f0cb2086a108c24903d6446c7ef830b1cf60844109850d14b61ad45fd432d809a092415e828906a20cb42058ed51e9616cc7348dca865b01341e942bd89120af4196804d204a1e3429d83050c8a0b141608a370cba3f7c74083308a770cb4026914a89130134124832d1cf60af4322848914961ba45b08a0f1cd622e2244c28f049208341778e8104ae272a15ec35d065a013412482ef1532282c88d8fdf066a023473d86450c6a29343fe853b057a292c8998489001e281c892829b069e12e45b088a31b962ff43bb86e3115d0af61ad809b05123c4c2d689f90bd6269c15e8e691c990cb6026832d063919865ae8b61141d0cb6026832d06ba0d6c7ef8289049207ac10985530cc10cb61ae804d04da3f7c144809b04920c2c1ad86450c6a0c4c33183331be6128c845832d03be12448b6432d819e2d1415e832c8adf0d2447b4565883e258a29dc1df1daa2122277c565234d0afe14482be89471a9415a8f4a877b07ac185821119110e561ab902506ba1964522432d97ee14ec03c404d865a11341de80e3006608c411180cf1fbe01348ce8be3131e036c27591b8809b0cb41de80e3046207a411180a303f20a1c2518fdf089a033c02688ef17c5013653591c906560cc4351869b0d4a2744129856f09de13cc0ef804d09160e52277c47708fe28ba251c0a3050e3f7c821844d0462088c067919d11d22f8a196c3bd01c608c41118fdf09461a2c06d84ef1fbe036c34580cf050e0cb463144a3a2360ef407180330462088c251876d1d26147c4f384ef8446238c277476d811a033c051828709ea29ac4778ed918062f8c2308d3489470ef407180330462088c867881509463a4c28f88171fbe3c0c88d876d13cf0d8c476c81f14491db646b84ef9b1a39b466344a384620ef488d8fdf01c6088c051809b050e410c25181df0d6a136c795868514622892251c4b922363f7c277876d0d3a1acc1858303170e279c251842d11d9128e06784a317c536360678be298c7421c5f143bd98c6038c779851f051600cc88d8fdf1b1a061404c8f2b077a0f126c6c0af01020f12631c0e316af0a2c019818f131f3d0c51248ab98c60d72451c98f115604a445145918b22207a3b6cb5709dd15e63b68578991718f45b2c58520e521267ef884891f308c4777482b991623e45b246938e7a20ac3494d7993b234ca667c659194b1ad434243998ed60e622fdcca50bf5332675a89ae91d30d144744bfb802a154c4f64b23941a41ca51ccc1117f62c3247ccc8b147115d63d888c90aea23e23eed08d135d0e6e1cf87dd1b8e2c8c169839b1af133162da8872997f15cc3154c59a36615dc73e465b8cb607d2572cae5049d0b0e16082c3001231622fdc5fb1341151e2a38ed0985736ec4f88c2a99771a0c707868a997318f42c34ca58b42257a646d08d12dd31be2b989768807031c2014bfd883e23da5f1cb3119aa00e46938b310d2e34c25a3c34317c52d065fe8b47074e2d025fec3ad07523632591cbfd16952b6e1248ff915b50fe653383f9049111d634e86a31f6e11d434246298e4a415a25ec4bd12590d3e823834e8a7714fc29d8539199d01e665c8b23194a155c3148c8d18de332403c8cba9973331472b82d31b3132966c88cb905a638fa645cfb1191517062b985c0937b23dc04b89bc991715d47054a399f6228e256cc59d1261267e3528ad890ef267c6458877194931266fe8c4905ae32fa4b0c9610986259a705c5771381187e1b0861e897b24ac25e88c89bdf16744a74db99a8a0b3c6844cd199a20b3c6714d819bde360416a8c2e9ae300cc0ff4d6d845235c2069c1ab01a52f361eb8d42973f2e7c5e64bdf88761de25b5c6851c1627b24bcc97916d52f365ef8bcc988b0f8c1e68c4485970b2c5ff4d6784163fe26b1cb0d1d322cfa63ace7b07a52ea65c28bb905aa2ea2633c1d103aa20925d9cc03176631d251bce8d146d02ae056803101552ebe15e84b1896612c2227c45b089e359a068cb3301a22eba5c0cb811a892c2e585822917412e0668482d318ed114e2298db8968b319c1ad4b2396462e041698b4497133bd41ad49138062046a488cc7d1a5a0b5c605437386e645e2487cb891ac6235215ec2bd1222244c261890e9493390c52449e199e240a44f04d63899a253a1b9c11106e511566b184551ad9))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7a244c6b113a63f440cd4227891231545d384eb09c619d475c8ecb1fa216ac4e9822715210d061a082b8891305441aa81bd1be2090a21bd143036f305c6bf8c2c82a30d540db8151086e115600a86b30af615f44f6444985d2451a21bc35502a2090e38a81959eae126a0a8c63d141a05440ca8de50f4505460a8819589d62c8a0a8cf57013a02942a6857f141a06dc1aa8c55048610dc6f2890102a2065221bc1b5086d0c8e2f68626836f32e40db41bd8d3a24120dbc1b71c96160c19141b786aa06dc2a78296836f06dc1aa90150b0d06de5218be917c200240db90d9089106de1aa8455037a06da22acb650c5a0d540cc86750cf6005435888031c661d8a224c35508921acc4828355095a34747ab87ef217111261aa84ad1a3a3d5c2c085850abe112459d44518cf619d42e7856882a306ec0a887be889f2024597443b943a0b1a217c6591c750fe662b8c45187a0f4461b43ed8d060fb432a86530c4d0fce228844f08a90fbe123816087db200434142a9a01a0aa435843958446058481d431b8c823b7a0dfc1bf0fe906be290851d1986281a09fceab208e401206cc42701b103be101802303d636ca03bc5c10571015643d88d900aa3ac446f405580aa236c46c837d191e01c4602405591b201541ca8a6d11b9015624888e0800718242d380b5039e049c27f89c70b121c7439087190db21d340d78761027e40fc03b849f01de0c6c02a805700050f7e80786d90e3a0ae21dec12719350e561ca848f11c10e5646c841b0ae6378a06cc1cf00b6471c06c434f9bb21c84369871707de035a199c06502c10c960b080e2802f0584073400b8016005c08d43158ef237d43e082c0857f0afc1ae43138c2a146217bc01513d90ba60b0824318c90a0e7348d1a85032b844ae4227956e0f6455c415b956601c2099d161087503d600f874a81133434596822b18e101e65bf8d42809b0224323804d00f203d4099868b0316038a099c0e3011218d4322804d00f205dc0c580a30062076c74480f5002a0c1488d80e7100a3cac30282810b2203e452c89f7172a04cc1138e9281eb01e4026818901c501e6044804d01c601e41418f2900f2148c01880af00e2446424680f501f212443de815b050e2fd418f415b84da188c14782491d02299c08b8baf0cc101e62918031015e2aec0388491060a0a2c144824916fa01e43598319053639a43d9407996c2148c01880af05160ba4144826d223203e455d808d020e033c1ad874f168a308418990471d72056c03c426796a2350a044c08901c5098e13382630b2e4262141cf290d15084e272868a828f2ee41f38d44825f1ac417b8a44811304bc88d8fdf009a149404480150062051c55e880503b602640c5907f0d562d8c795868b14b227dc07c84b304de256c4e44147809a028c88c8089025e00c455d82390a4a0a3c04587bd00e2446c18583030d3a140c5598c6a825f0224026812f157a062c345809903b61ebc00a8031223641fc07388051e5618143558cef01f21a4c25984b102663a4c28e87f316c2276425090bb1cb20f2c72341338d160924137856d16c225842f4412f809a028c044812f046204cc0188abb15f104ce0388ab306161a74716412f8062028c55d826d04460924147812f04923f7c1858e35050628cc129856d077904be038844d00622aec7ef81df1ece2acc7af856d1d2e1a6c19788ef13ba13b469640c988361592044c04d03122af488c80f301ea1ef41c2830b011208e4199830321ae3c6a044c189223203e4046838501ea2af4145828900e202240838f29069e03243d98bfd227a06940a39105115903264cc841505a62d045a18d950756362a044c1df15663d7c34d8a94809b013432380e3025e01340648239047e04cc044830b1fbe446c402831501822b6c1b1826f0dd2122410943159e12277a044c133025e01342fb80c9047208fc05180a1051e0c2c7ef83151ff2086c0448b830d310c560268133019208fc73486e881133c3c04484f2826701342fb8f67160504be064804d0bee04cc3458239047e3f7c06d878d025e0c2c471831515b6390c4e443158d163f7c06d88e304de132423b849908fe0e52097d11b1fbe17dc50681df1ece413c60a8e430d3a1a6c25a812f089642da099c04d047e032414780a1014617dc11c911b02660c2c18a849b093211dc3c8847f22a61a6218ac68b11de211c4e441339fbe028400a81df1daa413c073821b0d3602f419786a1061504be22584968193038c02680c9047208fc097864707e6126c24c8a0d0bee0c2c0998791217a201418a832506a61e544db432589321e4424d835706420e5423f8324872b277c7b2829b1d9639a409c8b9b195a2dec72683e31b990c561ac835d05762d8a097c1df1ece2d7c32383f30bee0c2c721812f062a125c3c889fb020645dc5b1842f06b90c560ef848b1ebe0d64863835d1eb611dc04f809916c629cc26780fd159602fc39e8a188193013432385f707e608e414490950136028418584cf062a126c24c879101920d443ca832588ee137c191ceb914490326506830b0f2242f4051835b0d720ccc56583250192331218ac3f30c8e0c2c11c8289212a028c0ef8f67062a0d6c35a8e711ebe19e424b88730c4216d433f43159ece077c04d80a1099e0a2411c823f15960c542868605025e0c8c3c883f88667) (q (ReplayFast.packedGroup 6 0x30c198828d02b207dc00c820d053912ae31f9148836b20648c2829681ef008c0f480330c0a03dc06e80bb036a12ac27f804d206207fc28e8597060e176430b861c89ff008c25585510d7112ae05f87eb03d200cc30280f7017612ac2bd8a7a895712ac1458d04895712ac68243619aba155c6a3430f980a0f6460940eb804613b4126409587b23502011ca891522008c27f8c47011a1ca2011c6cf00460c3c2ac8571164227fc1b080eb14be01b45ac80950e5103ae0758a9086c327fc187802304522a442b886cf04060d842bc862306120924075cc47011a197453f80eb154d1b3e398808d0cba03ac3678a41150e0a2c1668a8c861f1cf454f874b0d9e0c3c544474b95220234623430f847e0c3a39ecaa31522197450f4731988e2a422bcc039004214f42ac83ab0af11ca632e86ce8e2311fc2c7405180a2028c53b46fb88de0c6a35cc03503d2190423986930d711be611f908888c711fc23146f79b0a3c02371c033050e40da231c4631bce004c53a46d5a05a24c235fcba51c090a8e5898cc116260eb415146a78182077c00b455b86e2156a34ece691eae23c2332c1450fee0fa489e46618152206405646378cba2ba210bc1db042d165e2f58f36838700542cb40838386020a1afc35f15a1159e32e8566887b1ad421e461b860a058230ac6a716dd03361b080cc8bd3153431b45df844635ea2d4c03113d5002e0058e1e8ad3394412745138cfa144a292c3e71bb5146e0ed8710842f07ac10b4197802a065a258c33518a50e26398838889071d8c8e244758bea471221ec65722e910e6051822706aa306220bc15320b90fee675824c87e7013418343d180fe2f6a063c483018d0e461a3834511a90dce8de824e86c721747d84329817e17f2155c12503a20d1456089e885472c5c1d38b1084a72f3c2d783fb0722094c8b84271989e317c1ec8c4284cf153c2b4401f803e39e43be86ef082e1b5207ac22b0076007c07a8e791d4a10f40e786ef0ed20a8a12ec22302c105de01d86bf20d105760ae84d7099623da0aecdb11385035e8b88a2d007e01041b140c583320152055c473213e01c47ab874880d7285c03580c514f6035c0c581890d1605fc0bb865d015607143328be712ea0bc42f440ab818a19740e080aa80d7031453d8fa70a42035c0c4806b1dde38e40ae865d02ee05fc5098189006225d42f4901b0d560be403d832882bb2abc682406b81ae05fc0bb865d006201aa06bc0ad018b0144111828705161974018808d018a1494118823d02ba09740388fd51226417c0bf84b10e8e02cc138874907e6319c1b687210da6035c5f1834710d5035e21080d684bb18540aec051018a08f411885250446057459e8d6f19c2099c226855915fe350c3ae80698e4e01a4394415d86e6014406282310a4a0a1c145815d04ba19840c58d6907c6350212ec0c50a4a0a1c1b98051047a0a2c12e415d86e60144062823d0a4a0a1c145801102ba0976008830b22f21974018809d13d617a480a82aa82bb08f4118852503f20a1c145865d00620c14330818b013a27ac0ae8b610a362ce459a83e304ba16a20aec4cf19ba0f440ae8df719a211d430d43d18a5a10e41df83d119b1146e32e828b050e198404e803113d60b8c29c844d0a4a078c2ac8a210df61be4396875d0b5205742e285df1476097428d858d19ed1986716847517e916a6145865d006202746fb869d0d5211d45678db884bb0e0414380310a4a0a2c1798a7702ba175412e87150b51057617882f3155e05744cf901a86e70144062823d04621494143828b011a3354598866114ee0dcc1718e0886e734c422683728cc30144062823d05162cc429282311a0e1984185828b1a623354226808d05c60dce51083730df51986292828b1a6201441188cd50ab234cc1438cf30022188c3308d350b9245e4226865d0062062c04e89eb1a5e34a43358371159a1dea330d0770cc1199669986619a5e0f8c693464383161a2a30ac18b0cc112c630a832a86e71cb43ae8ed885572d842d440f38c7a17fa028cf39051635c429080511d0e0c1c682405180a203168bc818b18a90146079837301e60c4430b81610516004432e80311c5a062c0bf809d1f7233bc4f584cf1bee014457180c517960f12079c3110c2e35c4290851f0a3a3ce4143828b002219740188fd500e2244c82f864308d2387c0c5817702fe25d407987470f1e1a2c78982ab0962199452646e1849a2df44ee46b986160c441188e1e8d271a7435186a909111986508906e8cbb38645488a9d07c62a8a2bdca9b0af518b611486f71441189e12c82a70d522b740fb86e08c3b37dc18180a11e7518561af81b10376055469245eb817e005a043ce77010e0642154cd09180a0b546a2408381060aa225dc4bb0986253a2f4c1551c120caa2f1ce2b1c6e116462045d9809a0c422dac04d049d06fe2ec81be8b33005451487fe8b2f28a47814591821243ca2c1cb9f179108b602f81d10aee08b41b6458188c227ca2bdc47300e2028c1494569846a1ed229fc54d0e0514ee29f822b074a00ec07a45238c2e37c228ccd8f1b3e0f646cb45038a9e08fc78544ff847a0582279c23702c113b611e804c89931e544fd8c228967371451589ee893f25944b344518a9a18f423784510bc509c67ab818b0d1619045798473156209c2113cd23044e) (ReplayFast.packedGroup 6 0x5663248496825b1a340268ae681d702fc156825f102a1a940aa81db065e03ec260868d009a2b7404f8e391d25008e19a80eb00460562075d1bb01d60cd4061812d02b30d0c1a38972825b076c05f82171c361a3407d84c081d70d141a1805480270e0410c801301d5008e867881480270cd40ac80bf02be0cf40118ff9102a0ab43a280130d4a16c4867870b033e10040fc85fd035a413409684c0835b2c8c1fd419f86160bec84f40238416067c279830b0c82008a0cfc33502b2057c19e81ad033e397c14b82350936124c1948a92833f06b419a815902be0cf476a849b147a0ca40cf8df0835b0cd40ac815f067a0ba40fb88e9133a15cc20d8dd082bf02fc0ed89b50146105c27e40eb870202fc77d838101d6083412c821902be019c279823303ee02fc8c88019057e0d6c7b48257035a037c86f42bf85d20c7a0fbc2e9017e0ca46f88611227e17f20d6c2570521057e1c080eb04b208640af80e3033f067c05f857d0bfa14b411c820d0416142428681ad0c263c4c5b88ed5092506b603882bf149d067e05f857d0bfa083410585090652189c0cf850d057e0a3a0cfd05d17120a5a0afc2590702057c2da83290e92093a0afc071070203ac105825903f208c40cf832902be1b8c77986e106ee36ba0cfc7a71e960a1c75b415f817e07e42fe85d50ba207dc79d905d17e622ac55a829281d709641c082190872057c05f82ad102a03ac0cf8401060a12ac011419f850e038a0afc0bf055a095c40a85b10d4a1d147fc815f09060d6c0cf8e6919e237f20cfc19f1029057e00984c100ce019405f82ad102a16c435287451ff206b40ef8e9701fa057c27a8ebd0e1506b67fc8e690026130440a85b1209a019c03880bf055a095c3a284931d0a2dc461183130bfa10fc0fc81ad0e6d10e61c080bf055a028c4da81db0432105c27e82850026205403280670d8603847fc85b1209a112413682231d2e150c45e83cf02820b4437787331d2a29745dd8d9307ce362212cc381017e3bec10c8381093601c405f82fb0616096421c81f90bfa14b42df8233055a280c1428da48b7f3d9c72f828b1c86369221cc5ff05f60c2c05f81df0802083405380fb232214342608e5e880302fc40a85d905590bee0ef80bf05f6082c40a80130d5216c420084391c6a12bc026443980ca019c5c8440183f207dc2768edf1bed096605f830b080207e42fe852d0872096414282871b5e0b9c1df8724887302fc0fc85fd141a0c2c2e98f13212a01241198e5f139e0a2c173860a880302fc0ef85d30f260c2c038919108020ac414789f9177a43e4053440184b61764200828905ce3ae46d24401a2c2474c5df438188020e044a985bf11ca10e41a3898a8b7f0d14200c38112a625f420d8d5f114216744c5843911ca01c408485790cca0d444bd43818f160d0c327898712fa22840e8836b0e3e1dbc38e874d0b421f3c20d85bf13061a542d180c10802123c1c0904913091f5e31686570ed51e2e4c4897d0ae622846f1841b12f90386394802d00620382053cac9014e1e2a328c2d10a31029e16980a68c1726344d889a1135a265430586508f471e8c80641af835e2ce23e0c1710f7f3c745e743f380b624b2011c02307e51a4e01186928f67008c876411d804604722dac0230b69035e01180d68f5f008c65947a380462752244c023091113b601184ec88a3008c228404d8046013215ec02305790e660118398837f008c0df412f804604ba3cfc02316d11e760118ae48f27008c74e478f80462f9227ec02309f916a601185a88887008c221478d80462f72289c0230a2512de01184b68bd3008c2f44787804634823bdc0231be503ee01180fa8a37008c28d47778046373a3b6c0231aa91dae0118dd6890b008c242467f804619fa3b4c02315a918ee011863a8eab008c3fc474f80461daa3a5c0230fad1d1e01189d28e7b008c4e547318046222a394c02312291b6e01188e68d9f008c45b46b98046219a2ebc0230bad173e01185ce81fb008c07e4531804614c2358c0230f391976011878e8a03008c28044fb804613ea32dc0230ff518b601186b0838b008c0e2462780460a9c3c340f59b062fb46038c11161a151407a461d839e3e2a07fc0ff1e4118665318c8c869f0e947b040b783aa169405b834f057109c616682cf04e1185e0118908889302fc2244013800e004a2ecc5b319d62b7417482468ba70d440ac43298be617b41944159817e2b0c0ac42fb817e2b0c7f4820b05f6096440a84c10c4d004e0098e7e845318643aa41a5891a196a0b2c109220a438c0d280530f2644f2062cb0902ca03120d7cb3f08b62cca0bfcb3d16720f8c59940eb8492093432080ea80a3088c0b0857b1dee01446b783d9194101462bd8ef7045233840d78b27044605fc51c8f390af640c41148eff00a233445a6417f8af6088c59382290bb205fc2e98ba11dfe0b6c5a645d38af63bdc11485d28bb315ec1118b271dee08a42a88d711616174e1f38ce08b2f174c54b457b96662cf41ec8b36835f0f9c585417f967e35b4671411b846206bc0ff40f7804600c403580f7023601c40bf87468af330cc61883d9185d0cc617480e282b3095c15882ad041a1a940ac8c290661034e02d86db0da6034c80741a98352145a2abc06f233913fe1a88cce853b1674435428d8ab218b20acc01504ae))) (q (ReplayFast.packedGroup 6 0x61e1e9811900a21eac789840717823ec465b896900b21ea20c1c0e706a61e543cc8f57002e002c073833506a60adc3ca8505030607541b287190e2626dc0984183909e211442688ff1cb504c61a98959066a0adc3ca8ead0a0a25b2073d0cf01ce04c471487c1056104c6005813081cf002c07381319dde12ca073cf570016005c0738813096604643d5805117e204c2073cfcd0965002e00b80111eae0d540a88227060e0c443458715037a295432c86550016060c07384b9013a02940be818704360a3c6b8851d0f1e01446fb8d770f2a1e620c1c227060e0d541888a5500161964329868b219e005c0088f5703060274052817d030e133c0e280cb1cd207641578ad713c907660658e69142e1ba20c1c35501cf1efc149400b8cb20d540de87150d1601840c18e17052e0a4c01a8fa10e520a9400540e598ba15ea06dce5d181a466a067c1e903de0f4a05ecfb10fcd005e0ed801701ca02ec06080bd09c6219205ec01702e101860c48642802f005c0f98061144a026440f83bb0b2a44e42fb84e30cb64712030c017017a07cc03083970a4e23b2030c01701ba07647ab80a316c235746a38d3b166e0184028822b1a3623e463e4061804214f401d80cf0d92275c030401783b2028c0f981f70132027c0ed8f57002e039c032863702a613ec06d809903e6076c00b80e703b2028c0fb84c101fa14141dd818f0789036e06d84eb092507de7ab852f03d200545618e43031e3a0c14087e50fce39043ef41f3814607640ed8f570182005c0738053041a07dc3bb852f03d22b0c09082810f6e3e243f341d983b63d5c0ec81f30182005c0738ced03ef08340bd818f00ca030404c809f03b6130427d80fd07fa047c0fb420d80ca030404c809f03b6005431b815309f6036c1fe84e303ef3ae414d8527210107ce7ab8e6883b303940608e68835b377464c82d31af906ae232858e833f15342b0870282cb1194388415fa11a03a20acc2b9224e3b3a0aac1d51f4504b634d8ff2817f06ac30e4023804621444be80d91141021e0228e908047021c00988a103a2271c38e87210db21bfc3c2875b12fa15dc02f8a1b077a08bc4c38985091e04f44c482dd197d004e04b8023017e004c0b09147010e08640aa85b31ece3fe4789820302b204b40af822d135d057e05f8161228e04b412d8eb5097209d432b815f02ca1acc3fe848282cb05943d0415f957e126a0acc0bf0b663da478981611ece451c1928e6511820a245238657157e0c44689841f1335055604b80130046058404381551daa39a20aac0bf228e3b547ef8aed025a2cdc02f89af11d24232096c8bf195e221204bc01302c23b5401180bf002605848a3807109ee33c404b8c0f023b22fc084890681df04740ba409799e210b2043c0230026247404b80871271025e05f8161228e025c465888f03a2107c266875e812f0d1446540238026008c0778097068624e444781d109d1025e00980ef111e074401181df124e04b438d871f0ece1dbc04b893d0696106c2cf8dff1dd2316434886b71eaa19c204bcf571196025c3608936825b3b6c809893d1eae232a08ec08d064903be077811d03b2074445f411d81de008c1b6871f0ede047445f88a9084616847be411d81de04745e989ae823b0db438e86ff0046017c2bb81f3045d03be0098087114225f40e8816106da3d9c38f89830ede3402043c1df0bd5008e00989171136271c0e8871d0e421b643ad895f0aee0ef450d896b12de123c4b880198836378a009c2190702004c00c8023010e03bc08e820f0a7e332a08ec81502d60932077c0bf0c8203bc40a82ad0d5245241248551140a3b7c1858f3b060503be107820d0472427c7b3839716c1021e04390710046021c4c688a9138e1c743c2870f0bc203bc4d890331fce40d2077c0bf1152271c38e870f010e263409282ed12be047440a820f1a4603bc6ea411d92be16c42d687631baa348a043c95f1ace0d0c2fd4023810e359c1058023102a047441382e902a9021e1748087104e13cc7fc8815025a0556513833512be0d2419c875111e6265404c8686825b13cc40a8ff9023b17ec1748a26810f014c08e8343010e263430088a8810f0ba4043411d913625540e88bd7138d021e61a8d1a80470ba45568c1e8033004c1c082190046021c00c811d1ff239a468d8c8d09da257208ec33101c613cc061c4a91a35006600c804d18c9006610c83810026021c00c80bf00ca019c06f811d01863fe440a90a71cd21b0c6a940eb9a92342a061c0df017e0064033811d010e008c279823301860ba439f85b3144e39a43ee40878032008c05f8b071daa0ba404384f3046603ac0d088991b8617ea075c1df0f3e030e26080fb014d021e76a80bf160e20546ce90a70d0e2f6c1ae40198032076c05f80871b3a3b72043c0870032076c05f820d1dba146c1ac8f570925021e00c81db017e03840618815055a16b404340c38032008c0ed80bf04161e4c070907f09e6450a00cc1db017e0554075820f041a056406180e10f8e006407d812d1cea1dcc2cc84a520fe0ba4119855282b303ac10681db017e0d4c0ac868d0132063c2518b6306be03f41308a57077e01345de415983b602fc07080eb046613cc67d412da26e437a075c1db017e205415686a90d3e097c075832101c204b4174806500ce13ec0ac84ed07a5) (q (ReplayFast.packedGroup 6 0x2fc1ef40d1801603342fa8f57002e0b941b6872101a200a42f0817d011a05ec0698e690e463f0c30381311a5905f6584843309322bac098417b801603342fa8f57002e0b941b6872101a200a404385e1011a034c36387230ae2181c098826f04fa01fc2328499061627ec6b3838f04c645c48a540d3938221d406988c4826319f433b862c81a3002c06685f5002e3d5c172808706da1c843ad8bf11f222eb42e08962819b065406880cd008600a400580170d6610bc0988677033205ec182873d016505ee0088655064617cc27c8247049e08548b84131801600a43a340d1808600a4043800b002e004453f85511b7e19f433b8488819b0334055800a819b021c0058a7b0052005c23480112006093c12285630bd212ba021cca30052002c33d86750c5a13ac04380170de2034453f9171049e092431d850680530444014869f0d520332014c00b002e0044014854d0da2444a014c00b0086005c00880290b5e16ac2f88f57213e2f42021c02902f614840be8043031204c20bec0870b6644543828017087504c600b80110016021c53f85af0b5617c47ab813082f7005c008800b010e29fc2d785ab0be23d5c33485d5008606242ea8131a13e2a02021c00b010e29fc78b818b016500a6043800b026229fc00b81310052010a098c13102e100a60bd802902e105ee014813189c61aa434f80e78ed62f3a014c69f0d5200a4066c4e30ed62892014c6a50016005c78b8a9b02f6061401485ad0346033471140299e2e06140bd800b1536005c07382490052092a073c0171e2e05ec0c280cd8d6245c2014c24923061ae40664025804a2bf463b40258052009460240d18cb61e32059cbb309620b2c5f6409d995a0fe416b89c8810f05441aa800b002e089c512809d052e0a3c0528f1d148e3c5c32b8bd50c763a5c00883110616359c84b8a330d420aec73d808704910276512822700160344059809d01ce04460828d5f179a35aa082c1051a760f7469f410587b232aa073c4e309d619ec75c877b0c623f42068c00b144a0d5400b803500d641841498505148d02ce11383550016005c0088297095a38c42a8864106223b7c7e8830b1cc6066c1814061980a30241e68c128017018405980d1031a13ac0058cdf1c923412068c0b301a2063c65140d180163a7a059c0d10166002c67d40d18016005c5e880330197345468f8cbd07963462041c6b307d90186113800b9eae03441aa835301063fdc734800b00c2372a041c01701a20d541a98083001601847ab8dcb17e21b9c734408381a20d4c07387950106063c1aa800b00c2005c7ab89b70f2a117c6e5841314c6334c065906d07ae09ca073c00b01cd020e06880831eae45643bb40d18016018425940698ab201a2005c00b047e08f403080171eae21746b08c0b1a7646746af846107c6356c2758cc88107191c00583050d66018400b80111eae020c1aa913f0e2a433c52a82bd05ee194c32a80d104622dac1c68e6913c903461aa82f7219e1c543458e4b01a2002c00b8011052e0a3c052817d043617f4114820f038204142218b6a8107020c005830500c204441e986b301a2005c7ab873d057a1e5471785ad066a063c4db8799062a1862088c0830d6603440058305002e0444160840b0a920922088c08301cf01841e940838d66020c068c65921ed020e00583050586018400b8f5710ba354a030c06101a21acc041871514aa1ee470b8655030503460418242816701840b8408380c206340b8400b801602cc818806101a2039c0c0818d1c5e04443bc830706222afc35987a305ea020a088c0b301ce063471780d102c2002c8188017026204441838311157e185440487ec826302cc073833502c2002c81880171eae061c48b896f1096396c38c871302621fb402c889a830f02cc0b080e7031a002c0d780171011039e00580b32062018458480171eae2fc460e40d18166002c068903119bd03460598061031a2d52059c0b301a21acc2c340d18016039c06880b3030e06fc341865502320d4c2198e77135506fe00580b3023203440738353031e1de47808bce830f4224059c0d101ce0d4c00580b30d66061c1e9800b01ce0d4c06880b30d66061c67d80e701a202cc34f86b300160d4c0c381bf03b233f47ab840b00a222ec41541d9855e2b7c67d41bf81ce06fc0c2800b06a6034405986b3030e005c7ab906d1cee14b41e98787054a032c02887c31b9506fe07380b301a2002c1a986b3164a061e77f81fb03fa001c28f8269062209e2059c00b016606fc0fd81fd000e147c0c384e30305061e00581bf03f60024073835303fa148416380070a3e09a428e80050166061c7ab8b791e360c0c32e8f131cd21dd20dfc1bf016603447ab88bb12b906fe0c3819d00a102ce7ab801701a2039c0c7818700163bbc1a98185016606761e982ef19f502ce777808d066a014471786830c96195c15a82af07a633ec15b81bf01660d9c38c8713033a249441a84291edd06760ce8ead123d061e0ec80d101ce002c717818f09c6061c1e987790b260c520ecc0e706a6002c39e81d90cf205c477783d281071a8c13280830565076600580e706a61cf4341818f09c60f4c0c3c1fb03fa001c28f8183877e2f3a068c0e706a60cd400580171eae060c1e98eff07a607f428f81fb000e09a45d4879b030e20cc6da83db01a1) (ReplayFast.packedGroup 6 0x3247d880e8802705840338015019e004c30d80e1160e02ec03f40e183be123c07040cf819e005400981df02c2019c18580e722461da2073d16101f6004c2798015019e044c26d830b0d6a125c31080e682271ad465d80cd0dbd03ee00a812c81c302bc1938768819f005417489bf0231005600981df02c20194033800b01f6037400a84e70922145c185869b062e0de200ac0150016004c07d874901ba03840ef816100ca145c067864502690056005801301f61d2406e80e1013242ac0ef8161218e0054079831c81f72c1c00581df02c2019403381bb017603ec27390f502261d2c0f6812a81f702ec005801309e60584032806700fe0c2c36f81ef1faa1814580853680ff458435b8635209e1db45e7401381f604cc0b082e914d2056c07d801303be019403380dd16c6146c1bc80fd00fe21a48638a570a2e291c35b83fd03ed01fe0ad816101ba0ba4534806503be03ec03f80f30a36159c0a98013076e20bc37b84031b4a29c48dc40fb81f6056e009812d86ba238c15f40fb81f6458458380bb025a3a2c432412d81f62c1c05d816105d229a40a9916100260194033812b09ba2192095c1df0a2e064c34d86ab1fe5044e273900081f7004c0b082e914d2077c03280dd0256056c2738b630a2e044c07d812c82b7037400981df05d2058403388e306ba02bc03e81a11af212141ce412b802605841748a6900ca04ac35b813502330d7408c413581ba146c24b412b81ba004c0b082e914d2077c0328067209e431c23d811909ba2d8c28d80fb06562f9c25b839d1af10466471831e802705841748a6903be0194033800b0d6a056c08c83570cb228a409a87bb017e10f465d84e522ee04ac5ed8769002614842a98ac70466110429184968027058417480671d260fbc36e82990fe2004a095c6b5001604640b0806705d229a40328357145204d43dd80bf1976139421e815b22c2060428f8e930ef204aa0c0c3b9179d04d600586b502b60f448b08e97026a0604555851f1bd62c1a0c0c3cf17be43f209ac3d122c23a5c0c0411980161ad40ad81df05ce046452383d1026a06062728100826b002c0c0813521fa0f3a09ac135161217cc555413582c20ba4534806500ce3f446f581350cb228a40e2832f040206fc6fc418180161a1432a8659025604d673b83430c51046600586b502b604645558551042609dc095d0fd18010466137816100ca019c0e1800b0d6a056c08c89bf21f9046646b857881e7130406e80fa814f30ac4f884528097012c0d981c101e603ec17c81351d36029c11a823b0ac606cc0e081b90f3a03ec16285dd0a4215fc30b848f0b660a0a079c5630a7e029c11a8e9b0121029e2b1804b043e0be47b18e9b038207ec05381191b6e03cc0db9143050a3c4c0c382b081e70704053854f01e6012c0fe8f62814f3a6c0fd856301e6012c10f82f91ec6070410480a681e706042b1804b043e0be40958e9b042a2fa448980f3172e32547378ad307ca06b210ac5630096087c17c8e9b042a322c05342158ac6012c10f82f91ec63a6c0e08c8b0a9e04640db9143050a10941584181842a07c42b1804b043e0be474d8181150203ce038800b01e506062b1821503e2012c10f82f91d360604053421583e2158c025821f05f23a6c10a81fb014d08560258f63038208262a681fd9ca615340fe41fb8302158c5f4804b043e0be474d81fa83fb189c2f78017056107ee23980908303158c5f4804b043e0be474d8071001603cc048417982f206040e241f786162d547658bbc822b045471e41f383a614443ab874d20961b643048f61074a2aa20ecc6b3063106fe17c83ee835f02642678776808312ec020894a834b21b44a784d11271068e6e4831083374064356402f805600bc14b41998b3a225a0cbcb8b18720f9c6264195961e2c72087c10d021e220208ac11507522dca089c1db1f7200545b181990226065a0c6c5871add062e7b388f083130134122418784ce33ac14840e180e2076c07040418996251a01fd085008200fa0c2c59110f2043c4474183879a355a0bec3cd18f504567128e1507462db2016c02d20061ebc08a403f807e1dda0bdc0ab1ac105ae58c8c7c819b07bc066851d0a9a17cc2fc8551061639ec18880d105e60bc4032806702d6187c0ef909e82d7019c0f780c10c0a413415d84c9092d0336066867502210336066867b0221031614b80c481a704241a2857881a339ec73940cd817e1bec34440bf8cee19f434080d3019a413c0688811017d034633e8681019a413c0688a9b01a619dc2ea81ef02d60554334853502f611d432084930726082422081a50ffa02c47ad417b8932126c722874f209a0e4c2b68e7282ab17cc2fc849a827f1dec08040cd819a0342069c0d10baa0b14004907906a2080419083530d0204fc39a867d066a0234066904f20e226ac02a889d02123002068c68102e1033600580cd06a202b2066c5d500164592061c34305bd021e151841505ae46a2014c0b502a9005e14c82190a69002e014800b002e3bac0614017801600a4289800b00523bac0b080cd010e005c13e844e819b00a40438fcf001502fe24c8621026100060008386808700043b040298052005c7ab83628053002c06685f5008600a400b8f5705ca021c2f0836d0e421b4c0688a7b14fe066409886070e4627047dd8875118a)))) (q (q (ReplayFast.packedGroup 6 0x1c6c3b3895101da24bc07587d50b3a13443d68ccd0b8624ec4a485a30b4a038474583b7126a210404c85a9022d03b6075833501da24ec0788951112a07442ce84d101e736b466640f181d225347ab88d309a604ec44a40ed866a03b4077c0e9129a3d5c4698f530e421b4c44a80eb137e210457880d481db0cd4074894d01ce139c0ee89510a2e122c34d8943112a049c0e8836b0e361d9c38e874d01d616743d68ccd12921a542158e2081d703a44a6892f084e103c42086a7126903a607488d3039a0db4390875b143624ba074c41f00162544299834712a1039e44a88d312a229bc42084d701dd038606c80df912a15cc44640dda04e14c203bc42700ed033e734811710b903361ac800b06ad01960b0802b144a02041fb80dd00ca037c06780e10eaa0332070c081015e03f4286852f21060442067c0df03de03ca066ca2507ee02040b0802b015e09b4066823710b60ba411180cf0042038407385b919fd039e0738ce107b2335a073c545061e039c68783d91a11039e2ac808103c20504377874301ce35941ba85cd0dda162c1df849d01e2115c6a140e782821bbc2ac81e10b1a0f6469e8375211d03860f88d2a819f0a2451940cd81be0ba404081f114d203cc31b8a8081930e9c0104035806a00c4004800719ce324465485851ace3ff205dc239009a18fc257830b18a2033482040ab9d461dec0428327038901d684382fd0f3101ce09389da80d33bbc53f84ec80cf05840328a6480c7122c4a240558b3a179403187890b761a3c02a40638bca1a5434887830c4901563b8866c80730b445864027833a327a010c021004e04442358ca28043346c60580210222019c0318d60804300e40138073047e165c6ae8d611a761184010400f88fe41940078f0d0a42176c2c284250c2d00e60348039181601547018d6080730154034803918fa346c4888ba3142a46fa034cd1b00d201540558d611a76116c6ad90d7183901a601380351f69015602a8c0b00d23574013846701f201cc69d8021233a31f4713807506fd01a668d807300aa302c013846708da191c6b08069234601c400584a080d3161478840559a36422403981071aba008402a8073166e35746a383a51c4e31f40138ba308ca249a02ac10700aa342c1688c7c80ab009c6ae8073020605940108dca8073009c2cb8d1a804f00e401380c91ac1009e0138c7d0bc200e45d184711f81009e2f08039089a01cc0108d5d004e302c2388110807300e40348c7d00aa2e8a03ac91312b901560348c7d0072358402a82d31a1501561da805480d301a46058d3b1abe03dc1f38bb080d300e401380391ac2356422c80730042357201ccd1b007235640558e8f181500e60348039181501a6034863d0a9a41cc03a85d51a160b3468d8d2d1536473c0b84069820e01cc6ae802100d2346a03acc7d05a2346c18d8d0a80e702f468d8161047a31f45d180698222018e50a891080432cdc0108c0b00c6342c68d80351a761d741d5853d0ae2046c66d805100d1018e0108c0b166e346c0bd8c0b1a761d741d5853d059e34b46af85c90e561d9486b8d5b0cd6188c1888223046201a466d40398156346a010c1070042018c68d4021966e346c69d8075020e1d7439387430d7a0eac2b880211ac200e46a383610076419c3a080bb1ab212042e3807303c6079466d8cf9154208c4307407381da0fac3a18383137201cc1d983c11aa102ee2b88eab14160b8c66d80510fc501d62a886fb0221018e6058d3b166e1d74393874301d601d201cc75d0e5e1b3439387431d2a00842b8836f056e393c0678cdb00a235640f180bb0072081c076848114021a5c35d8063016a073c0a540cf9d56393c1718a2119b501d669d8d6100ea0326237811080eb35842cb8d590aa21dfc18d85c51a1610c423c80c9142a01d2064c6411fa2154418d81e9092a06a4775830b036631b205ecca31c32044205dc1e70eb901d61668d2c804f35646b08d1b004e019e16e8c7c804f03b40338b371a76009c1b791d10a9e08fc2818d712346351c5d8858100761c9c03a8cf905b60a14696407f8a9e0fd2033d0b31a3501566538bb080a701c46008015821e13c2009c013002a16846914013802603247d880150026227c064805321c6015400580e91ba50056009801500fe032405d8cb7019e005403f8013019202f40b0830b00ca019c0298f891e6a0484083810900aa002c0ed837902a60374302819106b20aec52d40cf98de227c6f1897680ff005418580bb09e642ac00982e902c2019c03f80152156004c0b08067019e39a44ae8fc3039203740d78d2c819f076c0b08a09093102ee00a84f300260584111806500ce014c05d8e6904220fac06080e113b2338418580cf05c646540ed83790712282440586d7100d038600580cf802602ec1088bfd038e014c87040bb8026033c5f74015802a02ec067c5a11abd02ee05d80150c3642ac00980531cd2084406781251efe058419a91b9168e08343a840cf883e264205dc01509e642ac00982e90176033c00580e91ade357c1d38d42819f0ba40b0806700ff01fc73480c11ff2033c1d3827f065a2ca2067ccfd065a3eba05dc0152156004c05d800b08323f0c0af8d5e81770584033841900ff257481b8138802b186c00980c900a6357c00a800b00aa01fc4ab82ab113d01fe0648cae802b) (q (ReplayFast.packedGroup 6 0x84404680dd0dc621c406940dd8026008410881d118ca0a3c128829f0542080c0d380dd020622ec4e18051062219640238a54815f02bc0098b9c825b00dc0b6412b82ba05d2093c0131ecd035e00980d680df004c03782410042384c2544121802628b208fc2251ac60b74762411d98ee31ec1e68c82819701c400a857880ef13548514069851601a401990a5019501a600980e3051601a46324043824a183402185cb05d5019e8ce801380260084651806700ee046a033c06718c9046e64183d918ed046684d8e0c822f28540b840058462001208ac48b1375044e6ba8c0105ae0b34643410b8d7e15e206ec0dd0491020e041811c821316cc7b540e18ae615dc07040fd801601c206ec2e9008e0622067c347112d031e05a87c4817719641a88a54814f3604138851905b6306a048ccfb070a0242045c6d10a01020e086912c8097029c6004047808e012c31e858705d2015688d80ba809718f429f855d0a5617dc294845118a9011e084804b0a7e1574295863d0bee14a4228819f008e15742b1852b0bee0ba42c38171015a0154019828f048a020c29585290a9a03745f5819b14663ecc13d40839c86059c210841b1ca901565088e911605011e025853f0aba14ac31e85f70a5211442b1819f0a9a21740b38171015a28440238ff91d2200cc14780fd0116119476f404b8a7e18f40058c50808f39a472181668037006c7658582806b020c28f8035019e00d42a78291054e020c5aa867f018e2b1201ac0350a9e33ea01ac04b010600d42908563155e042c78d82ff0442011c02a410ba1ae020a067c2891e2636f2041c035019e08e40a8808311d2131a067c0350106054406790cf0a3e068c32b88e901d9033e28f80350a9e0a5c147821b019e06f408588c114922e9a085c04b05fd033e01a854f0a420b2408940358a9e46341a885630cb2147c38590cf09fe161c01a80ce8107099c085823901060454105856d0b66012412d86130a4201243d2828902e2031c33f41158106299c085823904ce05448458035022a29440ce411586a207d45068113955e33ea01ac23914ce422c0fa804f0ada099c06c8297051e17dc10d8699006a293a041c10b0476099c1cf811501060b641d0408386a2042c11c823b022a099c1cf81eb02a2020c50681128107020c16e8f291801044e08a839f07360b745578c008217422420d8d1a820f2dd45bb897881df229419d888481db160c75c801a81bf1b4409840dd841e3fe2067c0cf0041036635984551219035603889cd1801000e8a0800281473174051805f00ba2092051c83b00b6223a04bc5511ae101de0518064805b15240164063969e1ed4674405582f21ef2002c11b000a288a020c54b0045006e5e183c71bf60f0c6f6401980c6002c00c801b09a2225c421893100de0df4020401b80360064447883b01b2249a020c05b1665006e00d80410032132c41f81d5117637bc6c383ff199a24cc34885a70fb22484070848d15dd010600d801909220384077859d103a075421087d90d22376200dc0191086225c06c89308033018c25c80190082055c02a894f083e006c5ad4055803201040d280630972132c02a81570035015645d8def0fa6055c0ed80551232028c270900101ba1e5c4da892080ab22ec49688931bde055c02a80e103a2333476d87cf0d2a1c7438f89330db21d343b787b30b8604842468941069e11f202ac92d1bde188c2b9818c8033006402a80770daa134462c40558972018c0ed805514f2038203bc06303b612e453c4055803201542688097111e169c2ce911080ab006449e89310c460df42c390d2803312440708055112e24c436a801880ab018c24880e10972130c02a80df0ae62b645fc40558922038402a918b1121015624880e10916055c00d8077111a106c02a407781da01dc38e871f12521e143b7841b0b3a40e200dc3350036246a03bc60903a215545418107066a0eda031c077121e035403184d710f203be248859d03a2121c070406380ee243c06a88d5112e071c031849101c2182436a8a8302d21bd206ac077196a232c26b893c80ef12e4085807709a6044c5c68939068a224c077883f11763d4c39086d307e60352077c0ef02c23f7c6d3411389721ad4827807709a6044c41d892701261074493888f00b60d02089c0770972134c26281131ebe06c408f84650879044e49b892b107a224402d848b127e43c419a833b1f66248a03bc8c900ee232c25f88cf0216234443c88cb06fa1b040378af50b2201c458840778216234408989bf01c2232403b88288227042c24888d0821712e42668b93171e195c43c81d308ea038420f85110eae1ce43c288c90f62042c0f98cb107c6233446383af086a4602085c0e10f621d62084c63d0a7e31442af855d0261040e26b8f99069a3f2207eca3f148d01b62ac806c81f70b6c5ff40f984e22a9207bc85d004102de20480b681e3078c2ad40ef8bea076201fc333007d025e04b802281db07441b4401f8746007a075c37102ed03a620d8d9a81c303a44a680e11eae234c0e580eb06d61c8437280ef01da24ec25c84db1292268c085889481db03ac074894d01c23d5c46980ed125e03bc49d84d306fa37a2075c0e9129a03847ab834511a503864a88347112a07444a880eb01c2039e2ce80f281c303a44a680e7112a07441b5871f0ede) (ReplayFast.packedGroup 6 0x23a41d583ad15ed00fe076810711d203bc02d8138807b3d5c056803d017601042728f57007e2d5c048404189ca3d5c06e803d091e048473080ad024e1ad402086790732468a020c0bb0d6a433c3678436807b123c01dc67b0cea3d5c093839909ca011c6a680dd1cc200be00a802f1896316c1ec8c3e805f381c01040278842102404d401f8002007c0138033140a002c09381c2805310840604027803e011c000800b02d2049c06e80ad026a00bc8c68027049201e405940279c3a003200fc001003e002c09380dd150a009c014809710320a3c7d0914d04d618ec2938309043a1e42014c027003e002c0938047000200ec01486b502ba206414782491f42453409740298002007c0058135004e00f401d80dd150a02341478a33028200a201fc8e9019500f6237803b004e007c00580dd150a00041478a330282059a01dc00b01ba2a1411887911cce0032014c061025a00a40204027a0e2002c06e8a850f22082c775401f801602b2007c03f02110006000818f0221000609a80ad051600f43378001015a0a2c0908027026a09b401e803b0bc203d400f800f044604ac06f830501460d6c087859b00c9037e0008121015a0a2c007801f007a00ec06f8249044604d4136812b024e0884899851d0a4e14a42b581310c0611341ad806599ca198c1bf83cd1d7231ea01ec0ad0516003c00f81210002092409a80dd024e019406f8078807704d4056828b07a5009e056828b001e003409080010492080c09a812b16fa01242b480a3004e0dec533401f800204848ce40018026003c00680ad0516011c2a38239026a0094090822304da04ac06e8127011a00046418c6917da3214630858d007a418c24580148003011c73c86ef0c8e1d0c506801f180a3514000906320ca11e40a8401f86fe11343cc90870e122892000ce790de61b2c3778e950d7a350c67a8c051a6e335c5998c970b1a0dc401d85b71d5229743be801f0252052409b800081bf04ac78980ad0516003c12480f1026a037c67240f1826a02b4145800f044609b406e8065140e282c57d852d0f32390c669837f02f901e6530840a80cb088c056826d01ba350c641837f00ca01e457d8248814702b4145800f026a028c124819d0d020442051c14b00ca0472009c41b0041003e0098161026a02b4145826d014603c40078545004a39e407b8b61142a334c6b187e91a9e0dfc1c5807881ef028c05680f1001e04d4145801302ae09b450a8cd306fe01e43cc83cd08c6302416e8d56801f058400791a3001e028c05680f1008e04d4145812702d603dc03c416b84da011c5b380251cf21bcc39686ef1d2a3444323830d05c62e043e88c96801f028c056826d01e204d4145802502c2049c0b5804704da2d9c0128e790de61cb40078d1119a5003e226800f0f3105ae0b58b0d023e30120b5c57b008e2d9c73c86ef0e8605ac08f8d4482d7418c23c8047023e41940a8cd3d0f32424a08fc3a9004103c60518161026a02b41458bed02d6430201ecc771906150463c839f0b020b543938c711d2a03c401e85c51469028e056828b014631dc06f8c82814702b414581350026285405140f780420f6469c8c048147049c0b0857b0456028a06fc3d90041028e08f87e90fa20f4a009c0ad05163bac009831121620d6c0a891c50a4e195c75c83c48027004c05683511dd604d40b0828b02560374188864701be3874223844508be028c0bf40df93c231fc84389e2801b003407b40118022037a0b4c00d0cc1022e008808a81ab003406a402d801a00b20b2c00d1169039600680e482bf0034411415d801a06d20adc00d0539055e006855681470034051415380221a4a035c00d00d50546008840c829700341fb4145801a38020a0c00d10b904ee00687ca81d300340744139801a384209ac00d22f104ce0068cbc825b00344e6412b801a475a093c00d2109042600691708207004433440e3801a41ea06ec00d1421034e00885008153003405440ad801a02b2060c00d10ad02be00688608143003441b409f801a208204dc00d10a90266006886280fb00344164077801a214a033c00d107d0156006885e809b003440d4037801a20c2009c00d0622124407b401180220036006806718ca004c02a9088801b00342ce804c801b00dc006802100263d9c04c404d80fa003401080130812013435b84911fb23d9c01088a713424484478404d8026038c03e800d009a1364088404d80fa003402684dd02210136046800d0042004c8c9809b009a01dc454409b89ae1344479407791024434458404d809a0d340c5404d98ca0db438d87670e421b940098f8f0ce61a442f085bd009a15d403b8c5880fb008401b807d0132167420488a7134a0744261864d1849026620489a880fb049c0064037801a004c7b3802108120034010869d137e1b044d08205134900360108e690026038c0468021083e08444e387210dca003405780310142027c2b28bfd0b4205d41eb80371881003604680c10042003403e809b01020264380856507fa2ff42b789bd0d4a12d47ba84b909be00540b940af804208444e387190e0e1c84372841f015e458c06e897f0b4e00845fe821103a2023406940dd8042458c5fe808d02123c4c4cb8b0505120cec1ee8d3281a7034c4cb833b028a04b2069c02117fa084404680d306a204aa069c02117fa))) (q (q (ReplayFast.packedGroup 6 0x15e7ab81211945010e22690fb01b5000e45980af039e2f4c4e18003027a2eac4dd848b00d5000e02b85a7015e0ae438c87071e0a1c74387858900b2073c407880d01d21cec6ec85390ab216340018623051a010c7f54003815e015c5e989c3101e20344e2806500060452032c0af039e0ae438e89c51d76264c02b85a70e321c1c7828203101e203400189bb0f220adc22087850e1a26cc250810d0c560b84061806c80af03a44c0806500ae27145e989c300d2264c09289db021a12444d9406997a6270c74289bb092201a44d940579bc6015c03988fa80af058c05782b90e421b9438e86d91302015c03281cf101a283c88290a91d764504091808f132603ac0ac8d67135101d60258eee80e7008400580e880d704344d94069821a01ca031d19d008e007605e8026800f0034340801109ca136c7ab8a47003a3f4475183bf1e06001c031855105263a4a031c29511ae03b200ec4db148e3d5c34080ad0102007202ac421032d007600e829280a70b7401540498b42010201ac00d00161ad42728cba80670f9c5c240278066009c1e986f9176d009e019803500a61be474f8d17004e01a4133854f00fe01243e684111532185c2778bce80a700cc01a8cd3023e358a01acf3f216633ea019c03319a603243f4403380de4672015c02b1a8a0104319804b006604cc0c14027850a009a015ccfb09660104000814680130024025802b002200c6000809080570584188802b0bbe0e5401a91ac80570c4427280191a3d0026004801706210026025805300aa00ac01880a5001201ac52785f908de018a035c01709be1a2c2328311208e23d408940638282011c6248877010e12f48ab806305de2caa02ac04b001605a2029c4e50d6a005c1738fb700a6001c3bd83111779014e7ab8169009701541458033007a4164143800b024e070c06e806b1ae214841638052807b0154005804b006600f403a84e5078901d61458033009601540fc800b007a02a403d80211cd21bf488f810280ab010402580330042289401e810509ce167409d4053954a03e407d85188097012c023804d804201042dc809480970104145806b0096242c01083d91a8a0b6c602404b8096002c020815b08420082025c033007a2892020c0bd182601046418ca31a460b5c0008d328083328c512811100d600cc5ab8c13007a34cc691800b1bc20b6c6b9403d810202a201bc2dd180100be5a58fa916a5009e19080cc804710842f38054803b0a3c01980a8803710740104017801600443458a55002e048407184a7179d005e00b801b00221a2c0058f29060a0af400e814113c9007600b801b00221a2c0de845500163ca452a86550cb21acc3dc83050426123c28a88c30156010200dc0170022036200bc00d02c2002c2488071091e004474f864714aa467403a80a28023011c008801d0c82093c81d80170bea002c0c28c008023004400d86b30d121acc320801d0bea002c35286570046110c02940238c82006c011804b002f17d407e40118be6009c54d81ff003a006c2f6862f0262004400b8641226202c408040278c5e009c00881310066001c00d91390201009e359801b000e00cc31786890cae04fa00ec01d0c5e006c359802f0fae009c0b3402f803a1d1c32b85f30c5e034c359825301c61dea00ec00b0bea01c43528047003a3534017401d8d661d3c826886f0115006e33a8747003a1a042f685f30bea002c0818071019615e404d803709b6006a01bc00b0bea020a00ec5ed0be601dc00585f500e20074011810d006e040c26d8b99007a009c0cb4037806e002c2f685f300ee040c25c834510723ad405b8902806f17b42f98077020612e4005834510723ad401b401d801600741a2804c803b17b42f980770206007426d815f068a17b42f9801702061aa434084b9001621f44418887029a0ec443f90e70172094410180ff1e0606e43208300803b17b42f98077002e040c2d184b90016188c2028345111221f444181d70a16031c2878667016a0fc43a9801d0f0214e479e40778cea1d1a011c0a70e8e17d400580230c820352011c5f500ee12e42f985ed014e1acc3448335002e008c05a807d08421f8203ec5f30bda040c05386b300ee12e434483350bea002c47e814507d21b1203bc07d017617d42f685f3002e008c081800b03963d4c39087190dca1c1c06f809914fa0944038812d0af205bc79180bf0286472c03b40df80fa02ec2fa85ed0be63d4c390810301263afc0ba816480fb02ec2fa85ed0be6040c005807d11fa05140ea836b0d8a1c8438b83d51a0502ee2fa85ed0be6040c005834500fa02dc47e40a78cb219dc2fa800b014e190468940a7866e0d1447540a382c20392045c5f3011500d62a6803480eb113403a409b884e04b2013c41b004d014e4e78052812f16cc899408d848e01bc12640839f62020a03ccbcf0dd605c2032c8b31262016405740619d723b2c293851f1fa21abc0a9808a80b7300464c82d71b5500fe17386b50d1219541e28fb31d723d5c4748bc6807700ec0008f570242139406e8e61015a136c35a84ff219e329439886cf0caa3ae401f879900b500fe652865509fe3d5c01f837d014d016e06588f3067e265201dc01f007500f601e8641007a00047ab812109ca037473080ad09b61ad405d90cf194a1cc432a8647008300fc0858a8f162a) (ReplayFast.packedGroup 5 0xc007830520e20072007c00f007a2f42000c0010041002e046800a804b003c0258bd08047012c6a083e717690006000811a803f0004640401b800231da00cc00117d900560008b1a801f00046394007990a000600080bd000d00060008008800f00540238007001e07c400c8089045600e200ac0070051004e00a8008800307c40078001049e011c00380130035006600381f107a6011c6954001800202f400381f10165000605e8023142a00040b8400d801a0c1a003c01f0032001c05e802c803f001c02480bd03e2007c0238cde803f003c0178c0105ae368408c83ab03e22d24649810d08ae117429d8da900b636942318da2800f02f4003400d85de002a003c007001a00663208047001e07c4068400d800e011c00781f1049e40ec0044007803e000400c8003801a010400380028033006400781f1032a0ea46134019806e3702007c0bd0062003c01980470c820424022801903e2150c024825d0082009401f8e790de61cb401d8d110006010c0038154807700fc1f18d4a801f00c400781f1007600ca01fc00f180a0b5c693403b8c8200640624033801e300416b8d12806302f4007802d94562c7a009c2dd0ca1003e0078001001e045c009400f801e2f42014c1f107a5004e01680130047000400fc1f10082014c0198cd2802707c460080131a2a0b741f18ddd1a2a0f9c06b8bc480333b9c00390a080170144004c00903a2007c0058019068e002e039801f00120744005802906d61c84018802311a900c600481d10052007c00cc0190842039a014c00b0721008e00c84210fb5007e0b080630141002e00480071176002c00c801f02ea1f240498066803f3ad446840098012007c449842900323ad200fc007019e00240ea88970332006421080f2803702f46004017812e173a001c59d0005005602e805f0011004e64e80371bbd0026009809e800f015c7ab8007092213940b880ad01ba012c0048135002a011c2fc8017010e00fa00bc0ad009600041b9401589ca1ad421e814f08ee175c22540078042004c7ab8071002e0054003843d003602b40258023003e117a011d17707a5007e7ab8015002e01c40098021000e006c01d865e8037008c31940078036007c0038021079200ec5d3401f9eae01c435a851702e206c4056804b18aa095400080610139006e00d8bcf000e05c200dcf5701ba21640d584db003e315200bc0130052008200acf570022005c02c8015015a012c018401580e2005400d841b025a065a00ac071002a015406040599eae01c4008843d091e01640b88bcf0a2a019403c86db0a5a0212032ca8b0a4a00841f085e280b3004406e84450f31)) (q (ReplayFast.packedGroup 2 0xa004c003000a00042c380e1003d0006000800f0df20132002c003000a011c002801d002601bc5b080110c82002a002c0bd001a007402080250df201d40048051000a0aa41f38ba8801b009400e9089003a0f4c00680248027004c0b08014802318e4008864114ce013c2b68a53187647340fa8016803b) (ReplayFast.packedGroup 1 0x3194026800123a2011c003801b009202f43238019004e11844af8035000201240158027093d00060008009000a161c00180230081000e000800501c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23354 : (runProg 6 (evenMask 217) (s23354,get4 s23354 0) p23354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h32 h38 h56 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4482,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z915 u90 90),Z5986,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2028 u104 104),(R (R (R Z7083 u24 24) u28 28) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3015 u90 90),(R (R Z7716 u104 104) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4911 u76 76) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z6307,Z1096,Z1096⟩,⟨(R u108 Z2219 108),(R (R Z7212 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3222⟩,⟨⟨(R u65 Z450 65),Z5167,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z6702 u118 118),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7410 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3517⟩,⟨⟨Z709,(R Z5472 u100 100),Z709,Z709⟩,⟨Z1765,Z6880,Z1765,Z1765⟩,⟨(R Z2695 u120 120),(R Z7578 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4741 u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z6050,Z969,Z969⟩,⟨(R u56 (R u38 Z2046 38) 56),Z7106,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u127 Z3063 127),(R (R Z7751 u98 98) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z285,(R Z4959 u76 76),Z285,Z285⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z6391 u24 24) u88 88),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2319,(R Z7238 u98 98),Z2319,Z2319⟩,(R u127 Z3252 127)⟩,⟨⟨Z512,Z5218,Z512,Z512⟩,⟨Z1478,(R Z6757 u104 104),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R (R (R Z7509 u24 24) u28 28) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618⟩,⟨⟨(R u15 Z728 15),(R Z5761 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1824,(R (R Z6918 u24 24) u88 88),Z1824,Z1824⟩,⟨(R u56 (R u38 Z2769 38) 56),(R (R Z7633 u28 28) u98 98),(R u56 (R u38 Z2769 38) 56),(R u56 (R u38 Z2769 38) 56)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4782,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1012,(R (R Z6114 u24 24) u88 88),Z1012,Z1012⟩,⟨Z2125,(R (R Z7135 u98 98) u118 118),Z2125,Z2125⟩,⟨(R u108 Z3113 108),(R Z7799 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5043 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z6522,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2355,(R Z7275 u104 104),Z2355,Z2355⟩,Z3320⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5299,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1510,(R Z6808 u98 98),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3686⟩,⟨⟨(R u79 Z751 79),(R Z5784 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z6978 u28 28),Z1923,Z1923⟩,⟨(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R Z7651 u28 28) u98 98),(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R u56 (R Z2884 u24 24) 56) u64 64)⟩,Z4126⟩⟩,⟨⟨⟨Z164,(R Z4867 u100 100),Z164,Z164⟩,⟨Z1064,Z6190,Z1064,Z1064⟩,⟨Z2156,(R (R Z7174 u24 24) u88 88),Z2156,Z2156⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z400 u88 88),Z5086,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u26 Z1312 26) u28 28),Z6591,(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨Z2381,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2381,Z2381⟩,Z3452⟩,⟨⟨(R u79 Z660 79),(R Z5377 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6839 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5849,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1940 38),(R Z7018 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2965,(R Z7688 u98 98),Z2965,Z2965⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4574 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5998,Z941,Z941⟩,⟨(R u56 (R u38 Z2033 38) 56),(R (R Z7087 u24 24) u88 88),(R u56 (R u38 Z2033 38) 56),(R u56 (R u38 Z2033 38) 56)⟩,⟨(R u63 Z3024 63),(R Z7728 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4917 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1110,(R (R (R Z6354 u24 24) u28 28) u88 88),Z1110,Z1110⟩,⟨Z2241,Z7216,Z2241,Z2241⟩,(R Z3227 u118 118)⟩,⟨⟨(R u26 Z471 26),Z5176,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6711 u118 118),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3538⟩,⟨⟨Z714,Z5492,Z714,Z714⟩,⟨Z1788,Z6893,Z1788,Z1788⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z7588 u98 98),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4751,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R Z6063 u98 98),Z980,Z980⟩,⟨(R u56 Z2050 56),(R Z7112 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z7756 u98 98),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5014 u76 76) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1171,Z6406,Z1171,Z1171⟩,⟨Z2330,(R Z7246 u118 118),Z2330,Z2330⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z531 15),(R Z5271 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z6767 u28 28),Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3633⟩,⟨⟨(R u15 Z734 15),(R Z5767 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1831,(R (R Z6946 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u63 Z2826 63),(R Z7637 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4791,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1019 u88 88),(R Z6130 u98 98),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2134,(R Z7154 u104 104),Z2134,Z2134⟩,⟨Z3119,(R (R Z7821 u104 104) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z344 79),(R Z5063 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z6535 u98 98),Z1287,Z1287⟩,⟨(R u38 Z2359 38),Z7289,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3352⟩,⟨⟨(R u15 Z630 15),Z5305,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1514 32),(R Z6818 u28 28),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2550 49),(R (R Z7533 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3704⟩,⟨⟨(R u15 Z760 15),Z5818,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1928 38),(R Z6985 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2921 49),(R (R Z7660 u28 28) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4186⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4885,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1074,Z6202,Z1074,Z1074⟩,⟨Z2168,(R (R Z7188 u24 24) u88 88),Z2168,Z2168⟩,Z3186⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5128 u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1357,Z6615,Z1357,Z1357⟩,⟨Z2390,(R (R Z7336 u28 28) u104 104),Z2390,Z2390⟩,Z3460⟩,⟨⟨Z690,Z5393,Z690,Z690⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z6845 u98 98),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u113 Z2634 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5864,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1944 38),(R Z7032 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u26 Z2984 26),(R Z7693 u98 98),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4634,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,(R Z6022 u118 118),Z951,Z951⟩,⟨Z2037,(R (R Z7092 u24 24) u88 88),Z2037,Z2037⟩,⟨(R u127 Z3045 127),(R (R Z7734 u98 98) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z261,(R Z4932 u76 76),Z261,Z261⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z6362 u24 24) u88 88) u98 98),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2280 108),Z7226,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u63 Z3238 63)⟩,⟨⟨Z492,Z5186,Z492,Z492⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6738 u98 98),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7500 u24 24) u88 88),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3578⟩,⟨⟨Z718,(R Z5613 u100 100),Z718,Z718⟩,⟨Z1810,Z6900,Z1810,Z1810⟩,⟨(R u113 Z2738 113),Z7601,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,Z6079,Z998,Z998⟩,⟨Z2107,(R Z7121 u104 104),Z2107,Z2107⟩,⟨Z3101,(R Z7765 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5019 u76 76) u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1179 u88 88),Z6446,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,(R Z7253 u98 98),Z2343,Z2343⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z556 79),(R Z5276 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R (R Z6795 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨(R u79 Z742 79),(R Z5772 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),(R Z7642 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4026⟩⟩,⟨⟨⟨Z139,Z4806,Z139,Z139⟩,⟨Z1023,Z6154,Z1023,Z1023⟩,⟨Z2142,Z7159,Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R (R Z7832 u104 104) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z366,Z5069,Z366,Z366⟩,⟨(R u26 Z1296 26),(R Z6555 u98 98),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2365 38),(R (R Z7307 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3395⟩,⟨⟨(R u79 Z645 79),Z5312,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1535,(R Z6826 u28 28),Z1535,Z1535⟩,⟨(R u113 Z2576 113),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3756⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5826,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1932 38),(R (R Z6994 u98 98) u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2943 113),(R (R Z7670 u28 28) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4893,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1082,Z6222,Z1082,Z1082⟩,⟨(R u108 Z2175 108),(R (R Z7202 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3201 u64 64)⟩,⟨⟨(R u1 Z426 1),(R Z5149 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z6642 u104 104),Z1370,Z1370⟩,⟨Z2397,(R (R (R Z7399 u24 24) u28 28) u88 88),Z2397,Z2397⟩,Z3489⟩,⟨⟨Z695,Z5401,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6853,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R (R Z7565 u24 24) u88 88),Z2647,Z2647⟩,Z3827⟩,⟨⟨Z864,Z5883,Z864,Z864⟩,⟨Z2002,(R Z7041 u28 28),Z2002,Z2002⟩,⟨Z2997,(R Z7698 u104 104),Z2997,Z2997⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,Z6031,Z964,Z964⟩,⟨(R u38 Z2041 38),Z7096,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3056 127),(R Z7744 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z275,(R (R Z4942 u76 76) u100 100),Z275,Z275⟩,⟨Z1129,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1129,Z1129⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7234 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5204,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1465,Z6747,Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R (R (R Z7504 u24 24) u28 28) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3614⟩,⟨⟨Z722,(R Z5671 u100 100),Z722,Z722⟩,⟨(R Z1815 u100 100),Z6906,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),Z7627,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4776,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z6094 u118 118),Z1005,Z1005⟩,⟨Z2115,(R (R Z7130 u98 98) u104 104),Z2115,Z2115⟩,⟨(R u108 Z3109 108),(R Z7779 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5031 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R (R Z6486 u28 28) u118 118),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2348,Z7261,Z2348,Z2348⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z586 u28 28),Z5294,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u32 Z1502 32),(R (R Z6802 u24 24) u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2542 49),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3654⟩,⟨⟨(R u79 Z747 79),(R Z5777 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R (R Z6958 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u56 Z2871 56),(R (R Z7646 u28 28) u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4862 u100 100),Z158,Z158⟩,⟨Z1052,(R Z6163 u118 118),Z1052,Z1052⟩,⟨Z2146,Z7169,Z2146,Z2146⟩,⟨(R u127 Z3154 127),(R Z7851 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z5078 u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1306 26),(R (R Z6563 u98 98) u118 118),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2375,(R (R Z7312 u24 24) u88 88),Z2375,Z2375⟩,Z3434⟩,⟨⟨(R u79 Z656 79),Z5356,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6830,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3761⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5833,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1936 38),(R Z7000 u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2953 113),(R Z7677 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4904 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R (R Z6238 u24 24) u88 88),Z1086,Z1086⟩,⟨Z2189,(R (R Z7206 u24 24) u88 88),Z2189,Z2189⟩,Z3213⟩,⟨⟨(R u65 Z441 65),(R Z5155 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z6667 u118 118),Z1381,Z1381⟩,⟨Z2401,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2401,Z2401⟩,Z3500⟩,⟨⟨Z703,Z5414,Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6866 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,(R Z7569 u28 28),Z2671,Z2671⟩,Z3832⟩,⟨⟨Z903,(R Z5947 u118 118),Z903,Z903⟩,⟨Z2022,Z7052,Z2022,Z2022⟩,⟨Z3008,Z7708,Z3008,Z3008⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4490,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5990 u98 98),Z917,Z917⟩,⟨Z2029,(R (R Z7084 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z3016 u90 90),(R Z7717 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4913 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R Z6342 u118 118),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2223 108),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u65 Z452 65),Z5168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z6703 u118 118),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7412,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3525⟩,⟨⟨Z710,Z5481,Z710,Z710⟩,⟨Z1783,Z6882,Z1783,Z1783⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z7581 u104 104),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4743 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z6054 u28 28),Z970,Z970⟩,⟨(R u56 Z2047 56),(R Z7107 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3071,(R (R (R Z7752 u98 98) u104 104) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z287,(R (R Z4981 u76 76) u100 100),Z287,Z287⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z6394 u24 24) u88 88) u118 118),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2326,Z7240,Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z513 15),Z5253,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1479,Z6760,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7510 u24 24) u28 28) u88 88) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3619⟩,⟨⟨(R u15 Z730 15),(R Z5762 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1825,Z6919,Z1825,Z1825⟩,⟨Z2806,(R Z7634 u28 28),Z2806,Z2806⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4783,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,Z6118,Z1016,Z1016⟩,⟨Z2130,(R Z7136 u98 98),Z2130,Z2130⟩,⟨(R u108 Z3114 108),(R (R Z7801 u104 104) u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5047 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R Z6526 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2356 38),(R Z7277 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3321⟩,⟨⟨Z618,Z5301,Z618,Z618⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6811 u104 104),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2547 49),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3697⟩,⟨⟨(R u79 Z754 79),(R Z5785 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1925 38),(R (R Z6980 u28 28) u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u56 (R Z2885 u24 24) 56) u64 64),(R (R Z7653 u28 28) u104 104),(R (R u56 (R Z2885 u24 24) 56) u64 64),(R (R u56 (R Z2885 u24 24) 56) u64 64)⟩,Z4130⟩⟩,⟨⟨⟨Z165,Z4876,Z165,Z165⟩,⟨Z1070,(R Z6194 u98 98),Z1070,Z1070⟩,⟨(R u108 Z2163 108),(R Z7176 u28 28),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5087,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1341,(R Z6594 u118 118),Z1341,Z1341⟩,⟨Z2384,(R (R Z7319 u24 24) u88 88),Z2384,Z2384⟩,Z3454⟩,⟨⟨Z671,(R Z5378 u100 100),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6840 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5853,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1941 38),(R (R Z7020 u104 104) u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2977,(R Z7689 u98 98),Z2977,Z2977⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4582 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,Z6006,Z948,Z948⟩,⟨(R u38 Z2034 38),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3025 63),Z7729,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4921 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1119,(R (R (R Z6355 u24 24) u28 28) u88 88),Z1119,Z1119⟩,⟨(R u108 Z2269 108),(R Z7220 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3228 u118 118)⟩,⟨⟨Z472,Z5177,Z472,Z472⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6717 u24 24) u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2476 u44 44),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3542⟩,⟨⟨Z715,Z5493,Z715,Z715⟩,⟨Z1789,(R Z6894 u104 104),Z1789,Z1789⟩,⟨Z2700,(R (R Z7590 u98 98) u104 104),Z2700,Z2700⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4758 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z6067,Z986,Z986⟩,⟨Z2083,(R Z7114 u28 28),Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7757 u98 98) u118 118),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5015 u76 76) u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1174,(R Z6410 u98 98),Z1174,Z1174⟩,⟨Z2338,Z7247,Z2338,Z2338⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z550 79),(R Z5272 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R Z6772 u104 104),Z1494,Z1494⟩,⟨(R u113 Z2533 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3637⟩,⟨⟨(R u15 Z735 15),(R Z5768 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,(R (R (R Z6947 u24 24) u28 28) u88 88),Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R Z7639 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4792,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1020,(R Z6131 u98 98),Z1020,Z1020⟩,⟨Z2135,(R Z7155 u104 104),Z2135,Z2135⟩,⟨Z3124,(R (R Z7828 u104 104) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z5066,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1293 26),(R Z6539 u98 98),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u38 Z2362 38),(R Z7290 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3357⟩,⟨⟨(R u15 Z633 15),Z5306,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1515 32),(R (R Z6819 u28 28) u98 98),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2551 49),(R (R Z7535 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3716⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5819,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1929 38),Z6988,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2930 49),(R Z7663 u28 28),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4190⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4888,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R Z6206 u104 104),Z1075,Z1075⟩,⟨Z2169,Z7191,Z2169,Z2169⟩,Z3194⟩,⟨⟨Z406,Z5131,Z406,Z406⟩,⟨(R (R Z1364 u28 28) u31 31),Z6619,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2393,(R Z7340 u28 28),Z2393,Z2393⟩,Z3464⟩,⟨⟨Z691,Z5397,Z691,Z691⟩,⟨(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R Z6846 u98 98) u118 118),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2635 113),(R (R (R Z7562 u24 24) u88 88) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5865,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z7036 u118 118),Z1977,Z1977⟩,⟨Z2986,(R Z7694 u98 98),Z2986,Z2986⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4678,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R Z6023 u118 118),Z952,Z952⟩,⟨(R u56 Z2038 56),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3049 127),(R Z7738 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4933 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z6363 u24 24) u88 88) u98 98),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7227 u28 28),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u63 Z3239 63)⟩,⟨⟨Z503,Z5189,Z503,Z503⟩,⟨Z1447,(R Z6741 u104 104),Z1447,Z1447⟩,⟨(R u108 Z2492 108),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3589⟩,⟨⟨Z719,(R Z5616 u100 100),Z719,Z719⟩,⟨(R Z1812 u100 100),Z6902,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z7603 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4768,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,Z6087,Z999,Z999⟩,⟨Z2108,(R Z7126 u118 118),Z2108,Z2108⟩,⟨(R u108 Z3105 108),(R (R Z7766 u98 98) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z300,(R (R Z5020 u76 76) u100 100),Z300,Z300⟩,⟨(R Z1180 u88 88),(R Z6450 u28 28),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,(R Z7254 u98 98),Z2344,Z2344⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z557 79),Z5288,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R (R (R Z6796 u24 24) u88 88) u98 98),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3644⟩,⟨⟨(R u79 Z743 79),(R Z5773 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1886,(R (R Z6955 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R (R Z7643 u28 28) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4034⟩⟩,⟨⟨⟨Z141,Z4842,Z141,Z141⟩,⟨Z1025,Z6155,Z1025,Z1025⟩,⟨Z2143,Z7160,Z2143,Z2143⟩,⟨(R u127 Z3151 127),Z7839,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z374 u24 24),Z5071,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1297 26),(R Z6558 u98 98),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2366 38),(R (R (R Z7308 u24 24) u28 28) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3397⟩,⟨⟨(R u79 Z646 79),Z5320,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R (R Z6827 u28 28) u118 118),Z1536,Z1536⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7542 u24 24) u88 88),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3758⟩,⟨⟨(R u15 Z765 15),Z5827,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1933 38),(R Z6995 u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7671 u28 28) u104 104) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4238⟩⟩,⟨⟨⟨Z194,Z4894,Z194,Z194⟩,⟨Z1083,(R Z6226 u118 118),Z1083,Z1083⟩,⟨(R u108 Z2178 108),(R (R (R Z7203 u24 24) u28 28) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3203 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z5150 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R Z6646 u104 104) u118 118),Z1371,Z1371⟩,⟨(R Z2398 u102 102),(R (R Z7400 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3495⟩,⟨⟨Z696,Z5402,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2664 56),(R (R (R Z7566 u24 24) u88 88) u118 118),(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3829⟩,⟨⟨(R u26 Z875 26),(R Z5915 u98 98),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2015,Z7042,Z2015,Z2015⟩,⟨Z3002,Z7701,Z3002,Z3002⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4733 u76 76),Z35,Z35⟩,⟨Z965,Z6034,Z965,Z965⟩,⟨(R u56 (R u38 Z2042 38) 56),(R Z7097 u98 98),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u127 Z3057 127),(R (R Z7746 u98 98) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z276,(R Z4945 u76 76),Z276,Z276⟩,⟨Z1141,(R (R Z6378 u24 24) u88 88),Z1141,Z1141⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7235 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5207,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1467,(R (R Z6750 u24 24) u88 88),Z1467,Z1467⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7505 u24 24) u28 28) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨Z723,Z5689,Z723,Z723⟩,⟨Z1819,(R Z6907 u98 98),Z1819,Z1819⟩,⟨(R Z2750 u118 118),Z7629,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4777,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z6095 u118 118),Z1006,Z1006⟩,⟨Z2116,(R Z7131 u98 98),Z2116,Z2116⟩,⟨Z3110,(R (R Z7780 u104 104) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z328 79),(R Z5032 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R Z6490 u28 28),Z1273,Z1273⟩,⟨(R u38 Z2350 38),Z7268,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3317⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5296,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u32 Z1503 32),(R (R Z6803 u24 24) u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2543 49),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3680⟩,⟨⟨(R u79 Z748 79),(R Z5778 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),Z6962,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z7648 u28 28) u98 98),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4863 u100 100),Z159,Z159⟩,⟨Z1053,Z6166,Z1053,Z1053⟩,⟨Z2153,(R Z7170 u118 118),Z2153,Z2153⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z379 u24 24),Z5081,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1307 26),(R Z6566 u98 98),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2377,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2377,Z2377⟩,Z3437⟩,⟨⟨(R u79 Z657 79),Z5362,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6832 u104 104),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3762⟩,⟨⟨(R u79 Z786 79),Z5834,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1937 38),(R Z7009 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2955 113),(R (R Z7683 u28 28) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4905 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R (R Z6294 u24 24) u88 88),Z1093,Z1093⟩,⟨(R Z2212 u44 44),(R (R Z7207 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3215⟩,⟨⟨(R u65 Z446 65),(R Z5156 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z6670,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7407 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3505⟩,⟨⟨Z705,Z5447,Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6867 u104 104) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2682,(R (R Z7571 u28 28) u104 104),Z2682,Z2682⟩,Z3842⟩,⟨⟨(R Z911 u90 90),Z5954,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z2024 u104 104),(R (R Z7054 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3012,(R Z7710 u118 118),Z3012,Z3012⟩,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z5991 u98 98),Z922,Z922⟩,⟨(R u38 Z2031 38),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z3017 u90 90),Z7722,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4914 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,Z6346,Z1107,Z1107⟩,⟨(R u108 Z2224 108),(R (R Z7214 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3225 u118 118)⟩,⟨⟨Z455,Z5173,Z455,Z455⟩,⟨Z1429,Z6706,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7489 u24 24) u28 28) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3531⟩,⟨⟨Z711,Z5488,Z711,Z711⟩,⟨Z1786,(R (R Z6887 u24 24) u88 88),Z1786,Z1786⟩,⟨(R Z2697 u100 100),Z7584,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4744 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z6059,Z973,Z973⟩,⟨Z2048,(R (R Z7108 u28 28) u98 98),Z2048,Z2048⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7753 u98 98) u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z290,(R Z4995 u76 76),Z290,Z290⟩,⟨Z1167,(R (R (R Z6395 u24 24) u88 88) u118 118),Z1167,Z1167⟩,⟨Z2327,(R Z7241 u104 104),Z2327,Z2327⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z518 15),Z5254,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,Z6761,Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R (R (R Z7511 u24 24) u28 28) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3620⟩,⟨⟨(R u15 Z731 15),(R Z5763 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,(R (R Z6932 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z7635 u28 28),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1017 u88 88),(R Z6123 u28 28),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2131,Z7148,Z2131,Z2131⟩,⟨(R u108 Z3116 108),(R Z7813 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5052 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z6527 u118 118),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2357 38),Z7287,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3324⟩,⟨⟨(R u15 Z621 15),Z5302,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z6814,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2548 49),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3699⟩,⟨⟨(R u79 Z757 79),(R Z5788 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1926 38),(R Z6981 u28 28),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2912,(R Z7657 u28 28),Z2912,Z2912⟩,Z4138⟩⟩,⟨⟨⟨Z173,Z4883,Z173,Z173⟩,⟨Z1071,(R Z6195 u98 98),Z1071,Z1071⟩,⟨(R u108 Z2165 108),Z7177,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3175⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5095,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1355,(R Z6595 u118 118),Z1355,Z1355⟩,⟨Z2386,Z7321,Z2386,Z2386⟩,Z3456⟩,⟨⟨Z688,(R Z5380 u100 100),Z688,Z688⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R (R Z6841 u98 98) u104 104),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,⟨(R u113 Z2632 113),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5858,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1942 38),(R Z7021 u104 104),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2978 26),(R (R Z7690 u98 98) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4585 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z949,Z6014,Z949,Z949⟩,⟨Z2035,(R (R Z7089 u24 24) u88 88),Z2035,Z2035⟩,⟨(R u63 Z3031 63),(R Z7730 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z247,(R (R Z4927 u76 76) u100 100),Z247,Z247⟩,⟨(R Z1123 u88 88),(R (R Z6358 u24 24) u88 88),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2271 108),Z7223,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u26 Z475 26),Z5179,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6734 u24 24) u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7498 u24 24) u88 88),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3566⟩,⟨⟨Z716,(R Z5610 u100 100),Z716,Z716⟩,⟨Z1808,Z6895,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z7594 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z995 u24 24) u28 28),Z6070,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2096,(R Z7117 u28 28),Z2096,Z2096⟩,⟨Z3099,(R Z7758 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z5016 u76 76) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1176 u88 88),Z6434,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2339,(R Z7249 u98 98),Z2339,Z2339⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z551 79),(R Z5273 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R (R Z6793 u24 24) u88 88),Z1495,Z1495⟩,⟨(R u113 Z2534 113),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨(R u15 Z737 15),(R Z5769 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1837,(R (R Z6948 u24 24) u88 88),Z1837,Z1837⟩,⟨(R u127 Z2847 127),(R Z7640 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),Z6139,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2136,(R (R Z7156 u104 104) u118 118),Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R Z7829 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z5067,Z349,Z349⟩,⟨(R u26 Z1294 26),(R (R Z6542 u98 98) u104 104),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u38 Z2363 38),Z7291,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3359⟩,⟨⟨(R u15 Z634 15),Z5308,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1516 32),(R Z6820 u28 28),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2569 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3719⟩,⟨⟨(R u15 Z762 15),Z5823,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1930 38),(R Z6990 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2932 49),(R (R Z7665 u28 28) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4890,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1076,Z6210,Z1076,Z1076⟩,⟨Z2172,(R Z7195 u104 104),Z2172,Z2172⟩,(R Z3199 u64 64)⟩,⟨⟨(R u1 Z415 1),Z5134,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6622 u118 118),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2395 u102 102),(R Z7380 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3465⟩,⟨⟨Z692,Z5398,Z692,Z692⟩,⟨(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64),(R Z6847 u98 98),(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32) u64 64)⟩,⟨(R u113 Z2636 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5875,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,(R (R Z7039 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2992,(R (R Z7695 u98 98) u118 118),Z2992,Z2992⟩,(R Z4330 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z953,Z6026,Z953,Z953⟩,⟨Z2039,(R (R Z7094 u24 24) u88 88),Z2039,Z2039⟩,⟨(R u127 Z3050 127),(R Z7740 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4935 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1127 u118 118),(R (R Z6370 u24 24) u88 88),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z7228 u28 28) u98 98),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5198 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1452,Z6742,Z1452,Z1452⟩,⟨(R u108 Z2493 108),(R (R (R (R Z7502 u24 24) u28 28) u88 88) u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3591⟩,⟨⟨Z720,(R Z5665 u100 100),Z720,Z720⟩,⟨(R Z1813 u100 100),(R (R Z6903 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R Z7615 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4772,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,Z6090,Z1000,Z1000⟩,⟨Z2110,Z7127,Z2110,Z2110⟩,⟨(R u108 Z3107 108),(R Z7767 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5029 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R (R Z6454 u28 28) u98 98),Z1181,Z1181⟩,⟨Z2345,(R (R Z7255 u98 98) u118 118),Z2345,Z2345⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z562 u76 76),Z5290,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1500,(R (R Z6797 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3649⟩,⟨⟨(R u79 Z744 79),(R Z5774 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R (R Z6956 u24 24) u88 88),Z1911,Z1911⟩,⟨(R Z2855 u120 120),(R (R Z7644 u28 28) u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z4860 u100 100),Z146,Z146⟩,⟨Z1048,Z6159,Z1048,Z1048⟩,⟨Z2144,Z7162,Z2144,Z2144⟩,⟨(R u127 Z3152 127),Z7841,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z376 u24 24),Z5072,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1298 26),(R Z6559 u98 98),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2367,(R (R Z7309 u24 24) u88 88),Z2367,Z2367⟩,Z3399⟩,⟨⟨(R u79 Z647 79),Z5345,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1546,(R Z6828 u28 28),Z1546,Z1546⟩,⟨Z2594,(R (R (R Z7544 u24 24) u88 88) u118 118),Z2594,Z2594⟩,Z3759⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5828,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1934 38),(R Z6997 u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2947 113),(R (R Z7672 u28 28) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4899,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1084,(R Z6227 u118 118),Z1084,Z1084⟩,⟨Z2181,(R (R Z7204 u24 24) u88 88),Z2181,Z2181⟩,Z3209⟩,⟨⟨(R u65 Z437 65),(R Z5151 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z6663,Z1375,Z1375⟩,⟨(R Z2399 u102 102),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3496⟩,⟨⟨Z697,Z5408,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6856 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2665 56),(R Z7567 u28 28),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3830⟩,⟨⟨Z887,Z5931,Z887,Z887⟩,⟨Z2016,(R Z7046 u104 104),Z2016,Z2016⟩,⟨Z3003,Z7702,Z3003,Z3003⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4734 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,Z6042,Z966,Z966⟩,⟨(R u38 Z2043 38),(R Z7100 u104 104),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3061 127),(R (R Z7748 u98 98) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z281,(R Z4947 u76 76),Z281,Z281⟩,⟨Z1142,(R (R Z6386 u24 24) u88 88),Z1142,Z1142⟩,⟨Z2295,(R (R Z7236 u28 28) u118 118),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z510 u90 90),Z5215,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1470 u31 31),(R Z6752 u28 28),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2525 113),(R (R (R Z7506 u24 24) u28 28) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3616⟩,⟨⟨(R u15 Z726 15),Z5691,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,Z6909,Z1821,Z1821⟩,⟨(R u56 (R u38 Z2767 38) 56),Z7631,(R u56 (R u38 Z2767 38) 56),(R u56 (R u38 Z2767 38) 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4779,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1010,Z6102,Z1010,Z1010⟩,⟨Z2121,(R Z7133 u98 98),Z2121,Z2121⟩,⟨(R u108 Z3111 108),(R Z7781 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5037 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R Z6494 u98 98),Z1274,Z1274⟩,⟨Z2352,(R Z7270 u118 118),Z2352,Z2352⟩,Z3318⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5297,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u32 Z1504 32),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2544 49),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3682⟩,⟨⟨(R u79 Z749 79),(R Z5779 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R (R Z6972 u28 28) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R Z7649 u28 28) u98 98),(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨Z160,(R Z4864 u100 100),Z160,Z160⟩,⟨Z1057,Z6174,Z1057,Z1057⟩,⟨Z2154,Z7171,Z2154,Z2154⟩,(R u127 Z3163 127)⟩,⟨⟨Z380,Z5082,Z380,Z380⟩,⟨(R u26 Z1308 26),(R Z6567 u98 98),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2378,(R (R Z7316 u24 24) u88 88),Z2378,Z2378⟩,Z3445⟩,⟨⟨(R u79 Z658 79),(R Z5374 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6835,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2621 113),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3763⟩,⟨⟨(R u79 Z788 79),Z5843,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1938 38),Z7012,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2956 113),(R Z7684 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4906 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,(R Z6302 u28 28),Z1094,Z1094⟩,⟨(R Z2214 u44 44),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3216⟩,⟨⟨(R u65 Z447 65),Z5165,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z6691,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7408 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3506⟩,⟨⟨Z706,(R Z5466 u100 100),Z706,Z706⟩,⟨(R u38 Z1723 38),(R Z6868 u104 104),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2688,(R Z7574 u28 28),Z2688,Z2688⟩,Z3847⟩,⟨⟨(R Z912 u90 90),Z5970,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z2025 u104 104),Z7071,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3013 u90 90),(R Z7714 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4566 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5994,Z940,Z940⟩,⟨(R u38 Z2032 38),(R (R Z7086 u24 24) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3018,Z7727,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),(R Z4916 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1108,(R (R Z6350 u24 24) u88 88),Z1108,Z1108⟩,⟨Z2229,(R Z7215 u28 28),Z2229,Z2229⟩,Z3226⟩,⟨⟨Z459,Z5174,Z459,Z459⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6710 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7490 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3536⟩,⟨⟨Z712,Z5490,Z712,Z712⟩,⟨Z1787,(R Z6891 u98 98),Z1787,Z1787⟩,⟨(R (R Z2698 u100 100) u120 120),Z7587,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4747 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R Z6062 u98 98),Z974,Z974⟩,⟨(R u56 Z2049 56),(R (R Z7111 u28 28) u104 104),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7755 u98 98),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z294,(R (R Z5013 u76 76) u100 100),Z294,Z294⟩,⟨Z1168,(R (R Z6398 u24 24) u88 88),Z1168,Z1168⟩,⟨Z2329,Z7244,Z2329,Z2329⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z519 15),(R Z5270 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,(R (R Z6765 u24 24) u88 88),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨(R u15 Z732 15),(R Z5764 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1830,Z6935,Z1830,Z1830⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z7636 u28 28) u104 104),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4789 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1018 u88 88),Z6126,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2133,(R Z7150 u118 118),Z2133,Z2133⟩,⟨(R u108 Z3117 108),(R Z7817 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z343 79),Z5060,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z6534 u98 98),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,(R Z7288 u118 118),Z2358,Z2358⟩,Z3328⟩,⟨⟨(R u15 Z622 15),Z5303,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6815,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2549 49),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3703⟩,⟨⟨(R u15 Z759 15),Z5817,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1927 38),(R Z6982 u98 98),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),(R Z7659 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4142⟩⟩,⟨⟨⟨Z179,Z4884,Z179,Z179⟩,⟨Z1072,Z6198,Z1072,Z1072⟩,⟨(R u108 Z2166 108),(R Z7181 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3177⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5120,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1356,Z6607,Z1356,Z1356⟩,⟨Z2387,(R Z7330 u118 118),Z2387,Z2387⟩,Z3458⟩,⟨⟨Z689,(R Z5381 u100 100),Z689,Z689⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64),(R Z6842 u98 98),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32) u64 64)⟩,⟨(R u113 Z2633 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5859,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1943 38),Z7026,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2981 26),(R Z7691 u98 98),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4587 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z6019,Z950,Z950⟩,⟨(R u56 Z2036 56),(R (R Z7091 u24 24) u88 88),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 Z3037 63),(R Z7732 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,(R Z4930 u76 76),Z249,Z249⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z6359 u24 24) u88 88),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2274 108),Z7224,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u26 Z478 26),Z5183,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6736 u28 28),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2478 u64 64),(R (R (R Z7499 u24 24) u88 88) u118 118),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3575⟩,⟨⟨Z717,(R Z5611 u100 100),Z717,Z717⟩,⟨Z1809,(R Z6899 u118 118),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z7596 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u24 24) u28 28),Z6071,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2104,(R Z7118 u98 98),Z2104,Z2104⟩,⟨(R u108 Z3100 108),(R (R Z7764 u98 98) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z5017 u76 76) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1177 u88 88),(R Z6442 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R (R Z7250 u98 98) u104 104),Z2342,Z2342⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z555 79),(R Z5275 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R (R (R Z6794 u24 24) u28 28) u88 88),Z1496,Z1496⟩,⟨(R u113 Z2536 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5770 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1839 u44 44),(R (R (R Z6949 u24 24) u88 88) u98 98),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u127 Z2849 127),(R (R Z7641 u28 28) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1022 u88 88),Z6147,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2141,(R Z7157 u104 104),Z2141,Z2141⟩,⟨(R u63 Z3128 63),(R Z7831 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z5068,Z353,Z353⟩,⟨(R u26 Z1295 26),(R Z6547 u98 98),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2364,(R Z7292 u118 118),Z2364,Z2364⟩,Z3392⟩,⟨⟨Z643,Z5309,Z643,Z643⟩,⟨Z1534,(R (R Z6822 u28 28) u104 104),Z1534,Z1534⟩,⟨(R u113 Z2571 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3735⟩,⟨⟨(R u15 Z763 15),Z5824,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1931 38),(R Z6993 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2940 113),(R (R Z7669 u28 28) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4206⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4892,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1081,Z6218,Z1081,Z1081⟩,⟨(R u108 Z2174 108),Z7198,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z3200 u64 64)⟩,⟨⟨(R u1 Z424 1),Z5137,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1369,(R Z6623 u118 118),Z1369,Z1369⟩,⟨(R Z2396 u102 102),(R (R Z7398 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3488⟩,⟨⟨Z694,Z5399,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6849 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2645,Z2645⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,Z7040,Z2001,Z2001⟩,⟨Z2994,(R Z7696 u98 98),Z2994,Z2994⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z6030,Z960,Z960⟩,⟨(R u56 Z2040 56),(R Z7095 u28 28),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u127 Z3051 127),(R (R Z7741 u98 98) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4936 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7231 u28 28) u104 104),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z507 u76 76),Z5201,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1464,Z6745,Z1464,Z1464⟩,⟨(R Z2504 u104 104),(R (R (R Z7503 u24 24) u28 28) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3613⟩,⟨⟨Z721,(R Z5668 u100 100),Z721,Z721⟩,⟨(R Z1814 u100 100),(R Z6905 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z7617 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3879⟩⟩,⟨⟨⟨Z88,(R Z4774 u100 100),Z88,Z88⟩,⟨Z1004,Z6091,Z1004,Z1004⟩,⟨Z2113,(R Z7129 u98 98),Z2113,Z2113⟩,⟨Z3108,(R (R Z7768 u98 98) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z309 15),(R Z5030 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z6466 u28 28) u104 104),Z1235,Z1235⟩,⟨Z2347,(R Z7256 u98 98),Z2347,Z2347⟩,(R u127 Z3296 127)⟩,⟨⟨Z576,Z5293,Z576,Z576⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2541,(R (R (R Z7522 u24 24) u88 88) u98 98),Z2541,Z2541⟩,Z3651⟩,⟨⟨(R u79 Z745 79),(R Z5775 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R (R (R Z6957 u24 24) u88 88) u118 118),Z1912,Z1912⟩,⟨(R u56 Z2860 56),(R (R (R Z7645 u28 28) u98 98) u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4861 u100 100),Z152,Z152⟩,⟨Z1051,(R Z6162 u118 118),Z1051,Z1051⟩,⟨Z2145,(R Z7168 u118 118),Z2145,Z2145⟩,⟨(R u127 Z3153 127),Z7850,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z377 u24 24),Z5076,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1305 26),(R (R Z6562 u98 98) u118 118),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2368 38),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3432⟩,⟨⟨(R u79 Z648 79),Z5348,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6829 u98 98),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3760⟩,⟨⟨(R u15 Z767 15),Z5830,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1935 38),(R (R Z6999 u98 98) u118 118),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2952 113),(R Z7674 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4900,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1085,Z6230,Z1085,Z1085⟩,⟨(R Z2187 u98 98),(R (R (R Z7205 u24 24) u88 88) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3210⟩,⟨⟨(R u65 Z440 65),(R Z5153 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z6666 u118 118),Z1376,Z1376⟩,⟨(R Z2400 u102 102),(R (R Z7402 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3498⟩,⟨⟨Z702,Z5413,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6861 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2666 56),(R (R Z7568 u28 28) u98 98),(R u56 Z2666 56),(R u56 Z2666 56)⟩,Z3831⟩,⟨⟨Z902,Z5943,Z902,Z902⟩,⟨Z2019,Z7050,Z2019,Z2019⟩,⟨Z3005,(R Z7705 u104 104),Z3005,Z3005⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4735 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,(R (R Z6046 u24 24) u88 88),Z967,Z967⟩,⟨(R u56 (R u38 Z2044 38) 56),Z7104,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u127 Z3062 127),(R (R Z7750 u98 98) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z284,(R Z4948 u76 76),Z284,Z284⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z6390 u24 24) u88 88),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2314,(R Z7237 u28 28),Z2314,Z2314⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5217,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1471 u31 31),(R Z6754 u98 98),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),(R (R (R Z7508 u24 24) u28 28) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3617⟩,⟨⟨(R u15 Z727 15),Z5692,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,(R Z6915 u118 118),Z1822,Z1822⟩,⟨(R u56 Z2768 56),(R Z7632 u118 118),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4780,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1011,Z6110,Z1011,Z1011⟩,⟨Z2122,(R Z7134 u98 98),Z2122,Z2122⟩,⟨Z3112,Z7793,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z334 79),(R Z5038 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R Z6495 u98 98),Z1280,Z1280⟩,⟨(R u38 Z2353 38),(R Z7274 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3319⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5298,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u26 Z1506 26),(R (R Z6805 u24 24) u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2545 49),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3684⟩,⟨⟨(R u79 Z750 79),(R Z5781 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R Z6974 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R (R Z7650 u28 28) u98 98) u118 118),(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,Z4122⟩⟩,⟨⟨⟨Z161,(R Z4866 u100 100),Z161,Z161⟩,⟨Z1063,(R (R Z6178 u24 24) u88 88),Z1063,Z1063⟩,⟨Z2155,(R Z7172 u118 118),Z2155,Z2155⟩,(R u127 Z3164 127)⟩,⟨⟨Z390,Z5084,Z390,Z390⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z6574 u104 104),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2380,(R (R Z7317 u24 24) u88 88),Z2380,Z2380⟩,Z3451⟩,⟨⟨(R u79 Z659 79),(R Z5375 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6836,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R (R (R (R Z7550 u24 24) u88 88) u104 104) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3764⟩,⟨⟨(R u79 Z793 79),Z5845,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1939 38),(R Z7014 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2958 113),(R (R Z7687 u28 28) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4909 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z6306,Z1095,Z1095⟩,⟨(R u108 Z2217 108),(R (R Z7211 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3219⟩,⟨⟨(R u65 Z449 65),Z5166,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z6695 u118 118),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3510⟩,⟨⟨Z708,(R Z5469 u100 100),Z708,Z708⟩,⟨Z1736,Z6873,Z1736,Z1736⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7577 u28 28),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3848⟩,⟨⟨(R Z914 u90 90),(R (R Z5974 u24 24) u88 88),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2027 u104 104),(R (R Z7082 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3014 u90 90),(R Z7715 u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4466⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23354 ok23354)
