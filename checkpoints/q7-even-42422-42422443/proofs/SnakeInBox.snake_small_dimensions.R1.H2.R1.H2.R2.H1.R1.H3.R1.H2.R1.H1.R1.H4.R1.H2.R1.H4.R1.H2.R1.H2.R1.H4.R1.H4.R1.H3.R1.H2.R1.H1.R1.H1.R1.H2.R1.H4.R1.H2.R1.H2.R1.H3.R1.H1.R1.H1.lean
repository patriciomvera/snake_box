import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214598045750) (lf 882806686598266936) (lf 57349)) (node (lf 1876137) (lf 927837188803641390) (lf 1876137) (lf 1876137)) (node (lf 131405666967755) (lf 122608700391484) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896951) (lf 81371108605972) (lf 7986896951) (lf 7986896951))) (node (node (lf 11342585993) (lf 837748699823554576) (lf 134148204068924) (lf 11342585993)) (node (lf 1071961176664227982) (lf 963886874261880896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 630578717843881992) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658067521) (lf 882796790993518630) (lf 8658067521) (lf 8658067521))) (node (node (lf 936836693155233932) (lf 1080963973643681816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558553) (lf 122604942131212) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 882780298319200264) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 120957688053802) (lf 3162419) (lf 3162419))) (node (node (lf 12550627467) (lf 85769960554524) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 860288695306485802) (lf 680003) (lf 680003)) (node (lf 7449960527) (lf 7231952416195958210572) (lf 7449960527) (lf 7449960527)) (node (lf 3162467) (lf 936859778536783920) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597579) (lf 119859854639194) (lf 990900782021263416) (lf 1597579)) (node (lf 1035927981531660455) (lf 1080963973643681844) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 663569) (lf 1004413780731969604) (lf 663569) (lf 663569)) (node (lf 16980599019) (lf 7748461254658811691028) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155085) (lf 9298113855443775946768) (lf 945863681135755332) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 963883578008715342) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 6272640657369000624136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 828753597881057318) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 954876376337989656) (lf 14161240211) (lf 14161240211)) (node (lf 12416630952) (lf 1099000914021089292) (lf 12416630952) (lf 12416630952)) (node (lf 1876069) (lf 909801898499457032) (lf 1876069) (lf 1876069)) (node (lf 3178813) (lf 936842188229836842) (lf 3178813) (lf 3178813))) (node (node (lf 88521223348365) (lf 9297942731852075089960) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 14965768240) (lf 15503843527) (lf 15503843527)) (node (lf 62129722499121) (lf 990899679556829196) (lf 62129722499121) (lf 62129722499121)) (node (lf 3285391) (lf 134155183489072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 702640711002193936) (lf 120958627938360) (lf 1220741)) (node (lf 12416524455) (lf 1080980466318344244) (lf 12416524455) (lf 12416524455)) (node (lf 133605092925651) (lf 108864469794886) (lf 133605092925651) (lf 133605092925651)) (node (lf 14020102025498824900668) (lf 7748515297854340235284) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 9731956875) (lf 85769960259608) (lf 936859780415881290) (lf 9731956875)) (node (lf 64324987412501) (lf 122608834625599) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248285167640) (lf 7674611221371986198536) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3178773) (lf 909818391442309158) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670533) (lf 1135039055815114776) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078634) (lf 122610311659540) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 7453151215494289850380) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 882806686598234160) (lf 3260743) (lf 3260743))) (node (node (lf 1319067) (lf 1080956277062369320) (lf 1319067) (lf 1319067)) (node (lf 13960249480) (lf 134155384815664) (lf 13960249480) (lf 13960249480)) (node (lf 16577896691) (lf 945832894541742092) (lf 16577896691) (lf 16577896691)) (node (lf 3416479) (lf 7305793456577180106802) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 6862972500923845558288) (lf 936859778536783932) (lf 13355901063)) (node (lf 129205167022219) (lf 1080963974181027894) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852433491) (lf 122610312167506) (lf 7852433491) (lf 7852433491)) (node (lf 2105567) (lf 990907376675209236) (lf 2105567) (lf 2105567))) (node (node (lf 26940249612297) (lf 927837185984806936) (lf 120960372768850) (lf 26940249612297)) (node (lf 135802102669491) (lf 1004411577682149384) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 7453286321284087955464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522847) (lf 93465468076074) (lf 3522847) (lf 3522847))) (node (node (lf 3825410071) (lf 819740897712701468) (lf 3825410071) (lf 3825410071)) (node (lf 532543) (lf 882810541465698342) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 828739301008605196) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 7248248880) (lf 3342675) (lf 3342675))) (node (node (lf 2214830105) (lf 1080959575597154350) (lf 2214830105) (lf 2214830105)) (node (lf 7315480645) (lf 1099000916571226162) (lf 7315480645) (lf 7315480645)) (node (lf 112434676557187077582389300) (lf 765693304540315668) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 113262784528408) (lf 990902980641898546) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 90119) (lf 113262784528448) (lf 101162049568824) (lf 90119)) (node (lf 56628540203047) (lf 8855401021365870575662) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297862) (lf 115461539381308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781975) (lf 7231925398996240449556) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033271307) (lf 954842291477413904) (lf 9002902928456405270596) (lf 5033271307)) (node (lf 62125695688745) (lf 1080981565829988416) (lf 62125695688745) (lf 62125695688745)) (node (lf 990909030104334484) (lf 7453115184498247565320) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8657969217) (lf 120957419520038) (lf 8657969217) (lf 8657969217))) (node (node (lf 1543675923) (lf 954865381221548056) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 122604942229516) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 945830694041911304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 7674728333653995716650) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 8855392004271011168284) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 909832139498405930) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 7748461250260765179916) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 1098989367538040880) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409359877) (lf 79168327057424) (lf 990902981044551736) (lf 1409359877)) (node (lf 1384489) (lf 954865381221548084) (lf 1384489) (lf 1384489)) (node (lf 14027448465) (lf 107759119401023) (lf 14027448465) (lf 14027448465)) (node (lf 16846315707) (lf 9002839851673342902292) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940491) (lf 981863891657768976) (lf 1098999268511744068) (lf 9731940491)) (node (lf 133602945163411) (lf 963886876543598676) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553853078) (lf 7231871349203642138632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260681) (lf 120957419618342) (lf 3260681) (lf 3260681))) (node (node (lf 15944596496403) (lf 1135020364117164056) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416630952) (lf 105013292957716) (lf 12416630952) (lf 12416630952)) (node (lf 7852630117) (lf 936823496263729160) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 93465736970282) (lf 3440961) (lf 3440961))) (node (node (lf 720662262378037388) (lf 954855485616848936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503777927) (lf 122609103093808) (lf 15503777927) (lf 15503777927)) (node (lf 111225898279995991730552880) (lf 891789699013197836) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3506545) (lf 828760191998033970) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1006706695) (lf 702640714760290320) (lf 1098979471933636664) (lf 1006706695)) (node (lf 101166412513416) (lf 117655797940276) (lf 101166412513416) (lf 101166412513416)) (node (lf 133604958691475) (lf 1099000917913403462) (lf 133604958691475) (lf 133604958691475)) (node (lf 140754468946164) (lf 9002893894868871446548) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 11745222795) (lf 837761893560287256) (lf 120959835897930) (lf 11745222795)) (node (lf 64325524299797) (lf 1004384089891045384) (lf 64325524299797) (lf 64325524299797)) (node (lf 1558312547387064346) (lf 74770817613832) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3326229) (lf 9002947947960004640806) (lf 3326229) (lf 3326229))) (node (node (lf 954848892909928580) (lf 6862945485923151052828) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026805) (lf 122605479493652) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 747674507178983436) (lf 16577781927) (lf 16577781927)) (node (lf 3260747) (lf 945857082320945200) (lf 3260747) (lf 3260747))) (node (node (lf 1826977) (lf 8855392010868080934952) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 122607492366386) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 76973062553612) (lf 16577880275) (lf 16577880275)) (node (lf 3383707) (lf 990899682106966066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541666230281) (lf 8855220860888101011472) (lf 1098989367538040892) (lf 22541666230281)) (node (lf 1433647) (lf 981886979388473402) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 1099000918718709842) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056415) (lf 120956212019220) (lf 2056415) (lf 2056415))) (node (node (lf 82209907429036952849072136) (lf 95665565057048) (lf 14764834920) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 122610311561224) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 801715507442368520) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309863) (lf 7305712387385840779306) (lf 3309863) (lf 3309863))) (node (node (lf 3825410057) (lf 963856087936040988) (lf 3825410057) (lf 3825410057)) (node (lf 1564859) (lf 1004417077253636134) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 909804095509233676) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 936856480001851440) (lf 3359067) (lf 3359067))) (node (node (lf 2214797329) (lf 8855256906177794457646) (lf 2214797329) (lf 2214797329)) (node (lf 5436383245) (lf 1004411580903374904) (lf 5436383245) (lf 5436383245)) (node (lf 112434676557187076642734132) (lf 765693307761541140) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 119859854393368) (lf 990906279176831026) (lf 119859854393368) (lf 119859854393368))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954482479168) (lf 7453367412465659838520) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1080959576134516782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 12818645052) (lf 1712209) (lf 1712209)) (node (lf 66528306077753) (lf 990889784488902676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476770955) (lf 1134986279256588304) (lf 909834884116725828) (lf 11476770955)) (node (lf 35737416572945) (lf 119854821228608) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098999269653250196) (lf 6124985639985762959368) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 7231925408891845099558) (lf 3162371) (lf 3162371))) (node (node (lf 5570453523) (lf 1135009369000722456) (lf 5570453523) (lf 5570453523)) (node (lf 31339638497305) (lf 909832137485139980) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876163) (lf 1098953083654209544) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 7674755355251759988778) (lf 3424567) (lf 3424567))) (node (node (lf 10477894764999764770828) (lf 9298239962830412316700) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295801989) (lf 105014769811498) (lf 14295801989) (lf 14295801989)) (node (lf 16040911055) (lf 9002839847275296391180) (lf 16040911055) (lf 16040911055)) (node (lf 3228009) (lf 114356457701424) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630683653) (lf 954842291477086224) (lf 7748569360841078079544) (lf 4630683653)) (node (lf 31338833174537) (lf 113254932676660) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 122608700719172) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298289549712696230074) (lf 936830091722719252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537246853) (lf 756690501989793816) (lf 909835983359918150) (lf 10537246853)) (node (lf 133053122240658) (lf 1135023662652391508) (lf 133053122240658) (lf 133053122240658)) (node (lf 5839167513) (lf 747672311913824264) (lf 5839167513) (lf 5839167513)) (node (lf 3244301) (lf 7674728331454972461094) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 116556286296088) (lf 46732801155093) (lf 46732801155093)) (node (lf 94902964506261946789871642) (lf 105013293056020) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2007269) (lf 120955406712840) (lf 2007269) (lf 2007269)) (node (lf 3178821) (lf 891810587452260400) (lf 3178821) (lf 3178821))) (node (node (lf 990878240020267148) (lf 819747495453573160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027382981) (lf 14765514800) (lf 14027382981) (lf 14027382981)) (node (lf 16175186128) (lf 909804097522712588) (lf 16175186128) (lf 16175186128)) (node (lf 3277173) (lf 828760194950823986) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4765048839) (lf 6862945479326081286160) (lf 120959432949820) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 1135039055815114804) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 122609103339594) (lf 133605361344659) (lf 133605361344659)) (node (lf 1056891) (lf 990902978628632596) (lf 1056891) (lf 1056891))) (node (node (lf 13892968591) (lf 963862685005709336) (lf 1098989367538319434) (lf 13892968591)) (node (lf 1499191) (lf 860285394489851912) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 936823494652854280) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440925) (lf 91266713714726) (lf 3440925) (lf 3440925))) (node (node (lf 5838921751) (lf 756690507358601244) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 105014500917286) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 7674593209172499939340) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408207) (lf 1098979471933243440) (lf 3408207) (lf 3408207))) (node (node (lf 1826971) (lf 963862687287787560) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 891817741525762098) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 6789149498030877360148) (lf 16309182643) (lf 16309182643)) (node (lf 107212048367632) (lf 7453376416366379712562) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 9740061028098481635332) (lf 79169132593168) (lf 114356457701436) (lf 9740061028098481635332)) (node (lf 91277957943850287122169870) (lf 7896161328929044070458) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 134155184103540) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023615) (lf 1098959680724336660) (lf 2023615) (lf 2023615))) (node (node (lf 114908697059465) (lf 4295393304) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 1098983321566609416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 7305739390291907379208) (lf 138553297944732) (lf 138553297944732)) (node (lf 3244331) (lf 7231952432688632627242) (lf 3244331) (lf 3244331))) (node (node (lf 6107144219) (lf 837755296893321244) (lf 6107144219) (lf 6107144219)) (node (lf 35738221944865) (lf 105014501376038) (lf 35738221944865) (lf 35738221944865)) (node (lf 1126030764498567338) (lf 76972793659404) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3318163) (lf 107759387836464) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 837765196256067630) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 122610311954488) (lf 1695823) (lf 1695823)) (node (lf 138554908754148) (lf 81367887380500) (lf 138554908754148) (lf 138554908754148)) (node (lf 92363272028195) (lf 990907378688475186) (lf 92363272028195) (lf 92363272028195))))) (node (node (node (node (lf 1597573) (lf 116556286296099) (lf 882806689014251576) (lf 1597573)) (node (lf 100616656707719) (lf 100059853537332) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965263) (lf 134155384815676) (lf 7583965263) (lf 7583965263)) (node (lf 8389615707) (lf 7231952420594004721684) (lf 8389615707) (lf 8389615707))) (node (node (lf 11476885643) (lf 9298086833846011674640) (lf 936856481880997956) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 138546787582016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426781003847) (lf 7674512142180183867400) (lf 65426781003847) (lf 65426781003847)) (node (lf 3285391) (lf 9002812839971183280166) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 119852807749656) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 105012756545548) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 882780300735184904) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 909820590465564714) (lf 3359035) (lf 3359035))) (node (node (lf 10478020867438799912972) (lf 783718698434543656) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12027664488512300269574) (lf 105015306240048) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 76972793757708) (lf 1974385) (lf 1974385)) (node (lf 3178861) (lf 115455969345584) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13221568645) (lf 79172890460176) (lf 9002947957855609290808) (lf 13221568645)) (node (lf 57728186064937) (lf 8053588020) (lf 57728186064937) (lf 57728186064937)) (node (lf 102157552558725185994768402) (lf 945864786217418822) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14020102025499227619436) (lf 81371108704276) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5301739535) (lf 927827290380009496) (lf 108858899759174) (lf 5301739535)) (node (lf 31339638579221) (lf 1135026961187274842) (lf 31339638579221) (lf 31339638579221)) (node (lf 991317) (lf 6567806576947399835656) (lf 991317) (lf 991317)) (node (lf 3375377) (lf 9002893904764476096550) (lf 3375377) (lf 3375377))) (node (node (lf 83418980840614172431630340) (lf 117655797940248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 1004411578487455764) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986815079) (lf 666609713886167052) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 97863514603568) (lf 3293509) (lf 3293509))) (node (node (lf 221207) (lf 927833887450071080) (lf 221207) (lf 221207)) (node (lf 13960265924) (lf 7248273456) (lf 13960265924) (lf 13960265924)) (node (lf 1990771) (lf 990906276626694156) (lf 1990771) (lf 1990771)) (node (lf 3187075) (lf 891810587452342322) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 756683910288834576) (lf 936857579513495612) (lf 13355786375)) (node (lf 12550758539) (lf 1080963973643763766) (lf 12550758539) (lf 12550758539)) (node (lf 8929206032956583854226) (lf 120960239263824) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 14093889000144529899582) (lf 990906277163565076) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 26939175854089) (lf 1134999473395925016) (lf 120960238583888) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 122604673794056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 74774038839304) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359007) (lf 882798990016774186) (lf 3359007) (lf 3359007))) (node (node (lf 14429642887) (lf 7822203199355556839452) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 860288695038050342) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196222757368004648) (lf 7231889365801174908940) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162451) (lf 114354578489392) (lf 3162451) (lf 3162451))) (node (node (lf 1564815) (lf 819750793317351470) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 122610311905330) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 747678908983590932) (lf 68727597867061) (lf 68727597867061)) (node (lf 13086654488) (lf 891810589734125618) (lf 13086654488) (lf 13086654488)))) (node (node (node (lf 9731907719) (lf 1134986279256490000) (lf 14764802108) (lf 9731907719)) (node (lf 131403384971431) (lf 1135009369001230394) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 134153237332072) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105473) (lf 765703203097755686) (lf 2105473) (lf 2105473))) (node (node (lf 114909770817673) (lf 131948911951896) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558581) (lf 1004393985764278284) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 990893082218528776) (lf 1827023) (lf 1827023)) (node (lf 3506479) (lf 828755797172748330) (lf 3506479) (lf 3506479))) (node (node (lf 12550643867) (lf 9297996768450533867548) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268019740704) (lf 1098983323579875366) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429788193594314408036) (lf 7231925394598193938444) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473761) (lf 945864778902454320) (lf 3473761) (lf 3473761))) (node (node (lf 319523) (lf 1080959575597252654) (lf 319523) (lf 319523)) (node (lf 12322920481182758551622) (lf 122607895412792) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 138554908639444) (lf 936830091722620948) (lf 138554908639444) (lf 138554908639444)) (node (lf 107214061633582) (lf 120958225317938) (lf 107214061633582) (lf 107214061633582)))))) (node (node (node (node (node (lf 90117) (lf 107214598504502) (lf 909828284765143096) (lf 90117)) (node (lf 1876101) (lf 8855392014166615818286) (lf 1876101) (lf 1876101)) (node (lf 114912858300559) (lf 108864469516348) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986667575) (lf 1098959680723877908) (lf 7986667575) (lf 7986667575))) (node (node (lf 756683911430455428) (lf 7822257235954015617040) (lf 134148204101692) (lf 756683911430455428)) (node (lf 8781505959233624260750) (lf 1080980466318344256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 6789032397843495747592) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056889) (lf 891803990382477350) (lf 1056889) (lf 1056889))) (node (node (lf 936836693155233928) (lf 100063611633688) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023607) (lf 1004400582834143244) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 891787497708158984) (lf 942183) (lf 942183)) (node (lf 3227955) (lf 93465468174378) (lf 3227955) (lf 3227955))) (node (node (lf 14698111115) (lf 1134992876326354972) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 105014769451050) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 7305739392490930634764) (lf 7449731119) (lf 7449731119)) (node (lf 3195235) (lf 120959835652144) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1597587) (lf 702640708586242064) (lf 891813888537444408) (lf 1597587)) (node (lf 1035923583082487942) (lf 100063611633716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965201) (lf 936856487451033668) (lf 7583965201) (lf 7583965201)) (node (lf 16980599003) (lf 990893083023835156) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944059559947) (lf 8855401004873196158992) (lf 9002956971651933814852) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 1080977168320561230) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951430) (lf 747672308155727880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178761) (lf 828753598149492774) (lf 3178761) (lf 3178761))) (node (node (lf 14161436819) (lf 963883575726948376) (lf 14161436819) (lf 14161436819)) (node (lf 12416630952) (lf 860278798225293332) (lf 12416630952) (lf 12416630952)) (node (lf 7315726437) (lf 909801898767892488) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 9002947950159027896362) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 819747494782468136) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165191) (lf 107764957872176) (lf 13893165191) (lf 13893165191)) (node (lf 62129454063665) (lf 882782499758440460) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375473) (lf 7248609328) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 7600761199080276983824) (lf 120958627971128) (lf 13221666949)) (node (lf 11342766217) (lf 116556286296116) (lf 11342766217) (lf 11342766217)) (node (lf 118211795902611) (lf 122608834904134) (lf 118211795902611) (lf 118211795902611)) (node (lf 139105067245789) (lf 990899680093700116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956871) (lf 783718697226534936) (lf 9002947967751213940810) (lf 9731956871)) (node (lf 33538930286613) (lf 860264503768612872) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 765686710423339016) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 990906278371524646) (lf 3195157) (lf 3195157))) (node (node (lf 85771907383428) (lf 138546787581976) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078618) (lf 105013293416468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911047) (lf 666609717644263436) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 891813885987192880) (lf 3293511) (lf 3293511))) (node (node (lf 1319063) (lf 92367030321192) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 860288695843356722) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 945832894810177548) (lf 16846332147) (lf 16846332147)) (node (lf 3506557) (lf 7453367409167124955186) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13356032135) (lf 783705504295010320) (lf 120959835652156) (lf 13356032135)) (node (lf 1053944579064422538) (lf 1135007169977974838) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5704933397) (lf 115461539561554) (lf 5704933397) (lf 5704933397)) (node (lf 2105535) (lf 945837292588253204) (lf 2105535) (lf 2105535))) (node (node (lf 44533509398537) (lf 954858784151683096) (lf 1098999269451268178) (lf 44533509398537)) (node (lf 101717107859607) (lf 1004413776705437704) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 7674647250169005228040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 93465736511530) (lf 3162407) (lf 3162407))) (node (node (lf 31337759285257) (lf 837755296490618908) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 1004410480183771174) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 76969840869388) (lf 7315742763) (lf 7315742763)) (node (lf 3539287) (lf 134148203708464) (lf 3539287) (lf 3539287))) (node (node (lf 2214830097) (lf 95665565106222) (lf 2214830097) (lf 2214830097)) (node (lf 5033730061) (lf 105015708975160) (lf 5033730061) (lf 5033730061)) (node (lf 112434676557187077582258228) (lf 7453250299084138692628) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 116553869975576) (lf 909824988243640370) (lf 116553869975576) (lf 116553869975576))))) (node (node (node (node (lf 155655) (lf 116561319460928) (lf 101162318004280) (lf 155655)) (node (lf 88858040197222780681601030) (lf 963865985822670894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297806) (lf 122609640030268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781943) (lf 7305712375291212873748) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033517067) (lf 963849490866372624) (lf 7674755369545411149892) (lf 5033517067)) (node (lf 35737416622097) (lf 117655797940288) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364884) (lf 990868892962357256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1056833) (lf 91266444820518) (lf 1056833) (lf 1056833))) (node (node (lf 1812111379) (lf 963872580610506776) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542185) (lf 882810539720867852) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892581) (lf 120955406352392) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 882798992432857130) (lf 3506485) (lf 3506485))) (node (node (lf 33537051025429) (lf 954848890963263516) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 945860936517435434) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 990893082486964236) (lf 16175194287) (lf 16175194287)) (node (lf 3342691) (lf 945870276460675120) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630585349) (lf 837748699420622864) (lf 909828286778523704) (lf 4630585349)) (node (lf 31339370061863) (lf 1080966172666970164) (lf 31339370061863) (lf 31339370061863)) (node (lf 16174948497) (lf 107764958167108) (lf 16174948497) (lf 16174948497)) (node (lf 16846250203) (lf 882786895388966932) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537246859) (lf 1080943083460100112) (lf 107759388131396) (lf 10537246859)) (node (lf 133603213598867) (lf 981901275053113428) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 7453232278088559411208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 91266444918822) (lf 3293449) (lf 3293449))) (node (node (lf 29138736029715) (lf 963886874261880856) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515688) (lf 860285395295158292) (lf 1515688) (lf 1515688)) (node (lf 7315693637) (lf 936823496532164616) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 828760191729549360) (lf 3506497) (lf 3506497))) (node (node (lf 8117288054694580748428) (lf 1080956277062271016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486173319) (lf 114362027737136) (lf 127007486173319) (lf 127007486173319)) (node (lf 111225898279994892218925104) (lf 7674755338759085572108) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539313) (lf 7231952437086679138354) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1543577607) (lf 9297861653864642740240) (lf 1098979471933669432) (lf 1543577607)) (node (lf 1400875) (lf 1080983764853276724) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 945866985240674378) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468946140) (lf 891794097059708948) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 13892706443) (lf 92363272028184) (lf 120959835930698) (lf 13892706443)) (node (lf 11363464596172608782356) (lf 860278797419986952) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1558312547386998810) (lf 882780298319101960) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3424537) (lf 9002956955159259398182) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747780) (lf 756690503600504860) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738222026781) (lf 1098983322371915796) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 6789149493632830849036) (lf 15503777959) (lf 15503777959)) (node (lf 3375437) (lf 120958627545136) (lf 3375437) (lf 3375437))) (node (node (lf 1269911) (lf 954855488033030184) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 882803388063408178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 1098955282677825548) (lf 16577880243) (lf 16577880243)) (node (lf 3441023) (lf 882803390479368242) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79790579942186610048679940) (lf 783705508053106704) (lf 945870276460675132) (lf 79790579942186610048679940)) (node (lf 26941189349415) (lf 1080966172667019322) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433477) (lf 14765514856) (lf 7852433477) (lf 7852433477)) (node (lf 2056383) (lf 120956212051988) (lf 2056383) (lf 2056383))) (node (node (lf 82209907429036952849055752) (lf 1135002771930857496) (lf 134155183489128) (lf 82209907429036952849055752)) (node (lf 135801968418983) (lf 105012488110088) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053717661) (lf 9002812823478508863496) (lf 139103053717661) (lf 139103053717661)) (node (lf 3424553) (lf 7453286339975785627690) (lf 3424553) (lf 3424553))) (node (node (lf 84626873552489231146975240) (lf 1080949679992504348) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 1004418176765280294) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 936825693676109836) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 945863679390810160) (lf 3391835) (lf 3391835))) (node (node (lf 4362346521) (lf 837765192497971246) (lf 4362346521) (lf 4362346521)) (node (lf 7315529741) (lf 1004413779926663224) (lf 7315529741) (lf 7315529741)) (node (lf 139104664576213) (lf 9002776801278559600660) (lf 139104664576213) (lf 139104664576213)) (node (lf 13087211544) (lf 936846586007912498) (lf 13087211544) (lf 13087211544))))) (node (node (node (node (lf 1106053) (lf 13087211584) (lf 7674728341350577111096) (lf 1106053)) (node (lf 100617059377319) (lf 9298239972726016966702) (lf 100617059377319) (lf 100617059377319)) (node (lf 663631) (lf 12818677820) (lf 663631) (lf 663631)) (node (lf 8121131065) (lf 801722104512135188) (lf 8121131065) (lf 8121131065))) (node (node (lf 13624254603) (lf 7896134284241535614992) (lf 9002920942854914785348) (lf 13624254603)) (node (lf 62126769446953) (lf 1135026961187029056) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 666607514862911496) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 7305712385186817523750) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 113254932676632) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 1004413776973873164) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925351) (lf 7453367386077380771848) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 7748542331546732412970) (lf 3506487) (lf 3506487))) (node (node (lf 10478020867438799962132) (lf 1134992876326813724) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1026937276495052932) (lf 105014769844266) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 882782497342455820) (lf 16040911023) (lf 16040911023)) (node (lf 3260777) (lf 1098992666072973360) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9463472261) (lf 963849490866044944) (lf 990906279579484216) (lf 9463472261)) (node (lf 57728185999399) (lf 116553870213172) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227757764691) (lf 1098986074036666436) (lf 63227757764691) (lf 63227757764691)) (node (lf 2072701) (lf 945837291111677972) (lf 2072701) (lf 2072701))) (node (node (lf 702640716170477700) (lf 783712100156669976) (lf 936857581124190278) (lf 702640716170477700)) (node (lf 133053390676114) (lf 981902374564741206) (lf 133053390676114) (lf 133053390676114)) (node (lf 991319) (lf 747672312182259720) (lf 991319) (lf 991319)) (node (lf 3260685) (lf 7748515307749944885286) (lf 3260685) (lf 3260685))) (node (node (lf 46732801187861) (lf 1135023662652096536) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 122605479100436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876165) (lf 120955406745608) (lf 1876165) (lf 1876165)) (node (lf 3195205) (lf 936846584397054000) (lf 3195205) (lf 3195205))) (node (node (lf 990879889489035404) (lf 819747499211669544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277897) (lf 14967078960) (lf 13356277897) (lf 13356277897)) (node (lf 140753663541456) (lf 909804097791148044) (lf 140753663541456) (lf 140753663541456)) (node (lf 3309941) (lf 828760195219259442) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9597689991) (lf 756683906530738192) (lf 107759119401020) (lf 9597689991)) (node (lf 12550791339) (lf 138546787582004) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056162730178) (lf 111063493083210) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1056879) (lf 909808495569223700) (lf 1056879) (lf 1056879))) (node (node (lf 7600842263877932630150) (lf 981877083783626776) (lf 945870277937086544) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1004400582565707784) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 945830694041813000) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473693) (lf 1098969576328986662) (lf 3473693) (lf 3473693))) (node (node (lf 12282159251) (lf 9297915703657241051164) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 122606686961702) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044900) (lf 747674510937079820) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457359) (lf 107756703416368) (lf 3457359) (lf 3457359))) (node (node (lf 1237135) (lf 1080956277599633448) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 1004411580500721714) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056519836713138) (lf 747678906030800916) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107212852920344) (lf 7674737345251296985138) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 9740061028098951421958) (lf 954842291477315600) (lf 1098992666072973372) (lf 9740061028098951421958)) (node (lf 91277957943850287122137102) (lf 954865383637680186) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 134155385667700) (lf 121510330785989) (lf 121510330785989)) (node (lf 1958111) (lf 1098959680724369428) (lf 1958111) (lf 1958111))) (node (node (lf 88520417976457) (lf 113254932578328) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 1099000913752653832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297895580) (lf 7453313342881852227592) (lf 138553297895580) (lf 138553297895580)) (node (lf 3309867) (lf 7453313361573549899818) (lf 3309867) (lf 3309867))) (node (node (lf 6107389979) (lf 7822257242551085383708) (lf 6107389979) (lf 6107389979)) (node (lf 70922862567473) (lf 122606687420454) (lf 70922862567473) (lf 70922862567473)) (node (lf 68727060930667) (lf 76973062094860) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375457) (lf 1098986069003108400) (lf 3375457) (lf 3375457))) (node (node (lf 532513) (lf 927837185984954414) (lf 532513) (lf 532513)) (node (lf 44535523139655) (lf 105015709335608) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554908754132) (lf 882786895388868628) (lf 138554908754132) (lf 138554908754132)) (node (lf 92363473551400) (lf 945853785262669874) (lf 92363473551400) (lf 92363473551400))))) (node (node (node (node (lf 1138823) (lf 116561319755860) (lf 882806689282687032) (lf 1138823)) (node (lf 127005875314855) (lf 954863182198259764) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465169) (lf 891820491177246788) (lf 5436465169) (lf 5436465169)) (node (lf 8389615675) (lf 7305739396888977145876) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624369291) (lf 7896161305839299887120) (lf 9002947964452679057476) (lf 13624369291)) (node (lf 11216124835161333628944) (lf 8855392031758801862734) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 47834326425623) (lf 666607518621007880) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 7231952430489609371686) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 131948912050200) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 122604942589964) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 882780301003620360) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 9002920928561263624234) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 7822203205952626606120) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 122607492284464) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856946281) (lf 76973062193164) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195245) (lf 1098993765584617520) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10000375941) (lf 1134986279256260624) (lf 945857083797553208) (lf 10000375941)) (node (lf 57727649128457) (lf 138546787123252) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438002440724053245970) (lf 1004418178912763974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020102025499227619388) (lf 1098959680723976212) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5301723147) (lf 954848888546885656) (lf 1098987168515031110) (lf 5301723147)) (node (lf 64325255864371) (lf 1135039055815180400) (lf 64325255864371) (lf 64325255864371)) (node (lf 696345) (lf 6789167505832317108232) (lf 696345) (lf 696345)) (node (lf 3457297) (lf 9002902911963730853926) (lf 3457297) (lf 3457297))) (node (node (lf 83418980840616371454885892) (lf 1135024762163740696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 1004413777510744084) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 6789068428839538032652) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 97863783039024) (lf 3342661) (lf 3342661))) (node (node (lf 221199) (lf 954855485616947240) (lf 221199) (lf 221199)) (node (lf 114362498449544) (lf 12818677808) (lf 114362498449544) (lf 114362498449544)) (node (lf 7852679251) (lf 936825695286984716) (lf 7852679251) (lf 7852679251)) (node (lf 3219847) (lf 120958224924722) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 9297915697060171284496) (lf 120959567183932) (lf 11208351879)) (node (lf 15772115115) (lf 100063611715638) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 122610312151120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105595) (lf 936830093333495828) (lf 2105595) (lf 2105595))) (node (node (lf 26939175837705) (lf 95661001654296) (lf 114356457898064) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 882810539452432392) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 1098953083654111240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440927) (lf 891806189405732906) (lf 3440927) (lf 3440927))) (node (node (lf 14429905047) (lf 8855220867485170778140) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 1004403883113906214) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860044840) (lf 7674611223571009454092) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195219) (lf 115454224334896) (lf 3195219) (lf 3195219))) (node (node (lf 1826959) (lf 837765192095268910) (lf 1826959) (lf 1826959)) (node (lf 5436432453) (lf 105015306682418) (lf 5436432453) (lf 5436432453)) (node (lf 66528305913909) (lf 747678909252026388) (lf 66528305913909) (lf 66528305913909)) (node (lf 107214597963800) (lf 9002902918560800620594) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 11342520455) (lf 819734301314039824) (lf 14764834876) (lf 11342520455)) (node (lf 855780147877691534) (lf 1080977167783411776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 134153237332076) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658067577) (lf 801731996492890150) (lf 8658067577) (lf 8658067577))) (node (node (lf 720655664502898824) (lf 8053489688) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813337) (lf 860280996711710732) (lf 31339772813337) (lf 31339772813337)) (node (lf 193522637078560) (lf 828737105206640648) (lf 193522637078560) (lf 193522637078560)) (node (lf 3211569) (lf 882798990016872490) (lf 3211569) (lf 3211569))) (node (node (lf 14698127515) (lf 954848888547180572) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 1099000915765919782) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 801717706734059532) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 120959567183920) (lf 3490145) (lf 3490145))) (node (node (lf 352291) (lf 95665565204526) (lf 352291) (lf 352291)) (node (lf 12322920481182758551566) (lf 1098983324787834936) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023543) (lf 945837291111579668) (lf 2023543) (lf 2023543)) (node (lf 13086752820) (lf 1098999267303784498) (lf 13086752820) (lf 13086752820)))))) (node (node (node (node (node (lf 155653) (lf 107214866481210) (lf 936849882932019256) (lf 155653)) (node (lf 15302197380) (lf 954858786567913518) (lf 15302197380) (lf 15302197380)) (node (lf 131405666967751) (lf 122608834625596) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880279) (lf 6789203541226405904404) (lf 16577880279) (lf 16577880279))) (node (node (lf 1138699) (lf 8855274904083629555728) (lf 891820485338775620) (lf 1138699)) (node (lf 35737416622121) (lf 116556286296128) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470204565) (lf 630578718649188360) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658034753) (lf 936839987327270950) (lf 8658034753) (lf 8658034753))) (node (node (lf 936836693155217544) (lf 102258876825624) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772715033) (lf 860288693293219852) (lf 31339772715033) (lf 31339772715033)) (node (lf 942187) (lf 909801896486076424) (lf 942187) (lf 942187)) (node (lf 3309875) (lf 93465736609834) (lf 3309875) (lf 3309875))) (node (node (lf 14698373275) (lf 7896134290838605381660) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 122606955495466) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 7453313345080875483148) (lf 16175194347) (lf 16175194347)) (node (lf 3228003) (lf 111057654333488) (lf 3228003) (lf 3228003)))) (node (node (node (lf 873778601320824964) (lf 756683904919994384) (lf 9002902921859335503928) (lf 873778601320824964)) (node (lf 1035927981128999046) (lf 1135007169977434164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965201) (lf 1004418178778546244) (lf 7583965201) (lf 7583965201)) (node (lf 16980598971) (lf 828743702276407316) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946296333) (lf 963849493148254224) (lf 120959433244740) (lf 1946296333)) (node (lf 102816619585683) (lf 9298239990318203011150) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 6789149491433807593480) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 882796790993616934) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 1080977167783411736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515702) (lf 1004393986301149204) (lf 1515702) (lf 1515702)) (node (lf 7852597349) (lf 7748569334452799012872) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 945849387216158762) (lf 3375425) (lf 3375425))) (node (node (lf 121506840682637) (lf 837761893560385576) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503909063) (lf 122608700391472) (lf 15503909063) (lf 15503909063)) (node (lf 111225344864161882050265136) (lf 882782500026875916) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3457393) (lf 134148204068912) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1613957) (lf 7822122127965194256400) (lf 1098999267706437688) (lf 1613957)) (node (lf 101716168335497) (lf 1135023662652096564) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361361107) (lf 122608834936902) (lf 133605361361107) (lf 133605361361107)) (node (lf 141304224719069) (lf 882786897804951572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745239183) (lf 92362466721816) (lf 945866979402203210) (lf 11745239183)) (node (lf 64325524332597) (lf 1004379691844468744) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072694859) (lf 801715503818473480) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277077) (lf 936839988938145830) (lf 3277077) (lf 3277077))) (node (node (lf 116558702747794) (lf 6420223628153316507676) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126004372998013082) (lf 122605479460884) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 666609717912698892) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 909828284765110320) (lf 3342663) (lf 3342663))) (node (node (lf 1319055) (lf 1134999473396121640) (lf 1319055) (lf 1319055)) (node (lf 6107553867) (lf 1004403883919212594) (lf 6107553867) (lf 6107553867)) (node (lf 16443662547) (lf 120955675148300) (lf 16443662547) (lf 16443662547)) (node (lf 3539325) (lf 7674728338052042227762) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7305658333200028598407) (lf 7822203192758487072784) (lf 111057654333500) (lf 7305658333200028598407)) (node (lf 1400973) (lf 927843783054721082) (lf 1400973) (lf 1400973)) (node (lf 64327135158341) (lf 122609640210514) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056439) (lf 945837292856688660) (lf 2056439) (lf 2056439))) (node (node (lf 82209907356971112272592904) (lf 963865983540641816) (lf 115455969525842) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 945860934235734024) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 7748434226463977652232) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211559) (lf 1098971775351783466) (lf 3211559) (lf 3211559))) (node (node (lf 1677893641) (lf 85766202359836) (lf 1677893641) (lf 1677893641)) (node (lf 516151) (lf 1004411579695415334) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 882782497342357516) (lf 7181262891) (lf 7181262891)) (node (lf 3277145) (lf 891820483057057840) (lf 3277145) (lf 3277145))) (node (node (lf 4362346525) (lf 1135002771930906670) (lf 4362346525) (lf 4362346525)) (node (lf 7315480589) (lf 122607895019576) (lf 7315480589) (lf 7315480589)) (node (lf 112434528969722038816768052) (lf 7674611227969055965204) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 116561319460888) (lf 9002920932959310135346) (lf 116561319460888) (lf 116561319460888))))) (node (node (node (node (lf 155659) (lf 117660831105088) (lf 1098979471933276216) (lf 155659)) (node (lf 88859811120685952419553314) (lf 8855419035764380090414) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125265038) (lf 14765514812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577650871) (lf 7674647256766074994708) (lf 16577650871) (lf 16577650871))) (node (node (lf 9597722763) (lf 1080943082922835984) (lf 990902981849858116) (lf 9597722763)) (node (lf 62126769446959) (lf 1135024762163740736) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098995421161226388) (lf 630578721601978376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249050865) (lf 91266713255974) (lf 17249050865) (lf 17249050865))) (node (node (lf 3422724115) (lf 1080966172666970136) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 1004410478438940684) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 74773770502152) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 882798992701292586) (lf 3359031) (lf 3359031))) (node (node (lf 33537050976269) (lf 9298113862040845713436) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 120959098241066) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 828739304229896204) (lf 16040943823) (lf 16040943823)) (node (lf 3178857) (lf 120960238354480) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409392645) (lf 79169132363792) (lf 909828287046959160) (lf 1409392645)) (node (lf 26940786663433) (lf 102262634922036) (lf 26940786663433) (lf 26940786663433)) (node (lf 131955422773392) (lf 122608700686404) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846250171) (lf 891794094777925652) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731940485) (lf 9298239956233342550032) (lf 1098986069003403332) (lf 9731940485)) (node (lf 102266796662930) (lf 1080980466855444564) (lf 102266796662930) (lf 102266796662930)) (node (lf 712789) (lf 7748380183268449107976) (lf 712789) (lf 712789)) (node (lf 3326217) (lf 91266713354278) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 981901273039798296) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1004400583371014164) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 97860561813552) (lf 3522881) (lf 3522881))) (node (node (lf 990879889489084564) (lf 92367030222888) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023044231) (lf 115461539381296) (lf 127008023044231) (lf 127008023044231)) (node (lf 140753663541456) (lf 7748542315054057996300) (lf 140753663541456) (lf 140753663541456)) (node (lf 3178869) (lf 7305739413381651562546) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2617319431) (lf 6420223621556246741008) (lf 909834881834975292) (lf 2617319431)) (node (lf 32438747488267) (lf 119854821228596) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 122610312101962) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105000128732) (lf 9002902902068126203924) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11745222791) (lf 927833887449874456) (lf 111057923014730) (lf 11745222791)) (node (lf 11363716799950966136882) (lf 1004393985495842824) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12765696388194831515674) (lf 891787497708060680) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375389) (lf 120957419978790) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 7822176177757792567324) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 1099000914557960212) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108016365720617126) (lf 7231871351402665394188) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457357) (lf 101162049536048) (lf 3457357) (lf 3457357))) (node (node (lf 1269903) (lf 9298113868637915480104) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 882810542271004722) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 1098955282677858316) (lf 16846315731) (lf 16846315731)) (node (lf 3506559) (lf 882803390747803698) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9739988966106397196292) (lf 9297942718657935556624) (lf 120960238354492) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 102262634971194) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704818709) (lf 14967079016) (lf 5704818709) (lf 5704818709)) (node (lf 2023663) (lf 1098999265290518548) (lf 2023663) (lf 2023663))) (node (node (lf 79724190736521) (lf 100059182432280) (lf 134155183489132) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 122604674154504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944788) (lf 828737102253850632) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162411) (lf 7674647268860702900266) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 85769960456220) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 120959098208294) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 945832893065068556) (lf 16846250155) (lf 16846250155)) (node (lf 3473755) (lf 120959432949808) (lf 3473755) (lf 3473755))) (node (node (lf 270361) (lf 7822257252446690033710) (lf 270361) (lf 270361)) (node (lf 7315431437) (lf 945860937456959544) (lf 7315431437) (lf 7315431437)) (node (lf 139104664461525) (lf 801722100888240148) (lf 139104664461525) (lf 139104664461525)) (node (lf 138551552344088) (lf 936846586276347954) (lf 138551552344088) (lf 138551552344088))))) (node (node (node (node (lf 1138821) (lf 138551552344128) (lf 7748515317645549535288) (lf 1138821)) (node (lf 96218610196615) (lf 1135002771931463726) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965263) (lf 14966161468) (lf 7583965263) (lf 7583965263)) (node (lf 8121032761) (lf 9002812830075578630164) (lf 8121032761) (lf 8121032761))) (node (node (lf 11476787339) (lf 8855364976076177129488) (lf 990906280384790596) (lf 11476787339)) (node (lf 62125695639569) (lf 131949449314368) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839151175) (lf 6789068426640514777096) (lf 5839151175) (lf 5839151175)) (node (lf 3195139) (lf 7674647266661679644710) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 116553870213144) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 1004418175020449804) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 7674728314962298044424) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 990902980105027626) (lf 3522871) (lf 3522871))) (node (node (lf 10478020867438799962124) (lf 783718697629237288) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 1098983323848310826) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 909804095509331980) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 120960372588592) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000343173) (lf 981863889643962384) (lf 936849884542795832) (lf 10000343173)) (node (lf 57727112241161) (lf 119852807749684) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 1099000917779185732) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727732084845) (lf 120956211658772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1171471) (lf 85765396856856) (lf 945864780378947654) (lf 1171471)) (node (lf 1089973376620322962) (lf 1080981566367072342) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 712729) (lf 9002758780282980319240) (lf 712729) (lf 712729)) (node (lf 3293453) (lf 882796793409601574) (lf 3293453) (lf 3293453))) (node (node (lf 83418980732527781374738436) (lf 981902372551442456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 1004410478975811604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 74774039298056) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 945853783786012720) (lf 3227973) (lf 3227973))) (node (node (lf 270363) (lf 837761893963087912) (lf 270363) (lf 270363)) (node (lf 14027382921) (lf 12818645040) (lf 14027382921) (lf 14027382921)) (node (lf 140753663541456) (lf 9002920912068589207564) (lf 140753663541456) (lf 140753663541456)) (node (lf 3252619) (lf 9002839868166017318962) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 7822176171160722800656) (lf 107759387836476) (lf 10134560903)) (node (lf 11745452171) (lf 837769590544482358) (lf 11745452171) (lf 11745452171)) (node (lf 8043744303020015894674) (lf 122609103372362) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007735) (lf 909808495837659156) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1080956277062172696) (lf 945870278205522000) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 860288693024784392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 120955406254088) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 1098969576329019430) (lf 3490077) (lf 3490077))) (node (node (lf 14429642899) (lf 783712100559470620) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 860285396503117862) (lf 35738221977629) (lf 35738221977629)) (node (lf 108807751488355205487820840) (lf 747674511205515276) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490127) (lf 108856349261872) (lf 3490127) (lf 3490127))) (node (node (lf 1564823) (lf 9298239969427482083368) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 1004418177570586674) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007157) (lf 7231871355800711905300) (lf 2007157) (lf 2007157)) (node (lf 107213658325016) (lf 7748524321546269409330) (lf 107213658325016) (lf 107213658325016)))) (node (node (node (lf 9740061028098951421956) (lf 1080943082922737680) (lf 120960372588604) (lf 9740061028098951421956)) (node (lf 91277957943849737030778894) (lf 9298113878533520130106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206611) (lf 12818677864) (lf 134705007206611) (lf 134705007206611)) (node (lf 1958079) (lf 765703199339659302) (lf 1958079) (lf 1958079))) (node (node (lf 114908697043081) (lf 116553870114840) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 1004384090159480844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 7674674271766769500168) (lf 1827035) (lf 1827035)) (node (lf 3326251) (lf 7674674290458467172394) (lf 3326251) (lf 3326251))) (node (node (lf 10537361555) (lf 8855274910680699322396) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 105014501408806) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389533805) (lf 1098955282677366796) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 909835981346619440) (lf 3408225) (lf 3408225))) (node (node (lf 10805813393) (lf 954858784151830574) (lf 10805813393) (lf 10805813393)) (node (lf 61028197556295) (lf 122607895380024) (lf 61028197556295) (lf 61028197556295)) (node (lf 134706416615636) (lf 891794094777827348) (lf 134706416615636) (lf 134706416615636)) (node (lf 107213658521640) (lf 9002956961756329164850) (lf 107213658521640) (lf 107213658521640))))) (node (node (node (node (lf 1204359) (lf 117655797940259) (lf 9002893914660080746552) (lf 1204359)) (node (lf 100617059360903) (lf 963870381587218484) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255135803) (lf 7453313349478921994260) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624500363) (lf 8855391997673941401616) (lf 990907379896434756) (lf 13624500363)) (node (lf 1466419) (lf 954876378753957966) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 666607518889443336) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326211) (lf 7305739406784581795878) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 8053587992) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 105012756578316) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990851) (lf 891787499989942280) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 990906278639960106) (lf 3506491) (lf 3506491))) (node (node (lf 121506572230805) (lf 8855220874082240544808) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 105015708942384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722695761) (lf 7453367388276404027404) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244397) (lf 14764802096) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155205) (lf 6420169578360718196752) (lf 945857084065988664) (lf 1155205)) (node (lf 57728185999369) (lf 1080977167783411764) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 120959568175174) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227553852) (lf 7453367392674450538516) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5301723143) (lf 963856087935844376) (lf 990906280787443786) (lf 5301723143)) (node (lf 33538661834773) (lf 122604942254092) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120868889) (lf 765686707470549000) (lf 8120868889) (lf 8120868889)) (node (lf 3490065) (lf 7674755353052736733222) (lf 3490065) (lf 3490065))) (node (node (lf 83418980840616371656237060) (lf 119854821228568) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001260109979) (lf 945860935041040404) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 666609714691473420) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 1098976173398310960) (lf 3162439) (lf 3162439))) (node (node (lf 516123) (lf 963862685005905960) (lf 516123) (lf 516123)) (node (lf 13289160840) (lf 14966161456) (lf 13289160840) (lf 13289160840)) (node (lf 7852679219) (lf 936825695555420172) (lf 7852679219) (lf 7852679219)) (node (lf 3375485) (lf 97863514685490) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355835527) (lf 783705503489703952) (lf 108858631045180) (lf 13355835527)) (node (lf 15771984011) (lf 1135007169977516086) (lf 15771984011) (lf 15771984011)) (node (lf 1744981) (lf 122609505992784) (lf 1744981) (lf 1744981)) (node (lf 2105591) (lf 936830093601931284) (lf 2105591) (lf 2105591))) (node (node (lf 44531361882121) (lf 837765192095219736) (lf 1098992666073170000) (lf 44531361882121)) (node (lf 101717107957927) (lf 1004410478170505224) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 7231925392399170682888) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473695) (lf 909820588183650346) (lf 3473695) (lf 3473695))) (node (node (lf 1677910037) (lf 783712105122873372) (lf 1677910037) (lf 1677910037)) (node (lf 11658900736126696767540) (lf 105014501015590) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 13282196226605860028456) (lf 765688909715030028) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277139) (lf 14764441648) (lf 3277139) (lf 3277139))) (node (node (lf 8191210140627507527822) (lf 95661807009838) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315529803) (lf 105015306715186) (lf 7315529803) (lf 7315529803)) (node (lf 68727329169461) (lf 9002758786880050085908) (lf 68727329169461) (lf 68727329169461)) (node (lf 107214866432024) (lf 7674755359649806499890) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 92918464454789) (lf 7822239221555506102288) (lf 134155183489084) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 113257751363648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 134155384815724) (lf 134704470319253) (lf 134704470319253)) (node (lf 8658067569) (lf 828753594659766310) (lf 8658067569) (lf 8658067569))) (node (node (lf 7674566190327676371080) (lf 138546787024920) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279136309) (lf 1004396184787566604) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 828737105475076104) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 909820588183748650) (lf 3244337) (lf 3244337))) (node (node (lf 12550627475) (lf 963856087936139292) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 105014769352746) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 9002812825677532119052) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 108858899480624) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 1135002771931004974) (lf 417827) (lf 417827)) (node (lf 12322920481182758518798) (lf 1099000916973879352) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121147479) (lf 120956211560468) (lf 8121147479) (lf 8121147479)) (node (lf 13087211572) (lf 1098976173398753330) (lf 13087211572) (lf 13087211572)))))) (node (node (node (node (node (lf 286725) (lf 107214866939962) (lf 120958627577912) (lf 286725)) (node (lf 1368103) (lf 9298113871936450363438) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 122609103093820) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880247) (lf 801722101559345172) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885787659) (lf 9297996761853464100880) (lf 891820485607211076) (lf 2885787659)) (node (lf 26941189333009) (lf 1135023662652096576) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653364932) (lf 7231754255613330292744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056881) (lf 945847186716229670) (lf 1056881) (lf 1056881))) (node (node (lf 1204243) (lf 927843783054671896) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 1004403881369075724) (lf 66524279136297) (lf 66524279136297)) (node (lf 942115) (lf 936823494652952584) (lf 942115) (lf 942115)) (node (lf 3375413) (lf 7453367404769078444074) (lf 3375413) (lf 3375413))) (node (node (lf 8043618171440365453450) (lf 8855364982673246896156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 882810541734133802) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 7674674273965792755724) (lf 16175194343) (lf 16175194343)) (node (lf 3260771) (lf 111057922768944) (lf 3260771) (lf 3260771)))) (node (node (node (lf 872488965) (lf 783705503086870544) (lf 7674755362948341383224) (lf 872488965)) (node (lf 1035927981531652230) (lf 102258876825652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174948559) (lf 122610312052804) (lf 16174948559) (lf 16174948559)) (node (lf 16846315739) (lf 828743702544842772) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887580933094851559428) (lf 8855419019271705673744) (lf 120959433277508) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 1135020364117508174) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 747672308961034248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 936839987327369254) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 113257751363608) (lf 1220629) (lf 1220629)) (node (lf 12416630952) (lf 860280997248581652) (lf 12416630952) (lf 12416630952)) (node (lf 7047258181) (lf 990906276358258696) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 120957688447018) (lf 3408193) (lf 3408193))) (node (node (lf 121506572181645) (lf 92363272126504) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430036103) (lf 122608834625584) (lf 14430036103) (lf 14430036103)) (node (lf 111225898279995991998988336) (lf 9002893890470824935436) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3482023) (lf 134148204101680) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 8855139796094808195088) (lf 101162318364728) (lf 1105927)) (node (lf 12416524425) (lf 1080981565829988404) (lf 12416524425) (lf 12416524425)) (node (lf 120410819158163) (lf 1098987173548294214) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153060609606975708) (lf 882786898073387028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892722831) (lf 819747494782369816) (lf 945866979670638666) (lf 13892722831)) (node (lf 64325255864341) (lf 860268901815189512) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033349713947) (lf 828737101985349640) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293461) (lf 936839989206581286) (lf 3293461) (lf 3293461))) (node (node (lf 116558232961156) (lf 756690502795198492) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 105013293449236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 9002677717688710758412) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 936849882931986480) (lf 3162443) (lf 3162443))) (node (node (lf 1564833) (lf 927833890268758056) (lf 1564833) (lf 1564833)) (node (lf 5302214667) (lf 105015306321970) (lf 5302214667) (lf 5302214667)) (node (lf 16443662515) (lf 120955675181068) (lf 16443662515) (lf 16443662515)) (node (lf 3359103) (lf 7748515314347014651954) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 7895990169053459496976) (lf 111057922768956) (lf 1122313)) (node (lf 1392780) (lf 954865381221597242) (lf 1392780) (lf 1392780)) (node (lf 46734814781461) (lf 1098993770618060882) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056431) (lf 9002956945263654748180) (lf 2056431) (lf 2056431))) (node (node (lf 82209907429036952849072140) (lf 1080959575597105176) (lf 1098993765584797778) (lf 82209907429036952849072140)) (node (lf 135802102669463) (lf 120959097962504) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733455517) (lf 990889783683596296) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227943) (lf 7231925411090868355114) (lf 3227943) (lf 3227943))) (node (node (lf 3825410069) (lf 954848888547082268) (lf 3825410069) (lf 3825410069)) (node (lf 516143) (lf 1004413778718703654) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 891789696731316236) (lf 16040943819) (lf 16040943819)) (node (lf 3293529) (lf 909834881834975280) (lf 3293529) (lf 3293529))) (node (node (lf 270365) (lf 819750793988456494) (lf 270365) (lf 270365)) (node (lf 7315529797) (lf 891817741928415288) (lf 7315529797) (lf 7315529797)) (node (lf 112434676543674628493180980) (lf 765693307493105684) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 117660831105048) (lf 7748569357542543196210) (lf 117660831105048) (lf 117660831105048))))) (node (node (node (node (lf 286739) (lf 119859854393408) (lf 7305793459875714990136) (lf 286739)) (node (lf 88859811084653856798556166) (lf 981880384332185646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 14967078972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131113) (lf 7748434233061047418900) (lf 8121131113) (lf 8121131113))) (node (node (lf 10403029131) (lf 79172890787856) (lf 909834883848290372) (lf 10403029131)) (node (lf 62125695688721) (lf 1080983764853276736) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002017000365523092) (lf 630578721870413832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249042672) (lf 1098969576328527910) (lf 17249042672) (lf 17249042672))) (node (node (lf 5570207763) (lf 102262634922008) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 1004411577950584844) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 74774038937608) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 7453376411968333201450) (lf 3408183) (lf 3408183))) (node (node (lf 85835946946058649289785356) (lf 1080949680529866780) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15369674949) (lf 122610311839786) (lf 15369674949) (lf 15369674949)) (node (lf 16040943791) (lf 828739304498331660) (lf 16040943791) (lf 16040943791)) (node (lf 3211625) (lf 114356189265968) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630618117) (lf 927820693310210064) (lf 9002920936257845018680) (lf 4630618117)) (node (lf 57727649128487) (lf 1135009369000722484) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 107764958199876) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 909808493555843092) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537279629) (lf 1134986279257047056) (lf 1098986069003436100) (lf 10537279629)) (node (lf 133053390700723) (lf 9298239993616737894484) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120885333) (lf 990883186613731336) (lf 8120885333) (lf 8120885333)) (node (lf 3178765) (lf 7453367402570055188518) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 1080980466318344216) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 860288693830090772) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 945830695518486536) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 882803388063301680) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 1134999473396023336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 122609640030256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17181843694) (lf 990902978091761676) (lf 17181843694) (lf 17181843694)) (node (lf 3195253) (lf 7674674294856513683506) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4764803079) (lf 756683905725431824) (lf 936856480001851452) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 131949449314356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 111063493050442) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754468896988) (lf 7674755343157132083220) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 13892706439) (lf 954855485616750616) (lf 1098989367538286666) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 122604673695752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439179) (lf 909801896485978120) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391773) (lf 120957420011558) (lf 3391773) (lf 3391773))) (node (node (lf 3691175955) (lf 8855193845887406506012) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504349) (lf 1004396186532397094) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500754985) (lf 7305658327697637818380) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359055) (lf 101162317971504) (lf 3359055) (lf 3359055))) (node (node (lf 1564827) (lf 8855401018067335692328) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 1004410480989077554) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 747678905225494548) (lf 16846315699) (lf 16846315699)) (node (lf 107212047908880) (lf 9002893911361545863218) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 9740061023700435124228) (lf 837748699420852240) (lf 114356189265980) (lf 9740061023700435124228)) (node (lf 91276186993368266130636814) (lf 1135009369000771642) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7852433429) (lf 14967079020) (lf 7852433429) (lf 7852433429)) (node (lf 2023647) (lf 81371109064724) (lf 2023647) (lf 2023647))) (node (node (lf 114908697059469) (lf 102258474123288) (lf 134148204101736) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 105012488142856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510666338460) (lf 7231952413996934955016) (lf 121510666338460) (lf 121510666338460)) (node (lf 3195179) (lf 9002812842170206535722) (lf 3195179) (lf 3195179))) (node (node (lf 3959660571) (lf 1134992876326256668) (lf 3959660571) (lf 3959660571)) (node (lf 35738222010417) (lf 122610311807014) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772246187) (lf 120955674689548) (lf 15772246187) (lf 15772246187)) (node (lf 3490139) (lf 107759119401008) (lf 3490139) (lf 3490139))) (node (node (lf 4362346513) (lf 8855274920576303972398) (lf 4362346513) (lf 4362346513)) (node (lf 1495239061718728716) (lf 120959098355768) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1135041812513980628) (lf 828743699055116308) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 107212853215260) (lf 9002947954557074407474) (lf 107212853215260) (lf 107212853215260))))) (node (node (node (node (lf 1204357) (lf 113262784872526) (lf 990899682509619256) (lf 1204357)) (node (lf 127005338443943) (lf 837769590141796404) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 134153237332028) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 828743699323617300) (lf 2056315) (lf 2056315))) (node (node (lf 13624270987) (lf 927820696129224720) (lf 936856481612562500) (lf 13624270987)) (node (lf 62126769446929) (lf 1135039055815114816) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151127) (lf 666607515668217864) (lf 5839151127) (lf 5839151127)) (node (lf 3219847) (lf 801732000116785190) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 117653516058648) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 122610311593996) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 990899679288393736) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 909820590197129258) (lf 3277113) (lf 3277113))) (node (node (lf 10478020865789331144716) (lf 6862972514117985091624) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027736550504854511682) (lf 1099000916034355242) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855513644349823500462) (lf 936825693676208140) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 115455700910128) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122437) (lf 1080943082922508304) (lf 936849884811231288) (lf 1122437)) (node (lf 31339370061833) (lf 131948912050228) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020456222141603906) (lf 1004413780866187334) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329366077) (lf 81370840268820) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154255887) (lf 85766202163224) (lf 120959567462470) (lf 3154255887)) (node (lf 33538930286643) (lf 1135024762164019286) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120885273) (lf 765686706665242632) (lf 8120885273) (lf 8120885273)) (node (lf 3326221) (lf 882796793678037030) (lf 3326221) (lf 3326221))) (node (node (lf 83418980840616371656237074) (lf 1080981565829988376) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 94905178124558541550600218) (lf 891817739512496148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449944167) (lf 1098953083654569992) (lf 7449944167) (lf 7449944167)) (node (lf 3260741) (lf 120958224842800) (lf 3260741) (lf 3260741))) (node (node (lf 270351) (lf 7822257249148155150376) (lf 270351) (lf 270351)) (node (lf 14027366537) (lf 14966128688) (lf 14027366537) (lf 14027366537)) (node (lf 17181843664) (lf 7748569336651822268428) (lf 17181843664) (lf 17181843664)) (node (lf 3449251) (lf 882803388063383602) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 8855193839290336739344) (lf 1098986069003108412) (lf 11208302727)) (node (lf 15772016811) (lf 954863182198341686) (lf 15772016811) (lf 15772016811)) (node (lf 8929188018558074372242) (lf 1099000918181838922) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1007727) (lf 9002920916466635718676) (lf 1007727) (lf 1007727))) (node (node (lf 26939175854093) (lf 92367030124568) (lf 120960238551120) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 105012487749640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 74773770403848) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522845) (lf 828755793683021866) (lf 3522845) (lf 3522845))) (node (node (lf 12282159239) (lf 783712101364776988) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 1004400584578973734) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282160193960349040680) (lf 6789167508031340363788) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539279) (lf 111055640952880) (lf 3539279) (lf 3539279))) (node (node (lf 1826967) (lf 1134999473396580392) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 120959098306610) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867093) (lf 7674593213570546450452) (lf 68727597867093) (lf 68727597867093)) (node (lf 107214061027352) (lf 990900781618610226) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 92918464454791) (lf 79172890689552) (lf 115455700910140) (lf 92918464454791)) (node (lf 96218744414351) (lf 9298239979323086733370) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 14966161512) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445859000902036996286) (lf 7453250308979743342630) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 114909770817677) (lf 117653515960344) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 860278797688422412) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 7748461248061741924360) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 828755796904312874) (lf 3359023) (lf 3359023))) (node (node (lf 10537361547) (lf 837755300651417628) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288176160) (lf 122606687453222) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8389501029) (lf 6789203536828359393292) (lf 8389501029) (lf 8389501029)) (node (lf 3440993) (lf 936857579513495600) (lf 3440993) (lf 3440993))) (node (node (lf 10805805200) (lf 963865983540789294) (lf 10805805200) (lf 10805805200)) (node (lf 43435743043599) (lf 105015709368376) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513980628) (lf 909808493555744788) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 107213658980392) (lf 120958225285170) (lf 107213658980392) (lf 107213658980392))))) (node (node (node (node (lf 1204363) (lf 117660831383638) (lf 7674737348549831868472) (lf 1204363)) (node (lf 819750800968704134) (lf 981884780365135924) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 925777) (lf 909834889686761540) (lf 925777) (lf 925777)) (node (lf 16980599027) (lf 7674674278363839266836) (lf 16980599027) (lf 16980599027))) (node (node (lf 7453250302387237781643) (lf 954842293893496848) (lf 945863680867319876) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 8855401038958056620110) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 9002677715489687502856) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 7674674288259443916838) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 138546787123224) (lf 12013756563) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 122604942622732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1089999768121016514) (lf 7674755336560062316552) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522875) (lf 936842187961401386) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230797) (lf 783718702192640040) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101703) (lf 12818284592) (lf 14430101703) (lf 14430101703)) (node (lf 62129722695729) (lf 7674728317161321299980) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260781) (lf 14764834864) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13221601413) (lf 702640710196887568) (lf 9002956965054864048184) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 113257751363636) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410953392339) (lf 122610312069190) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020088513050675347516) (lf 7674728321559367811092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5301985295) (lf 1080949679992307736) (lf 936859780147445834) (lf 5301985295)) (node (lf 64325524299827) (lf 122606687084582) (lf 64325524299827) (lf 64325524299827)) (node (lf 991257) (lf 7453250292487068925960) (lf 991257) (lf 991257)) (node (lf 3522833) (lf 909818391173873702) (lf 3522833) (lf 3522833))) (node (node (lf 117108525670547) (lf 131949449314328) (lf 117108525670547) (lf 117108525670547)) (node (lf 855786745484361882) (lf 120959098060820) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7986798631) (lf 7231790286609372577804) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 101159096746032) (lf 3211591) (lf 3211591))) (node (node (lf 10551816850932691550222) (lf 981877083783823400) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13960265864) (lf 134153237332016) (lf 13960265864) (lf 13960265864)) (node (lf 7718199347) (lf 9002947933666353479692) (lf 7718199347) (lf 7718199347)) (node (lf 3391869) (lf 1098976173398392882) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208417415) (lf 6715398548333900709904) (lf 108858899480636) (lf 11208417415)) (node (lf 102816082649227) (lf 954863184614424630) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704933445) (lf 120960373481554) (lf 5704933445) (lf 5704933445)) (node (lf 2105583) (lf 9002947938064399990804) (lf 2105583) (lf 2105583))) (node (node (lf 44533509398541) (lf 95661806960664) (lf 1098992666073202768) (lf 44533509398541)) (node (lf 101717107957911) (lf 891817738707189768) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 7305712368694143107080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490079) (lf 120957687955498) (lf 3490079) (lf 3490079))) (node (node (lf 1677910025) (lf 9297942725255005323292) (lf 1677910025) (lf 1677910025)) (node (lf 11658900734477227950108) (lf 122606687060006) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925227) (lf 801717702841729036) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 6979813424) (lf 3293523) (lf 3293523))) (node (node (lf 1318945) (lf 954858784151732270) (lf 1318945) (lf 1318945)) (node (lf 5436432397) (lf 1098983324385181746) (lf 5436432397) (lf 5436432397)) (node (lf 112434676557187077582389332) (lf 6789167512429386874900) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 13086752792) (lf 7748542335944778924082) (lf 13086752792) (lf 13086752792)))) (node (node (node (lf 11342520453) (lf 8855256889685120040976) (lf 7248609340) (lf 11342520453)) (node (lf 1071961176664260750) (lf 1135020364117164096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206597) (lf 6124949611188743929864) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056893) (lf 91263492030502) (lf 1056893) (lf 1056893))) (node (node (lf 936828446616682632) (lf 100059853537304) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558569) (lf 105012756086796) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 9002839845076273135624) (lf 942181) (lf 942181)) (node (lf 3326257) (lf 936842186350624810) (lf 3326257) (lf 3326257))) (node (node (lf 14698111123) (lf 1080949679992602652) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 860285396771553322) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 828739301277106188) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 1098987168514752560) (lf 3539297) (lf 3539297))) (node (node (lf 1384581) (lf 8855364992568851546158) (lf 1384581) (lf 1384581)) (node (lf 114912858300615) (lf 107764957872188) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147447) (lf 81370840170516) (lf 8121147447) (lf 8121147447)) (node (lf 138546787147828) (lf 1098976173398786098) (lf 138546787147828) (lf 138546787147828)))))))
set_option maxRecDepth 524288 in
private def p31926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488636387b2a43f016c90c8222a43b015c03183bca437018c2a583aea43303340648024871b0dec1c651038302440a720c46108de11ac72044578712115a90bc46f08d6375290ac36d018a454284ec4692139484e2388469213d48460f3877f03261b5e39786d6a41f05cc30e8431099123fe3128340918f161c2c2851e8feb1fd447f88cb0606231a47fc31b061226c23fac31d060e0c6447f47d5a41e1f5418d87f4a41f0c7418c87de951f2a0c5448431151d36d61f083ed1b69428e72484632145438e73690a908ce438a8fcc37b006204e4378838c88af174422b49b3936647e2906c38907061232905c177015606a2904c68d0c91481e27b86a123e218242545205969a31a42338c3488af048c22b5203939624c4034889ea4031a348b791ef0a3d47fe1de83c107fe0eba3fbc7f710260c5c3f5434386d20d0a8fec03700ae020a52dc563010e1424127878b0deb1c8c37a49b394b60c5c18089b294b7270c1828a5aa3f701141c951f99206235c17f891ca3ef046422c51f5803a020a8f9c65f0c9547c602b822488a713d427b8452a3df15242a28676a3db094c1a042a183fa0a828f5c28f13f529ce4c58a7306962a128f4c625068545be346916ea3cf0e2422b51e58a76013c2ac91e380e21d1e3ca86ab8ee21aaa37bc7470ded478605b8272868b0da41a251df86d218941a251dd8cf6176431d51db83ea02bc080428186da0a028ecc5270ab1475e13e85938b26163c28f51d5892a13028e9c1fb010e09428e8c3c1077a10141d74da19b5e36841f08dc6a39f149c1c651cda39a331c06e8d60a39b037c0718c82a39737bc0b28cc6944744648e591cd14320c6c51151cd86020c2451c51cba23223ec476830311e147260208142a38f08ec1168d52996732cc66c822f1a69471674082351edd470e1f190a6a3830da42e185c7068146fe0fd808b04a11ce63b88738a37b14cc02282048f0b14c42f846c78ee21b1a378c73b0d931c8c36446bb8a26145431846a18a961a8230bc133032518067f0832f1e29053e21281f10d0e15fc1b380b7065a1dcc3bc87c90f4e1b6437b87c70d761e948dd827301ce03a42d385a9049614f40268087004e158c29182510de61bc43b887b50d361e1437380110a1208440a78601037e19640b68617068946ee2bf8367051e02dc13851b98d020dd28dbc687084a13ea8dac0af0156193c02d8024a3670e1427c84f7075d46c60b2846f027146be045824e8e03095412b83d6820b1ee438040ff820a071407f51ad80820812431c2890526218a8d5c12308b50b5e1b282d6a3531a9439951a78056009c6cf517386c245ca8d2c38500ba03441d751a383f607f477651a185ba1a828cfc025223e0aa4178519d81260f4a8cdc17b02ee0f4a8ccc725232f1f2437b519589f606448c9c77523231f04367461f8c42187c28f518f8ace165a8c6c09307a9462e7c883e11f01461e8c59099230e422a8c5d18b07c60f846de518ba1820fb46d54d1f9a2a34ac1f08d1ea313188c274864aa30f0f941f08d9ea30b15fc14485a8881713e4068840aa307024c1eb51818c4e111426f517f89d219328becec707da35428bdcdb921b20fb484a5179818a03fa8bbc1f322e645d627d872b0ef71df43bd517383e60de28b8c3690c5a45be2c28676a2db174409182b0836717042fa41b1836207040d9516b858211c48b4c10d0275459e2a0805107391a963dd86a4a2cb162c2d951638076050a8b0c0f50165457e39a879d8f6a1e728aec6370bcd1a6634c87b10bcd456e306815b05e145662e7862f0565455e234810f02754556306815b094d1b163d086c4a2a716242d951518b160a020a5c62309bd05160a580170289453e1c3914e8b6f452c0a145b18b62197c2db514f8ade02741ea514d8c5a0d028a5c115022607728a4c7010f721eb289fc5590dc744fc371440b8b2a102a13fc36d04fd43e627c8595081d193e0cd81a10156077408990f88c9b193432d864ea1f302cc012819b034243e28a3c78d0ab1451627c840aa28714c485647a38dd21d0e3b887428e8f1f243d1473d8f721d1a349c6930e79001e00380010a7a083a8a0c73d227f1ee43c6474d8f4e1d32898c38322611bb63dc86eca27b158c2b08f06a2771e343d691368ebb1a643ae51398a760e6a3c7c5590d2f1a5c3c751378ab2140c2ef473f8d2e1cfa89ac3b11acd44ce3078d748dcb1eec37251318a5e12141c9427b86da09ea897c6e50f761bba896c7b90dc51c0e381912b8f6a1bc2894c53d0ab1449e2998da281d703ac892c77922471e9c35d512182aa0564012511f82ae054c012511d8c4605ec26f46a180c608921bbc36106ed1a7e2bf841f0d0e02dc0f884fb0ee61de4350869f0ed21aec3d284cb01ce0f942d3511b822e0ac203bc07700fa00922fcc6630cbe095413f45f38bf2143c2f95119a22e446418a82fd11fd446688b8a5b05f6247288bc30f05f20c344815115897612e42568938a227168c2d09046a223045c887c5c7056144360e181cb035d442e885902d07da4042885c3e507c6406a884c3ed2099441e0e281cd035d441616e8324a207198c32d8259068944061468861852e218287fd0ff0b4216747af50ff9ec2168c83f50fd861a0c3c3f550fb80b643e602f81dca1ef0a3414b886aa1eb00fc1c950f380760522878c1f306e9) (ReplayFast.packedGroup 6 0x15d435f52a7a376092c13346bf816e15fc35f52a582de0d2c0ca437786b21a041bb527992da21dc05281e324f228e434584fb0ef2448c94f89e324f6294c951c68d24594a8612b851ea4f71dd48c881e306b249ec0ca8a2d02da05c41298a4d0c5e0d1294fc0b70516039a94ec0b9084e28fa93cc96d10ee02940f18a4f085a46dc3bc912314720a5c93c80e7069602d405b8a2d13c616543e2529b8cfe13ea8c2c2530cb6197c1a281cd0f891eee3bc87a522461dcc8cb8295016e15fc8c287bb046a03a20a7c28f029d4a6612992978f8a199c1a243378c360cda94ac0af24d54a4e3d08726a51f4a3c3975291a51a1974916528f85ee162c2d7865d14464a3610982f303a645428e1c687238646da3cdc6970f354a2e30e83c5099501f603e80ad01fd4a2606281ff05ee288c109827b050209543369287a23e0bca942c0bf07f94a0e31784e2a50302b40548024a4ff447c176527d89c6138421f84f2a4f705bc0f38775232202940ca5279884a0a5c92352778426288a922c57d248949d614580b724e149ce01d80b2a4e30ddc92980e6a4df18a40be82ab068d49b606287c584a609fa36bc6d70f8949ae04080fea4d310442d8526782e6132a932c0c523b549662088413147e1624063840d073e4962907c057044529269078a48a4c7470c27d525d947249744d6526182f6138292fc6190995492e0f3924aa4bb23ec19583171e8d496e0c2862f09c116ae1cf840d0cda12a22d2c5ab0ca6169292cca49096a23ea92bc1ed11f549563448376a4a71af43955251818a09fa927c68b06ed493601b8204a49746dc8c98194a49303148f652478d1645d41bb524581720fea915c3e71ac9489e0ca919309f51ea63bd87a8a3ff031412991ed8b1609fa8f0c59504fd475e665846b19b51b4e89186d2a39f186426451c38c7a46e63d08774a36b46dc89280e8a3631ce436f51af8dea1b828cfcf4f1e820fb46b0519580a601540ee47ab8d361b7a075c42501d646da32cc1bf0cb11afe07385a70d7e1eaa8bbc01b010545be2969226a2d710ac2d8513b8b1609f238fc71f0efd44e609185d10565053e1b4814ea26f00ec8da50f1870e47fa52dc1fb14b5428e1b5919e9367149489b486386da475a3fbc1e723291f56292913a8f9b390485147cb805246c21b0c36122ed1f261b4922a8f8f0f948e147c18056473a310c62122dd1efe3ea87f68f770d9c8f047b986da47b23dac7f513651ec614a88628f4f0d848dc477d8aca46ba380c3870e011dc61be91388edf00c48b5437986c20de2138c36704e109460fd8250849f07ec12743cb86fe0f2a1cbc37d072d0e761be839c85b30d9416c421183f20842106c1f90419083e0fc820e841707e4105427386ce09ca137c36704dd0b6e1b282da85ab0d9416a433386c60cca13ac36704e90a8e0fe82a28e5f0d84878437586c20dd221dc38108750e661be839887370df41cd4437870210da21cc38108711b6e39786da8e5b1cbc396471f8e5e1c7a38ac72f0e291afe39786be837f1df40df46d58efa1b523aac77d0ea91c8e3be876e8d7b1df435e40118e46004237fc7230dfd1ade39186b68d5b1c8c356469b8ee21a6a3b3c7710ecd1ad63b886b48ebf1dc43af47a58f4e1e923a9c7a70ea51e863e087be8ed71f043b5471b8f821c6a384c7c10e111e1e3e487868d3b1f2434e47698f921da23a7c7c90e9d1c663e487188e1b1f24386478b8f421ec23b2c7a10ec91c5e3d087168dfb1ed437e46b18f6a1ac237dc7bb0df51e063dc87808d231ee434847598f721d6232cc7cd0cb11e263e586588f0f1f1c32c45098f0e14223c1c7830a111e063c085088dc31e2c28446df8f1214220dfc6df037d1b7636e81be8db71b840df46d98db606fa34ec6d9037d004634e80108d371a6c00846958d2a0042348c69100211b3e0f384fb0eea1f04367816f03261efc30d863b0ee61f2438c82c10669010e021848107250cc61b18330866b0d8c19a433786c60cda21ec381087923fe1b488fe829713d40a551fd848647f28f9c66723e543d61c190f4a3f70e0c8fd51e986d247a28fbc38923ed46862a591a0a36f07c48db51738d1645ca8dfc565237d466e1c3919aa33b0e1c8ce51ab8ba246aa8c1c387230546361c3918ca2cf0df48b3518189ea46028a8c36d22a145361b4914ca23b13a488e51438a66450a13ec36d04f90a0e1b68282881f13e42075243870e43d226dc4f509b50e4e1c1839287b30e1c1ec43d3870e0f4a1e8c38707a1102627c8408881b13e420642ef86d60bba179c36b05e50bd61b582f4868f0da41a3434186d20d0219fc369067d116e1c4845a88ab0e2422a44ab89ee12aa254c4f70951129e27b84a685db0dac17642f186d60bc22fcc0c90bf10ebe1c283ae87ab0e1c1ea43d7870e0f5a22cc38908b1128e27b84a2894b13dc25244e389ea138a26fc4f509bd137627a84dc89c313d4270521b870a486a229c38908a5456e29891aca2ab13dc8aa513186d6456a3dbc04322611b2e3db86caa4831a841de523f8232052291ec27b019a0314041523b948612ec47d523980620e3291bc13b246b1bc41c652338a2a17c2375c7b70dd51c463db8710a463016c0ee522fa002402c1f68d7ea2934524150522d8b1616ba915c253067d48a60bc81a8a44f1794912c38d0e721eca911c10d23f1)) (q (ReplayFast.packedGroup 6 0x48408e81dca5df111c27852ed896622f2975c43f09454ba60f583570d020c341ba52e78842104c44b52e582f20d12971c88f083629f2551d2e31156106c55152e3884a106444b52e18b2a0344206525982a2496238dc71b0e4d4b7e0408102a49f07cc92752678c3a499a94ac4110b62104494a92daa5bb104c55152db8842107c45552d982f247a296bc5c70be91b7605281e308424a6c073d12501cd1b660bc92b8843b1c4c16b40cd819a087414046d18dba039a0aec1f101d21ae40ae869c82d710fc25340d782de0d8c0f186d1031e035c06d86d90d9605aa368c6d10d9a1b2c34e80d902d54b560268210a4bb165492e52d383a60bd2968c53300854b3e0c981b902d54b3609681e103254b2e14785a6a3c347840c952c98aea498a8acc2b322b2174426f52c782a60bb2962c3fb25871d4c3bc52c1822e0ab295fc15b095146e68dc863aa56f02e405b8a00a4c719fc93152a9a37213ea94fd219050149ee1c4838709b949760688280a4b3180c16b4757803a050a36dc6db0ead491e851851ea47705fc0ee4a4f8cba197c52751e18daa1c728cbc25504fd294e1b187190d3a0cd40a6829d05e12936109827d04f619b45264a4f84260a04526c1d305e528e621f9154945b03448f049e38d2e1cca4d6c66b0c951c061b4870090ef00d48ca80248ffb4654041464f839a040a0bbc7fd149e193c92c81768ffb107c0bb464f90ee10840bb427183e6491a118c117028d05de0bb8231015e07d413891db039a06a43fe80c3018203fc01a8025027e48ea0bbc27102ee193a4b6c185068505de516823114720a344f18293135a1a240bb896d03ce13ec8c992b682ef08c45168a3912da079c13880ff0b62293c34484fb14720a4c146927b135a278c1a580c5255205da516c27124ba08c45298a390d1625b40f384fb0eea46443b9919706c20bdc526929f01520d2c516862504e21ff495b89e325824afc327518ba3163da295fc57f257d4b0603b8a2302fa0a941a152bf8492081c132827323be02d40e08102a53f08c413880ff24ba020411852898a1a14642fa4a5392da294c944896d14a64a7c95f52ad84b24ab294fca390d024a7c0f38231253649ee51c81e70efe1cb493d8374a53f09c47ac928986b228e293dca390ffa0a4c14689ad2512278a526c2711eb10646097819094931dac3ba4a3f8daa1caa3e4d1c10b1f14c42fa4231947221dc2c7823104e20a5c327c5b1149d08c611880ab016202840f8827114923e32118c2711eb228e43fe823113c61f24516834d14a6459452782711f1a46dc2748773149a1da430e81732516132c51f83c30815163e51c887703e209c44b6858f052e0a2c52789e322ca294c32780a124f64a6a327c27122ca193c52951658d1a4592327c359014a365a2c7c96d147209c47ac83590696294c516864f13c6094c8ef81cd030a060413f8a4d0b1e16541ec8a3f078a3e02327c8771472193c05081f1253e448c3bc868b09f50eee03383baa57f293c13885b0a57b199c3e2464f84e225b40528d6a84e3193c2158270a5770874956c2a5004905de121827a82eb05d40bb807684e3293c327827114720a4c14689ad13c60314956896d24af07d40579256a55b09c45278a39051a278c14989ad03e61a1c32787fd09f61dd43bf91910e5a4adc94492ad0e5e07041a58359145a294c95cc25323bd4ade06287fd01424a94516926d04a6199c13d8345042a05f494052ad818a495e04080fa866f05bc19b4271a4ae193c5278a390d0e1ff41b0827113c64a2495689aca56705d40bb802484e3193c959857f0d0e193c27d83610ee61de48cb87a504e216a2959c0bf25654ad6103824884e30bdc13882730496081c1198267135a03d412452b3885228fa19bc353066d4ab618b88fa8dbb448c36e47518ed61d4294ec17923bd4a3e0ba813f0359461632e86650c95193e3278877253a28e414589e30b164acc94e8a390d1621dc0f8864f052226b414589e309f61dfc3968a39251e28b48c2922ca51f1a2c94747c9a53207143e4528f869a4a3a94ec64f10ee293c14b8a388f9305e43e492990352045c0209218949328e434587fd033e069427d83610ef2448c073929f016a02e44f18a3f06da13e40ee911f1445193e524864f14721a2c43b81f109f61de4891929d01cd2926327887703e229244f1858b014228e492392ad2567294c958c68d0b5d4abe1f18f70a55b28e41a68a2d2557094c13352798d1a192c33385ae9493028452451c38c0a19da524c877046307c405b8a390d1613ec3bc912301d21dcc8cb823106c1290e1e2826f8b060fea118c06705ee099c125826f040e08c412489ac8e0318a41a186bd8b9619da327ca4310ee07c435e836d149e49e43fe8a4914a628e421684f90b2a0344140929904fe28b43808d6f0162193c34381f101d60d846fe816311f52926527887703e21af493c842d01a24a648e18a2c9487028443b81f10d7a293c93c842d0b2a034413f87c5145a470c529870103623e7c1f6864d0f6e3db2380c0d10b2a13ac27491b7148629343808773081e1da41cf8a48a38715d430d91c3069a28e294cc17925314aa61298a2c8d7b1af44f152a78ada098a8b9c62d06891af65278877016e1af4392c0e722461de48db46bd814228e405b92a70df2465c35e872501d245cc0b488fa8d7f) (ReplayFast.packedGroup 6 0x18440bb4bd181b601ba59fd33b07792cf628c85f08d5f036c34886af014d2cde24a839c95d7004c00e814695cb00741134adf86d20dac619932b17992b560488262958f0da41b687d58ade027413147938b3e155a0a8c53302a11dc62b187808ebb1b1c09d424d848246b20a8c2ff267607541b4836b0ce20db48fd93490952054410f8221263a011c00d801d0a26145429a8263056a1ed45c08bc317ce2fcc56a875d17da4d1c2df824c8ebb11ec23c8b2f17f61c5608682c10e0a1a7e91087ca849b0df422e839d0e8a1d043ae824d165e11ec9898bec849b07ec1b4836d005204340b2801112160934472415185fe47ec9a4845d04521dc40a8869f158e2bac38a8af108fe2b9a3b1c36906d64caa38ac53b0a4a183c2ac878d0f261d643c5870515a22d745728495021e16ec21d47058a4a0b04997469fa17a47ec3b88229009e1a7c3828b43169614ec292860f0ab21e34349839d092a2cf42398b3e8e0b013c114845d06d600a40b280710d521b143b28705064a31e40b2836b25be2fcc8ea911918c61f2c5ae810d17b51c161148029009e059403886a90d8a0dac99e934b16ba2f7c0868139057a4464120900c8d3f08a422e847908fe1a7c014804f02ca01c435186930eb21c146318495021e0e74281843a8e0b14ec1ce849518bd1a7e02782290ce24cec0ea84a906d62d0c59e853b092a0e74349878d189618541928b2e8c0710ec24ec75d0e81054611482ff26762b7c0a8933b08fe30f20a8c2ff26762cdc0b28029188219c40ea84a908ba0dac62385250c1e24e4481891d0c06054434f842f16ba12745e8876305821c5438282d88d3f2cdc0b28c470c1e24741b4890f06da23a4292802908ba30e408785bb1806177c3ea87b30f5e1d64355869700ea157421e81730c3a1a7a601c34d18051dc685e91fb26924cec3db804308f62b9c61e81cf0cd6137c635804f0ce208a499d81d509520dac29d877118ce12541ce86930f1a4d0c625c36d0ab6282c545828d26891dc629d85250c1e15643c686930ee20e741f884952666312c1e284b512794d2e02780710d461a4c29d933d073a1254633534984864c2a9a3cbe7092a2fb29a2c939151605a41b0c68b06c14d0e19292dea683229425a8838a67f08a48de533d8a4a183c8f25337817e06fa99ac16500e14cbe2de8b70a17b47ec208933b265e42f499993350cd6073c23c847f09bd42f699b90bca6770dac1b693398a96018c113533788224cbc0ea867108fe11cc253921b266b104499783bf2616020412292e725bf4b7c30a861318f14b7e5f9860f17f542f6208836b217a1a8498583bea17b10440ec81c725be31ac208932f217a2b9c1228bef0c2a4b9a85ecc6b039e19ac2708663082219d42da8bb101c6168c44a90bd114d4cce1b5836d26630f441e985130036089a997c67503b20dac1b6840d07420e8c113532d803602ca5bcc3ff229d2dd6267918296e3183c23785e496c314bc23f90f496bb0da41b58b598246174415a4b5582c6232a382c5bd021a2d441508705020a1b1c3d68139063617925a8c303060225ba591d221027125be09c92210bc90bfe1b486750cc62d845918b7516ba2d545a882ff16e216bc4b7859f146e28ac057834b12d525be5a88b6116462d745aa8b750cea198c1b68b710b5e25ba57bc36f02c623c2565ca370516278217fc2ff16b22d445ba86750cc60dac5b885af0b3e28865108a37060223e217fcaf716a22dd417f867503b2198c0e38247159603ec5b885af01b6167c43a4b5586d20dac16482bd16f22d54995c5c7055d2db61a58a2e96c30dac1b492c116aa2d845bc866b0cea198c1b68b5116ea19245ae82bf0c6e28ec4f2828d0b5e29425b0cb750f6e2d841f68af716da120c994c1a702894c9e00f8146a3a7158c8e9532586d60c92991c1a721e525be2cf8a3713c20a2c43a496392ca258c1a6896ea643183c0bb531b8a764c66027839ca62f184c0bb53158b7e4c4e088843a934711f4191c119028d0bfe17f836b06da268c9868b55237a2d8499082ff06d62de41918b23263600c42389313143216f41508705020a1b1c3d681390bca0c6c98a5313a61a0b045aa432396f20da41b592c106464c645aa49a3a62e28644d1931313b14c865b88527237a2d8217fc36b06420bfa98fc5bd0bc94c6e1b4836b020e04341568b54860b17148fb42ffa6362d6498f82ff060a23c298fc8c50602269a98ec36b06410c8e5bc836b16e205dc191861116b14c6e1b5930d16aa4c5c5bc931985764c5298bd30d16aa0dac8ad8b2305724c561908b58a6270a145a85311806e4c3e2988204a61b0da41b582af055a143c00b8204a6170dac1b68057043d4b2e2bf92caa6130d5c3d3436386c6186c3c352718d1207bc14b92708957113c25546bd8b9e1af231ec61b0c79465e0129219232d1a7e147869ea60f17ac2f68592a60b09fc1408257042e147a137c0bf04dd14263ae8508a60729b425f8904a603197433685aea5ff109c2d852fd8ef61c8c27d81b5099546e630c867f03ce4a6c1ad91b8a5f7061431784dea5f303040618024a4a7494c1bc52f782de186c19a52f58c160bd285ec3c5082642f216cc60302a20b62979c4bf156f12d455b52f1a24212a2846d08d208e184c877508d8c1e18548254da182b612aa3e3cda10f8e42341f690ca823b))) (q (q (ReplayFast.packedGroup 6 0x4e1e11482048ae715cc2a94bb7976e31949c2c0a104cd4e0e1358ad6a6d313dc27c853d0a76311262ac01f02852ef61f28bbc9863045c0a14c218a6647ea453c4f709ea229a5dbd369176e308462a804107c630c42409382a7030f8c61a4c21976e4e041f2804118424e0e2998392a7034da45db848107ca30861f68c20a6ff14f40268235041d229e44e88a70862228a622cc4524362dda63dc47726a92ede59d83e516912ce623f8bb6964b13dc27c853d0a762c9490d8b38986f13dc27c853d0a762d9c90d8c368db71b6c1fd45058a0a140463d537d89ee13e429e853b183b2d8c90d8c1ca6f308a49264c49a4360ef2559c4f709f22dec90d8c48954313dc27a84f915660f145505369989a0f94637535789ee13e429e853b16de488690d8c3ea2af13dc27c921b16de0ed40268ae898ef0cbc8df4c6d8b8e2c6e08b82b288ab115458d4c5d848e4932628c4f509f24672616c6930eb210ec21c8503078a0e5a22ad37d08aa11fc6364bb796c207240e884f50f6e4d5a1cdc0510a820e6a22ac455163730b49b48c7695db16ec910915688ab2c6c62e8c6d26e211541db8aec96372edc58d83eb18ed2ede27a84f9233a31441ee8c76968b12fc5504455976e12045a2445388aa114c00e851523652d160b28b44a6ef01648d953718cd2198427a864909d92abe23c93588d331a6439b4a07950e2abc1468a0698cb13d427c8659813a15bc1ec449b8b8e0aca24cc0470d210fde24d849907ee0fd432c4c4389ea310c1e29370988713e49bb4bb798da2edc63b937918ba4df49b48c2d08e6319424a83b118854df663684f509da31dc334866126d230b49bd8c5107ca2c6c5b08648a6f713d427c83d307a200542868392a6d34da41f08c50a6f319cc33084110b5a104c27c8653883e249205ec65309f502ee05d80bd0d214dde2598926a6eb13dc27a9352a6e70bd41925371896624f29b7c139244348842f34bf585e2288a5dbc4f7176e2fd449c88f7061e245a9b6c613127116a62d484faa6d71bc409a536989ea13e48ce8b1b07da31da9b3c4f709f210842098892a6c71ac435353618d0e10948db85a98f5216a25dbc4f70ce619845db85af126d2ede27b936111a22edc1498916a6c319cc33085af176e13dc33981db126e4d8c58d936115da0914140936591ca0a3448b536389f213dc49184f5126a46741e28c50a6c302840ed84f70392019c07d80db10654a4e0f9868b0c320d5c98492930c754d7e123915aa6bb13dc27a85b90b762c5408c845aa6ab13dc27a9354a6b7045c8e453598b8a114a9abc1a909dd4d5608c8454a6a70e248d5535185a20a824ecc55713b201ba9a7cb0f24362be29a6c62f030a0d129a5c527046718541198558a69308ec3c95347897e4d0299dc52516e11d7e363875f267604e2986c051041d1ace36286b29b4304ec21e87590d8131ee21d8c7980160e72633c2c9031a455a60bc62309b530262ef85750aa52ffe289822297f715bc1eb4bad82f6138a5cac53b009e0e6a5c5c2c922ba06343d986c722ad2e0e16e822496bb14f496a4b518a76156234ac6e50d292d1e03a80a502692cc616e82b08f5715843d54b1d82ca3482578c60d1b412b7e12c8181067d2b5e10782990dfa1b9a56ac3e11639286600682a293b30a3c1074961820a1c823ffc0930ec7133c1e9475d86d20dac50b8a1906962582104d34716ba05440fc836906d60db4999876315aa0ab4157930d003e16e428c826304122b7c5a58c67172a0dec2338563182e2efc13585e117f6091c5788b4718f117861b682c326910826999876315aa0dac1b482af0a320db4156801f04c62b5c59885b9020e4d1c5ae866b0cc619241048b8717161d745c14209858e05442b182090c6e2ffc2f0826b173d17862388031058e0dac1b689d916a22772104c15103f20dac1b689e5147628943ff820906061e043d685e096630544335866306da2c9c3248b3116520b145d64ad786d20dac15682af0a320db400f826315aa1d8c99981510cd619d43318ad7164e19245988b29168616bc31b826b0b3e284a56bc36906d60ab4157851906da007c13185b9020e4c3456a8763268e2d740a8866b0cc62b5c5c3864917fe31ec5d14bad8c6e09ac4f24ad782a219ac331836d0c922b5c5d68c09171631ee13582c90c6e279256bc47106f605440fc866b0cc619243ae8be31706091c2b18ad718222d1e3e0853d23611d76238803106d20b2431b915d145e28ec3d9834b0eb92b563b18c7b266630bc5a38b1d08e24d345fb82c702a20da41b5836d055e146456a8b9318264d2c5dd534d86f605441b4836b055e4c3428c8229048e2b545778c7517762e4c02687c10a7a09ac398912d041d4d2e135934986de27729a3d3470a5a14a4617534786d20dac56f852b265631ea9a2c017003e02ca9a1c5b9055d457623485bb22b94cee25b843a95bf0a7456f533386d20dac9604ad586d20db456a532f8c221792989c59d0aad4b7e03792238e8e155a8f3c167027147568ea802b004e2c2a8eacadb005e2b0a85ec53b0aad318e147829711bd317e2e291e6989705a45f64b3fa3520e3217fc02b071a46a4037415182a22cfc17f4c478e861b7a620c36906d621d4442829f10fd30f60138bd0967f4d2459f4c3982221a42619c297051e27d2601c47124452fb6027807097cf) (ReplayFast.packedGroup 6 0x13e40b2892b124224b43f18135086a125c05d8781078205c40f383c90b02104436d481988a62a3c1b8846908a62a3c27c84f724360a84506881904762d4a229c4f709ea114a40cc3810c1e0e1455c84f909ee486c09c855909f22a7427a8aab10320a8450681390f1a1e543c0873907921f045b3937b15992b8627b84f918892b3627b84f918392af608b8148954f043c0868acd151e174455343f788ba11bc2318abc85430a841fb4acd89ee13d4083810f08b62a3a150c4f709f2486c1da8b690542168c5a942a189f213dc90d83b316c60dc4236852700620e3439986970542142c09c93790aad2ae627b84f50b7616f454791ab154d0fde5b282a10a16090c92642a1a6ee2d941508aa707ee27fc1b886c3156628761638be691ef00cc0489160914f043c23191e68d4b11a42f242a1a6ee2d9402b81d70cde0a7415082f104860892150d37716ca229c1b886c315660b045b286c3156614945b285bd054204143d68b70827314d429e853b0d4a28349bb813906e10fde9bb83f6827314f429d86a5141a04e45b286c315660b2460246c384864c42352c53b09fa14d455c86a5045208ec2a78371237a00a40b2937d071a1cec35686c323662e9a361c371024e00a48de84f709ea004c023801d040a01b4287853101aa116c24692028d4b04e429d853d0d4a2a9c3618371057a2d7a361c53d0a761a9455386c313fe13e427b921b00ce09048de83bc8d8704e415c83708d4b2ae4033853b0a7a14d427b84f90d4a27fc0b48acd0c2a24c455985c70d86486c1de847f26ad1b0e0eb866f16ca0bcc8d9801d05611a969ba8ab900ce14ec29e867303b619840e48371024e05943528ab30c1e24c446b848d04822b041d885b516d2040c96d46a586e214f429d9375151e043c0b28ab9027214d433986690cc2074457085310d4a00f4102936904ca09045a985af068a167c48d834912191a9601481270392074447b81a9031a22c409a82410d862d943528a1c95c314f429d84f709f22bf2553c4f709f22a9a566c139058e0dc2560cb65157f09048de4abd95664d6454742a185a20b745e9810d054124e627b84f91582486c55f43f796ca091402b8b82827314f429d813926422aca09ccab9127214ec29e84fd0a0614d427b84f502722a3c1c491ab07ee4d6423c85c5164a4df422d8031020e00741c691f923661cc40b28b6515c22f4c0828b02827324e429e8abd0a5e04e41b88045040a09040b28247159904e655e852f157224e429d853d0a6a2c3c5068371008a0814120810f005208a45b28139143a2c4e35286c2961f24e429d853d07662d9412291bc96074d444534afd980a486c5af4af5824e0dc255ed37d15720dc427e8503021e00c48fc838d0e621d6425a843a957314ec29e845d157a2acc9ac8ab9151e117c9be4abd88de0dc255cc45d0a7614f49ac8a8f08c62edc9ab8b6111ed24e61b8853d0a7627fc30a84f709ea13e40b387eb1272043c0868a8f23562a9e5e9921b16ad24e629d853d13fe059c30a84f7127212b427a84fd0a0613e48fc937d188630dc9ab919d167223dc559802d16462dc2547c4f709f22dac90d8c3a943b46cc0238070941b13dc27c8ae124362b324ffc4f709f22fa490d8b5a91ef13dc27c934e914f09148f8481da25a1a8a282c1fb04d61df2263cc2d0d2631e2262c6ad0e8910c625984bf11ed0fde23e935486e70b74157437186e62d041b883f716922d8459a84f509f246741f08b3a87ef0dcc27c837109ea2d348ce8b3b08aa183c5a48b4d0cd2198427a84f91666192431b8aa7078a2ae21b9cb4106e2069c27a84ef16820dc424181a70cd2198427a864909e10dc65a08bb708aa2bd458f852308622c3c1b88b2126ba0dcc30785050b3e2c021b9c371164211542188b0f18f62c5427b860f092a1184554437188622c3c40e8b1f18f62c5455e84550ce6076c33084f7039213d427c853122b6120c126824716122c042d7828101f6099c2cf8a8f114e31941b8837305162c4c4ff8a09141a131c26283f68863207458f8c7b162a115433981db0cc213dc0e484f509f2486c57c8afd143a2c848ad8247160216bc14080fb0b3e2a3c453828b1412280c2188a0c943b13e427b921b15f2148c63d8b1507024d742308a1d0f5a2c0c30785de960718dc5844afd8a7a148c63d8b15070211742418b210c1e4d7450e878d143f1eb46044a1d8a7a07e42918a1e903b11540eb866f160e2cdc1798af9103a2c843088a1c943f1e043b8856115fa31945894a1d903a2c840bb82c51611207663d8b1509ee13d4241911116122c0c15b82d3143e28742188a1a81d707c407545058a7631ec58a838109ee117424a8553103a1e3434987590a0a1e0259bc4f909ee486c5878b07163e11543398661160208e42d7859f166e090c8ad8b210c22274a59bcb010a76148c63d8b15158a013c9a4878d0d262cda3b8c1fb0a461dc25a0c6690cc2192c5a04bf18a7a09ac169820c96832d045db84550ce619a433081d127162fc458b82650b5e0d149c68c730a6231b41268c6f03a219a41a281db0ce609fc5d98bd9181e2e3c5b78bf58b3e0cbc13589ee97e34e3c2988bf103ae19bc2f885c717e94e3e639938d98de18dc607538b976e115433986690cc207442d78bb3162e31bc132859f181e0d1454b8a77069229429c4c47526b1)) (q (ReplayFast.packedGroup 6 0x2d4c3a88a428daf04c44a641938c761b5c0c953ad88260ff29d5d13909194ea62998531215d4e9e34581eb22ea4ba29d2c4e924c14e8e20b8a00a553120c0a25193825a464a8eed2a923b94e860f4812d014a464a9cfc15b05e9464e1ad9192a73b12fc412539ba73a4e6c4b5539d825a04bc520539b82622622908d21109f5274625a89d0a733013c98d9397898a01ba9cac0890d294e4e8a4930ca72304b44c2538f83ea27fa9c6c39515f14e2e345937da2ea1cba6cacd9521794dee59d85a11da209ac7945379a29e4dc68858d8f1b020f846c247878c6e411231ac6350f0d4da669a8d2107ca32329b3c26b261a44bc3be5361830a05f422c535d8f1a44b4986535782b60bca9aac5d92105449689280e4a61b15049865351a19a37241f190aa903b20749bf534f82ca2312967c76916a5065e0cb81b503311b2e0f18b4923261ddc3ba80db0d964644967534b824612228c9cb49232606629a4c67f0d9d4cde90d91a504f54cbe49f9313896a2ad2530c17d00ed28864e98315135524065108a61062a0bf44804a6194c20bec49f5113a22640dc2cf9034a60b0c7448d4ea180be0892652cea119f608bc6524ea1847608b475052f7888600924a0cabb097e2502910d221127e12ec5564a7b882629ea95fc91d254b12ec542529b830a0d1a945c4bf13a549d60318222a23b017c88e50a38192428a371c53d26fe1b8c2ab48958826225291dc91b096a2a22910c4bf097224ba901c4bf02ed47ee2cf9098a3cf479c2d185a11cdd479e72e859f1cb546ae1da84a8a2c34874112515da25e083a8a4c6e90e86459a88ec2e30449434607182fea147024413d50638a7a155a78fc6ed0ef93b4e0e980fa9b2b1d1c0374d938b2a10b2659c429020531ee11d8cb298f310048a74c679da608b469b4c45818a09ea621cc43188a0c3c186893e988b05dc18d88f898872a5451b8315123530ee6ca83e11b2530de1f18d9a984b07040e680fa983b42bc86883e31b9930261358505225e4dfa5f8c02b009a4dfc40e806e97d307d40d44be7880246325e9c5bd021a0a8a5dbc1f501f5276602687310e761ccc89686ad0d2e27625d3c50f0a160b745c1801d05692bb62348aec9717164c9824b778a3a428a581c60516052dce292932e96e308bc5f84b6f8a464c4a5b5c2c922b92da62948b8a96cf148c9a44b6583de49d2367c3510d9d2d8e2358b1e8e4b07c43924b5f8a4e48e21fbc2c107ed2d7629e934a96b700b46334b5786ce4cda521c0bf14852d4e0b9928a954f055c5534b4f846a2d72255c60509552d361a992f686ef07941bb4b4983ce4a6a3e0c37b0f811df60fd877c8e5f1a2c397430588fa0c125a0c4f522390a861508b7296773c7c1358ec4966f021c592c563049d2c8e236838c963f14b41c64b0f899e0f5a581c51d224200941d384a895fb452c0a44af98c1a4afa55cc4e715712b862ff82d6959b094c9a64ac18122023413f43fd89f64b0c1fe4ab9887e2aba559c01f002e03dc0d280b2955f05ec26f43d98ace0f62555c05d03b92a9e10c82f2954307d406181dc953b11c47344a8f8a7a083a506c6bd056527fe27c80c703b91f9e3f3851e931741441f09062930b2304098898a927324e44c28a33025a24524c2c133025e23c249cc8b712ca04c44bd493586920d2c4b442cf853e0b3a496c56f013a13a41eb49218b1a147a392c28f016e109439248fb813613541eb48198cbe199c32347e389ea48ea36dc57d26c116060f3819488a7079495243f398ae31945cb410188a62abc0808b3918c1040605d83f308a604e424a84f70392074427c8b390f6e0dc40d58101130a104c62d83b715d2059445e4101962e00b40ed81c9014a160457483b718b604049b34581809e05941ce84c500d90fce2298aaf01762d841b88c5109ee13d427c8c61189a12541f983b715d2059449a83c512450fce339866109ee13e462d83f3083e16d454f4509892a4c52263c5c508b5114e05d8395077a1b0c15044358b8e17c21e4c53104820812150c4f709ea10d45b1852705421174229838923562d5c1e4838d0e6e1e2c1b8870516f64e245b7445396d602ec24a82a108ba10d45b1852708a62d9c09c84c70e620e341e4c03106e10a862848af916de10d45b1852701760e541de83b9027213d427c80f5085a13bc2cc818906e20a84018838d0e761ccc36486970aa60f2425f9389026a043c5b5443588a62d9c05d850915f22dbc5b083c9086a4dc2284cb7708a60f945b3443588e610d4550445381760df409c8c65169e07ec6288af9176e0a845b78b770a46158c229937b08fe11cc5bd8b6b021e12542dd84978a1210ea229cb7718a22be41f68b62886b12545b543f7821a16f48a487048793183c5bd42a185420f24236846f18690f2623182a108ba4d642368c24854314cc22e91fa817702ec2918ae081770f2405d8ab306e20a8450684f902ca183c4938413237a23ec16389ff158209041d88b6881770f2405d84f709f211fc91080bb079211fc5b743c995c213e427b83c924362b341bd80bb08ba0a8450687c10e661a5c09c934916a502ee61080bb07930a841de40bb86e20a84506813908a62a3c1c083f70792011405d43c986e22064559853107ee114c54783810542283409c839301772b343e087310e761b241c08aa7141a00a449c84f709ea) (q (ReplayFast.packedGroup 6 0x804900879b96ee1e6a87bd2b703da19b403383b5224a4bc434593de8f3719d433994232462089a35cc6750ce60c9488f81dd01a601748ca83bc8d3b07b433f93a713f629f427d87730e9e290c548817b09c2139c9524367a48e171427184ee82c3063c0f68177014201f48f58589256e4d042d884110f36288c18689fb06ce12ec0b48161096a2a140728a8b14721ae434e8a908f3701f48f58585014205dc0c78589274616c45f3863328ae4d0409690f704524d148b18e271c4a38742b085230aba1e6c2bc545782ee063c9a0807d23d6510417b83250b62104425a84bb27c22a1454593b50402231a9f0c68b26f94e8e9a081ed28aa4e8c8c9534193020a2c4ae418f83da05dc03e865f10d6063c8f5888f0b121a2c44b92e7274e22bc8c488a914864b0c27d418f80fa21240bb812d014201f433391eb288e223c2c285890d16063c0b68171097622a444f9341087e4f829d1d2e305164e8a892d12509f5515650a828b15311b4e36980e4a8a70c546315451a68a458aa27c28d107951361cf8af89bbf09ac6ef53b186360a2c9d8544b82461162a23d4472896223c18a882ca8970c341878838a88f05dc438831b10512966a238a58a89325fc4fec28f12ad21ee54b828f13f9217e43d885f10fd511e14789e6a88b19fc1fe484b90960d5c1ac883e9097212c1aa8878a8870a2c0f7868511660d64475544190260a2c3fc543f804202caa1ec7df05161f5aa1dc28b13d1217e146885e90bb50ec42e4acb95960a5c14789dca87721d41468870a68f199c32f864890db21b414688ac94134d1c9a084b3106527de8f5888b897e318a433c9f71116219a4fbc9f7051e0a2c54449f793ee0a5c504488b91160a344515439923a0a2c47451eba87243dc54a828b142143de87b91eaa87350e44554c63a876318c416828d104d50ee48d88370516239aa1cd0f7111d4f2e33693cb124150de25f84b5141550d608c848687470e8c0325433864a19b4a0f911f054e501a996c01326594f3e333865f279d50c62e28784a7cf19b425193c727cd50be81c8e1f0592401213ac0bf04e9507618483030fb50c064098301100550661a78a6c95af014456b407d810201f2a08c6670cbe192c32484eb0be9027e12c809ea817411c6c683ed203129860c08a60a7f3402c2cf9008a7c71a241ba5365848e090c179532f89364eaa989c4e51231026604c941e9217455419246858d0a0dd203ec90b01fe4f6403e916b0cda47449e384a9094e0e7c1d394012502110c4c8c3930781242e8b5866d0852264448591d126263b4c25481ff27f20922989c6750ce619b405680a901de03dc89092f103ba129c1d381212501242e21481ff0482242a8c7d365265d242e8b5899112c219b48e8832515f245540ad8543074e50448c794192272048ca0e9281004a309404f48bd896610c449d890b0d9e22f28e8d1d126264d9625f93e2a6274744989940aa3a3474425f84b326c94746a0584b523a150b62a183aea85741c42cf906ea8530f8c7235419a55a5064a0f5391a722168c2cf8d2aa72334a42d08d3492eb25d451b8a6b069e25fa4c2d3911309509e0618064a7f3018c9fc8543070a165c8c7921b0ad24554898812322724a0497c80250302027aa12c53b16cd508e02f93f8a84307cc0f381ed116d507e2b48262a83b50440ff82a525f1506e0fa80af01f5506600f82b2a82f44e42444ed383863b4aa0ac0c302ae0192a05d40b127d50062859400a827006c0098219223e0192a08d3730491503e15e8fb4a81b403470b82c11f51502e48e828d11d15026a0488f0a7234e440998930a81323e414688da9c9f393c72e83e11c7d491e333865f0bd619225bbcaa716ed43f651190fd154e491a978d3c725e143f6a0490fd02ee0c6c3ec54098ff6204c18a87de92f30d241aa835712f14f660e193d8a80f0c94a02c24105e94fb62e393eca7bb199c32f84e50c954746505828d151528fe8e88543077906661aa93dd147e0662a01c2670686098a53dc41f14f550062868596903317b440c418f83ca0d549ee8a3f031d4f461aa834912ed25d64ba896b069628aa4bac355069225d24c8c51727a1257e4c8828d06aa0d5c4af499186aa0d5c4c853f98cea199c339865f27f14fde2b383d4a7af4fdc9eb53ff8b8e1e129fec6750ce64fee047808d03b94fe68f78226a7ef151412453f5875e0efa495c4b312554fce25987e6a7e312cc472464f8382193a9f7c489092217142f853eda786123297bc38925ed4fae2098808a7d30c544d353e78882231a659c0c7010232ca9f2c12f13514f8e2598936a7c3463427153df896a2a2a9e4c4e727910c263ef830910014ba69748a430eaa1caa9eec1e506aa0dd234ec1710d39258628a85190b2d0d7e4b0835ea7b70bc4177815704454f660e9810281af0d3c06b53d7844e09229eac1cb02954f4e251847907794f4628d85968c2f05bc1a78616a79f17ac32353cd873e128a8f0d13922a92d365a6835302de47829e5c39f277124862c88920986f419c61b90549ccb399422f8e46a793111455753c787120e1425153c58762040a9e1c3890ba2147a9e0c5c5094d4efe1d7806105e94ef61d783bca77710bc24753b98882128a9dbc51f276b11048aa53b381a607723d3c35722ea1e9a9bec1f306aa4df29d8c30f11b54ebe18681768ea3) (ReplayFast.packedGroup 6 0x3904236845f1ccd489e02b922689b3026c26c8186a74f439c2338e70a44b14b40188471244a17a28d7c2850526280a3bec0c501f515162a282208acb15948d7877ca683266413789b8a58b11cc61049d191aa232c14688c291a3274446b84b311a1274625f89d0a57f331c7a682351cf910162a184050b2d4a4e1358bf0a4fb266c4dd828d139149a670c8e2908ca388292bc64916c2192a91fcd1f07b60f9c6914ec187b63b02913c54504452fc611a8bf0a3bb47742388467207d477680e8469202945d67b9846f1be543f601d8477247d400e0b28dfc9cc316ec2f34ad78512237a554c03108e245ba52cc04f009a3a0a529c5d12895284e1ee83e71ecd28066c783df20590c2695f84bf14010c0618483008f5339842328e4286f31a241bc4309a83a0c6c18445a58f521692500c4b9122926160b28e1692db2aa425a8930925712fc25c892a81fb070c0e980fc92bf0e141c183bc9153048c246487b84a64b92264c61902e21322424c0c524ad174e08c85d28e3f2d2438f83368da70d2453c46cf82d613c2366c54115ad1b2e20f92dc86030c043f546b989e2124234ec44509e510062b3840107a10cd60cc895f06b651220dccae103720cd20ccca13052e21ea0c7c4e50c8d03969d3884681af07c43664099a22a20c203ec65f01ae296407286670cda01f410092090c96099ca0884eb125a07fc2e3839325b20264a0f801f028e06a40e1940705e2057e511937080fb296403e815f031e0664801943927ae49f41a8861b24d219ec9eb81f123b9066641d9447105a20e441492690cf60d5c0f991750d09063e0cc84bf03d2035c52c858900fa199c2bd84210d961b3c95b818f0cfe0f0c96284fa833329642c4807d288e1ae20afc0d701ca29642c485870b0a01f4333866d02f24b9412c83430402453c9e1843503fe2eb40af8199200650e4a1e93d70bb2280487e8d91205e0f9482541999076511c4168835107220a42ec929282bf199c03e8a590b12035c972914f02be12fc0c7c4210d961a740bb415f80fa29642c480d70cce4b948a785850b0e08040bc834327862eb425f92e71151035e0cc8a5900fa16c420880d702be50e49d8943d27ae078c0c7927d02de0d3c34186cd814a489a0c7c5870b0a199c100920912da147a0afd447104620a49f0882c81af29642d884110b1219b4424818f097e07a49a092b702ee04b405280d705ee288c1868a6d02de0d3c3fb85810ca2294c36640d7814a04b40f493e114da05bc1a780d70b02057c369418f909212fc0c7496d8cbe199c32592470b8e25b4277418f81ca29640cc826704b207fc10085870b0a01f4336818f1402147c87e92471309212652c85b1082201f4a2384bf109205dc9f0888e930b05149a08177130a029469d53d791b60a2c47853b1916e0a2c459527d920a0a2c46e4a0194b2161c2c280e504ce07fc10082592866147a470cd8701b633d244bc89106b621c2367c89714020a2c53e46cba8aa22ba0ccc66700fa29642c493d70af6066434186cb2006238448988b711e202e420d85d90d9e2d248dc89050ee624643a7818507f60f0c93e52e380a2084293ec4b324fa245a470d3b10516510c45988e10e56106c3bd8b488d9715ec03e8a590b124f5c25f8199a84205dca1c934128aa4adc096835b0cfe066453e92e307fa1b2c1ca8a23096a2be454541998cfe0d6c096830d0332037c36553d7a88e508435c882d104620a441d882f26121cac3bd841316911ae625f86b902ed48061ab9200a74f513c42053a38aea18f252cc07d111601f48f5485f94b2217a974c34f06a2260a801c8eb0516247a454c177111e225c43588af25d222a2800d00120160f84801538d86ae0d44536537d806602ca0ccc12d033148c6132934ca24740bc80e83e1209530ce4b094010be9239661988e51505284e43d828b142523961458a0286cf0d9c4444865811e0d12419c3e11c911e6e81a860f20710d9e44e828d10c9058651d82fd14b903969188589106610849be858702c202841b380b101564e343bc912301ca019c12482010f3612fc25988e4a71b07c434184fa86cf48c42c4883308424df40f881610d06028403e866703ee12fc0ff82650b620d9c99680b309f6023c9fe8779068a448c45e80e502b6019c9eb537d906648c42c481610cce197c9be80b1015612fc25984b911ca192c27588e305162452472c1f10af619b4472828b016e247c489938d122d23960f8857b0cda23ac47088e501724e36978839528894df60b084b3097e0bdc41981f124621624341857b064a4df446f8913122e02dc9c683fca6fb0a2c459937d11b503960f880e5097e02e405b88e0906748c493492310b120584341807d0af612fc25984b9105a20bc4138833106207cc05f93a3072a0ff29d1c20127cd1e6e05580b10cce197c336864b2822067c0d2879a86cf07fca1f8366a54b0f8485f486d90da2242918c16100fa222a900c35114d543de3d0863894b3296414b943a8fa3107c44647a783e61a2c3d343678b0a2f9c333865f03fe0804904864b0166231c04783668d73223c45781f30d164c24395877b25ce13ea0c7d4410fa1058603e8161287220e20b0c177014201f433a86670ce6197c336818f02c202c405591eb288210842c285870b12463434e94550b6219243258b61033e069435c90f70492))))) (q (q (q (ReplayFast.packedGroup 6 0x19542288903149e16ba19bc331050209fc3e2824b121e0b5616a817686670cdc460833308224992199c943123a0ddc0f9867f09f64e2c3b987750e321e8419880c504fe092c936890f0c360ccc31d8453857605da1bbc331069a49b44874337928624741ac8331018a09fc125867f24da1c7c48783370e3a1c6436a87bd08a60fac31e43318b1624fc2ca892708321a1c3a984fb0efe1cb448e857b12860cc42c5893f0cce49541bb834d118221ec487475383e624722bdce651182162c49f8595124e1064343865f0af6462449e81b70db2243a0dbc3c50c3a05cc5a984cb0eda06dc3a983fa9ccb079c198858b127e165449384190d0e13ec3bf872d123a49541aa81768e3f092c129871f121d0cc62c5893f0662230448e8297052620e442488d686631654493858b127e106434381e709f61dcc3bf87190e5a0cc26e6c839052e2472198c58b127e19b448e817705260d549f1911911ae0bdc1098a4d05de092c129829d121e05bc19842d5840e084c16a89028cab05dc32a883924ba249c20d834905ee4e2a32ad2152492081c109824b1206247416ac29f069207cc345911708a20dd432a87290e220b526d0c17714464c22639c491161e12324b7c5bb021e25ba637c47f18c314bc1c94c5b9dae3cac1978f3e989b13fc6d046538826194a61fc0b924e130be1e284ca9857181c524c32b05e5132e27d8a490995309e1f08f6c9847127c1de40d78842035a60fc67d2745306e29382fe8b4b10942d291b683730d440dc4c0fa3ba49a25eccbd91b9a369c1f38dbe97b32f641f483ed21bd2f6685783eb21352f465e883e907da436a5e8d0ab07d6425a5e6c52b0a4e14b48774bb386324c125d1d0db07be43325c3d1550d412c2e57c8be7230d2b6e46385ae8d2b1a5410749e995b608245e68ba316162ecc61783690cea198c1b5836d185616bc2cf89ef13d20a7c4f04adb974605446078b0b170e30bc5d18bb3166e1bcc35580a102a22f6456d91d5009a2f425eccb0b170e30bc5d18bb3166e1bbc3728151261a306c37d8c2b0b3e2f6414c4b0b985e0da41b687d5183e09941f28b0a981f08bc6154bd981be0ed46114bb382a209ac5c34b8f871645ec1f48dc6962f452c01a814695d339942368463214116d657484551766168c3398661082216d457a86690392074458b8265181e0d140d68974962f31bc57483eb162d2ba662d8c3f15d2309c1b8803108aa04e4293837b071a1cc45ec810118e652446308c4d18ca2e3c3b88c6e97b32ba461384f509f22f6404283d3189a31861f08c6e987f0dc45748c2708ba11ac2338c6118e52f665748c2706e200c45ec837b03f21a448ab8051187d4d6617d885e98c34d64630549581b63652574c371076e2ba422a83b1187e19cc33084f9292a16bc2165495805203545d98d9518dd524e24a931a97b3043c0868bd8a92316f42dd8bd997b24dd4630548f883e517aa46c10f08d2522e2dd843ca913522470a84651c1d522623884671fe9521e01f80b2a90b05fc092515da2ba093aa41c6ed049d520646a894f025a26aa0dcc2fd053e186c2ec81b90e0e0b320dcc70d0e3206e2a3fc1f5015e06baa3cc5c508f217ba0c1c18328f151a60199468a8fb44c45299154a8f706143178342a8f305fc0124c55802a3152a3bc43f274a4bac25286650c12072c890851f079e138aa3ac4a50946074c336840ca507061494154738c4e18ac28f5471893a0e622d9c68d0b6551be01f8093016551b601e8204a8d7003405351f788ee47daa34c0930049519e0488024a8cb02340499144a8c718542ae5461804e01baa2fc68709f5517631b85290af109be05f826ea41f4934285920e8acb07ec2b2538b83e64e2a37cc6f90ef646da5fdc09d17f543ee87d8226a8b7182425454598d7a0abaa2bcf9f1f060f946b754558b9a172433b544ba28242f2a24c0c904fd494e2e185c10ced239629885f68e37460c316856f0689114617c829f0e5e1c6c19940e983de494c0744379852e0de203ac45109c501ce03a800100e52136426899d10ae0a2c4e0436791ca0d9aa21c5470ced169e05f85a69597091c8de485d95962172426d443052e0a34426544393320a3c4295441804a486402b8280a87f270c42c829713a5131e24884c709111bde1a8835714cd169e2bf85a70dee09ca137c58304de04f413953a7a74e42b2938c41d24e150f62b583d0a87713ac3265439a3c244c2a19d0ff1eb1508e333865b0b5d04f63aa86f88203040422a4137827a001409b4d95809e167c291823b1b2916a634381e70b5150760dd83fa928b25144a7828d12955046087810d1f8d4f2611c822f1d35489e13c9226a7731a1c33f8a96a763267c14689c2964700a45914b6b8a522daa5b4c02d16d143f60d390fca74b18149dc52858b064a125b1c02b16c54d5e31393c8a4eb188c9d251878c1a4d5a5f3c54b24e928fe2b38be689570554255475f821e1d7a35fc4230d7d257e4af8a3e9b0b0fac1ee8d849b3b461c9d883e707d60f746ce5407a80e50441f383eb1b0150466c383ed2025501e81b901b07d2363a808c3dd202110062678400a80303d41dc53fd8c2618547d253f38942116a9f3c4bf27e545d68ba846b08da380a9efce011f463cec1fb8fa6a7af159c1e853b1a7620f7c1f49090a76336941ed8db29c83183c91247cd8f9a) (ReplayFast.packedGroup 6 0x10e41f683e51f863f245e789e903be0fac7e284cf080233748ca876d07ae0f4400a842901051db61f6843913d2077c2008cdd179e0f947e183eb1f8a3f24267843d023a0ed47e585130a32116c57c91f10ea73a44348c7631e5d10060ef83ed07d610e47e289e9179e3f241f28fc300ce10047e384cf087a04741de83ff07a60f4404d851927e60772200c3ed08723f2c3a9843907da10047e78381085e009c7e583eb1f8a0f947e18b7907fe3b9c38f81fb010e3a4411a804d0f221a44a08876c8f231a8c03881650edb456c7044401870210bc1f684391f96148c1f58fc507ca3f0c2dd84011f822de41ff8ee70c1e1c7c748853d046a1dc48a3471f970e486a200c3ed08721c7c7e540a388c6028a0efc43907da3cbc1f58fc5038a0f947e18fcb0ec63a440ef842b084e453c8f684010f7a486c99c82412261100690e8be704460ef4289876d07a9077e21c83ed1e5e3f2c3b18e910b3e148c7e483eb1f8a077c1f28fc3080208a43de83b516f2337477380db0f22518c3e2c2411f551e462b18087004e1e343ca87910dda1aac35a879d23a601cc053857902ca2d323dec24307791d8e21c83ed0b3e148c1f58fc51f920f947e1822f0a7a155c3c686ed0d261144773809d16f21d8c7e044019e5e070c90e8401076a03e47e087bd099e3f1c25284951146273c1488a888f7b15cc3b6c015010510067e58f2f19ba0ef492080db04762de41ff921b17ce215c8aa840124a11d8e8b3839b092a0fc43b18fc68df711d432a42998dde1bec14c47539f821c7e2838f2e8dab09ac4ce457387ae125c5ff4507804e5252269c56b09a60f5a24bcbfb145a0f4a21ec09708060f4a21cc43d0872125c7098e110a46141c707800f06ee3852283c439258a384224bc43d0f6e4b447fd8ff70a52003c7f8839d88f63082007c4950a760df430784610b761b54007800b073a1d04349873f0f161e343c185730bbd10f621c843d0762382c9688fd6887b0fac21c8fe925a2383221cc3eb087a10e47f583b11fb110e61f283eb184210e421e8497021e0e04042845d005a148c28383b70762337c4818fd102ca183c04e896f1dd20b1c0fd91bd1f5a08a41208f311d2614f4026871d84d61a52283c52307ca0fac6108439087a125c22e802d01423fa47ee8fd308fe027404b83b31fde3bb4671860f02ca25bc16391bd1f5e090479985b101fe3a5413d876c892f125c239871f1fd1125e7ea83b11fcd10f6610845d005a0fac21e8473092e141c38e8fe7076e1f14672471d821e1b562dd853b0a521254307843b0eb61d6434b8a1e8a0f3fcc0518feb076e33a224bcc21087a11cc23f845d07d63fbc7fa80a3076e33aa21ecc2107d63fa421e8ffb08f21c742838ff0887b0fac38e8439002a00b42998ff702ca10f221ccc21005a0fac21c850d092e1d4c23984791fd23fec0b283b10daa3f5a3a9c7bd0ea6243c1d88fd4921f1ef43a98497005a3fcc3e2d4951e691d4e24b8c210f8a141a051c165021e0e0401680a28a0f0594087838108ba00b41d889030147013c24a87530a0e140c1ce87450d921ab40088135014601b2481cfd708fe3f6a3e2c497184211745b485bb07623ee43a9c165021e00b4027849508761d4c3b047bd892e019c21c85190a1a308422e802d07060fac1f280a11fd23f747f3847f0ade3fbc776852902ca3fac307896f058e46f47d782411e66218c2d880ff1d2a1db606d859f04d621a224bc4390abe308422e83eb07ca1c7423f84730eda338c7ee8fe71fde0ecc2b78381021e14a42dd8feb1fa6468c24b476d98420fac21c871d08e611fc2af845d07ca0edc6728ce119d60e04087856f0a5216ec1d88cb919be07ec6748497892a14ec24b471d9fd20edc673443998420fac1f284390e3a0edc3b68ce708e633923b6c3e507d610e438e87bd184200b43b6847f08e63f7c7fa816507aa0ffc7ea8045087a3fca3b6c3e507d610e438e87bd18423f847f883d508f21db41ff8fd702ca00b436ac0451fee10f69c3933c8873308422e83eb07ca043c21e8fe11fd20f5c1ea83b709860fc41ff8ce71fae013c24a8438887b043c610845d07d60f9423f843d0f8a0edc1d88ceb19c233a466f85bb07aa14ec24a83f10daa10ea3e2cce31fba3fbc1d983d707aa3fac7e984c307e214ec24a86d5291510f6610847f021e117401683eb07ca10f47ee89031fdd10f6610847f021e11741f2890f0f8a16ec0878495087a10ec24e931a921f0ec4610845d08fe043c01683e51fa23f6c481c3d702ca130ca458761237a1b243568229168d1f160278fe507ae0f5424a84c307e210e6a3884388f7b0e3c61046d58daa1d6a3b6cfe5161e3fea3a9c6c90d5a04d4052806c8e3f0ec47eb471d9fd23f745878fe68e331a4c5ca443d87623fdc7f18fd9161e0f541eb804f1fe60fc4261810f092a51c421e46d58e7e0e5a32ac5c50c7b133c22c463b84260a020cac16f06a606522bdc57b10b60a5c4e2457b85260a54448445184d62cda1bbc47f18410cce4b1897925d225c2198c26b26fd0c16267830485ab0ddc1988333127e2474936890f018a09fc140829311ae092c16a43778666373449f433789ee470a199d2a3123a0ccc41c829111ae0a5c49f81f3128619fc19b80d1124e106c27d877f0e5a0ddc1098da086ef05dc1ab833104fa092c129890f0c36)) (q (ReplayFast.packedGroup 6 0x45ec37d8db6899b0fdc16c826d0b3e08ac293855d000e11ac3c6912d0dda0ed41d98ec908a23c8c2a98bd8800f1e5439c878d225a09b41c28059006e009416c83f70a4e08ac1da83ed071a0f84266917d1b56001c04e826b1ab513361c28059006e0094a3480911d7a3c44135800684db0e1402c8037004a0b641fb852704560ed41368ec70a7a1db446185590f1a1e543768739099a1952461c6150c1e444c2f290de8edb0b641da826d1d8e14f41fb85270456155c3ca87390eda19562938dbd005e0f8c1c690c1171e117422f846b21aa195486f476d85b208ac1da826d1d8e14f41fb85270aae1e34376838500b200dc01284cda8d2024486085051e4109b61c2805907ee09b41f48d5528d23b02136c2d90b460e1402c8037004a0fdc1da85b104560ecc1f4826d28d202442d185270a7a155c3ca87390f1a44b41ed8f19219609ac003838d08be11b486390fd1ca909b6293853d0aae1e5439c878d225a36745c7809d012e357413d826b133a001c123838d1b1e117422f8b711b8609b46bd43f7876a0ecc02c838507ee13347868553006e24f401244cd87660fdc75b826b05b20ed484c85a30b6208ac02c8385006e00943b68da501be13344ce808110d11db61c28059006e00941d98eb70a7a0ed42d89469214642444ce8247203618542ad8f1f0f19154e02c83850066519a228c26b0ac62a3c004824e87ef0b64115859f0a460fdc29e85570f1a1bb41da83b300b20e1401b8025010a1144a348091227a1db41ee88c30aa51db684585051e1111462cf85230a7a155c3c686ed0eda367c228893d1e111db6042876d127b02746ce476d8b3e148c29e85570f1a1bb43b683eb1ab2230e135824e8edb158c1f58d5887ef0ed41d98059070a3ac41ee8eaf28d20fda2f2c2472621154e0198059070a51a401280911e0d0b6602c8385006e009426683b5070a016401b80250766154c1da82d9070a016401b802504564dec2f280810ed7230c25f899e8bcb00dc04185b1048e444c631816723ce472405582668aa702740488d9c899b486412a827a85b313341c28059006e00941da85b104560ecc2a985e50ed62f4416c8dba8ed702448518093133a1c1459d45e587660ed4115838500b200dc01284cd0aa6091c2f280930e0a4a9484b470587ce1c123b1c26b1bcd17962f2876d203117962d885e48dab4d6463145e59202461c8c745538b62436c2f28247208e154c76880910156428c8b1907f1e5239bc13582c313c11796768885701be372404890a30daa3ca2266c38500b20ed41d984cd2502154e5e88dc8899b0e1401b808100b200941da85b104560ecc9408d9d013a48f44ce8b3b05b32f441f38da284570ecc49e83b50b6208a492685210a620b641158239045e13347638ec91d3e167c4b8860f1bae00c41c687330e6a1a5c3ce85530a02517475344cd845608bc11c82d9045249342988521076624f41da85b10b4613347518ed512e2183c6ed8031071a1cdc399878b0d2e154c28185e505923ab2266c3e705b108ae16c83b504563b441f38ec484570ed4266822b206a08a419544cd84560b641f3822906561d8a16cc229249a14c428683b3127a0ed42d8896305b208ac1179019212e42ac2d089711c8a133400f905305922904639870587ba423a266c229076a16c41d982d9045e08ac80c90ab212e16844b8924d12c6143c01b8059070a009404284cd05660cb412c8f0b0ac60944376879928ba414a266ce452156425c2d085b11f960b045e88da304ca428c785826b13c10b661d98229249a258c298893d006e0ed42d88059070a3ac475a8eb70b424f244b882d9004a0f741f58eaf0126353216ccdd50472168416c848d14820b2475243f787d6353216cc107085e048c748870507ee16f416087ad14820414221844705460f745238a4b05b205cc30e84cd0ed61c3a4b8c037076a01641c2808312e2045c1938397231d25c68e492f923b524f601b822908ba4934298893d12c625c490b846106463aca4b8c45d045e1184237909f064639124b1c531228608bc75c493d88ba11ac49e845f08da3b2c1918ddc927b1174117893d08be051c08c90e6927b11b4738490fa35e27d41448a82920713cc27888fb899e12323e2d2ef09e5077e28c81de8f7b0e141d293b68f631ec43de8287050a22323dec869052227e23c8c0c701820f52227c385074a0554253844f0a3d1db681a83e91b191d8e823822f1d451d7e2c5807c8ea7118c3af4741865e286412846b7818a0a02348c177097e23c221cc4232595100691a8136872f18349cf426d899e294a0efc25710c505760ef815d08720fb41cb8fab048209b21cbc43907da0e5c79742338a7a08ca1cbc3ed087205743cb82291f96148c2cf946283bf10e41f68fcb07da10e40ae82290d5a077c66e8f2f01b61d8c0398e9102d21f120efc15d07da10e47e582430ea5057621c83ed07d63f142008cdd076a3f047e5815d1f8e077c7488523001e1b0c7e7426d9d22077e1f684390d223f2a0aec3ed08723f2c1f58fc5080233741da8fc10a760df40ef8bcb13d22f3c7e483e51f86133c5fd843d1dce04740fd80870df63f3c307876d02da072c04d88fb07a614641f891f708b2116c704845d09262be40168397240e1d143a08e910dea1adc3b2876300a22cdc260801104da04a40ae80a68edb) (ReplayFast.packedGroup 6 0x130c27840e98d0203a2215c0210fad0fe625c87ea87eb029439242db83120b6a183c38507122bc41fa87da85b712fc1c28389094a074c1c393c70cda103c0e5866509c605342fd8af109261fa43ed87eb0fc21f4c20981e702e21a0c1e284fb185e1ddc3b986570e221d3c57082db14860fe4183939287f7206c3f242a383a219da0dbc11103270cbc1518703237d06460bc833e82f72db44bc40d18a824b8a05ec6650c9100863fd802101a220240c880bd083247fc40840bd82f602f43f78389070e0644941880f02e2205430c867f06b6079c0c9880b242246e409385d5241906460bd80bd100a20543f780d127d64d2205ec0d11012104c0bd87ef00420fec402816f03ce0e0c1c3842b22ca367440880a10afa1a1ca4781b70eea203c8c880bd09ca202c0c887de88570344404841302f61fbc01083fb100a079c21588110afa1a1ca478775232206dc40780bd09ca202c30b87fa87f7031428e80230a220064129827b11fe081410982b082f7008406280d1070e20249329299100a05ec93a880f16a61da43b9842b10221f7c0f6948e82f700840bd880f102a0fec408867d01a220242be80c5253220149328411036d05ee01081f5015e03141b683830a2e0e1c1c484f5175a05ec0ee866710920a0488e87bf26e10fee010842b24c90fd625f880287df12fc40b43bb8cda09f20cac51d0a220e0c1c485f1090d02f61c38389182d00863e780d11012105c28e851107060e141c3838903e22f445ec880f2506201401080bd102a19fc30d84fb0eea46443d083bb07ea204c0ca87ef09ce202c2f785d70c720f848444195814a06521ddc7cf01a2202420b81f1017a205433f84fb0ee60e241c38bd9101e4a0c402836310260e141c485ff0bfa2004578880c817b0e241c38bd9101e4a0c4028bd10f9e03444048417168213943f7880b014a05bc40986830fee04bc3ef402197b2203c5e887cf03e2034440484170172008400c8387071202f43a583ef077619fc3a643bb8f9e0344404841717a202e40f880bd0e960fbc5ec880f0776008400c8387071213ec3ba919107f61d3640a8b4109ca02cc405845f1b590fee1c48387250620140ca83fa8e971f3c5ec880f07760e1c1c480a507f71fbc5d6865b245902f63a5874d0e9e1de405e83fa97b3034440487cf03e2105c1dd8bd9197213ec63a8772997319e49164c7581a220243b48b53255620125ecc7cf03e2034440484170776008400c8c7501652f463e781f101a2202420b83bb004200645e880b317b2203c63ad22d01a2202433c865b09f621ec3b992cf1009064e09985dd03250eee40887cf01a2202420e80b907060e141c3842d03e21a1c6ce80a107764492629c0a501d503462ca8385070e03442074bff8396070c0d64bd982f649ea5e8c383070e1f1a40dc4bf10352f2e06890f89317262c83d4b8f893644e408f814a96db0d641994979866625e45b64b87945628dc528834d2715135e33b84d7170d1b3e36784f2970f515422c409f8302027a58ccc7507da2c625b8d3b113a52d361f683e318a52d1e0f392629357269c4d5828d13292cf605f858327592cee9fd93b2951b4a2c46a4a19951a286211fc23f052a0a4c4164a19946e286443a4a8d951a21c414a89a6951b0a4c14b884e951322b41488a9694430a4c444472989721ca250fd39b117e04cc47c426d84da2352412c91f096a2a32394c8cf097e272a18bd25d27ee0c5a38fc50d16791bae423828b12b51a160919154899b0f848134317a29e09f216cc09324c109b641b8291123508fe41288cb052e2352115c42110e907960f285a323f5079684b85a12155001e16c80070aa60ed42d883b3062e246c13682850456239c93288bf03ca081c03388f90d860c2c1aa893f211a1a1439486eb047e183c80e83e720710c5e16c80070102154c1da85b1062e1334115928a899b02041da85b10d421334898918e899b02041da8be70d420ecc174871f280d0c5e0408a2106230c5c188869085b3001c0408553076a444c16c8a1f02ee1334188830d1385133648e829311ad0b6600380812621001e2a98037076a01642668243000e2a2488982d914452a3e48f835112090b66889801f0b620e148c382d9250e045c2a391e7075e059c92e8c62951313341da85b10486001c1c2918f074a2a243368605151e09f410092a0951f0ed42d889f6951305542538443149e0e1410081df089d293e8f58c63097a0d9a525cc63096a219a523c4bf27e1133601b84cc943f444c30a908d0c26168486e4a19852226aa4e7d43f139e0a54149888e939f22ac1488a9492e322744b889c8933b49748a7497185222a0a4b1c295052e26ea49ec35b14dd1c7e02c854b236603141b68037070a03cc9fd81dd004a048438f82651459230e87f942a8edb110c2464655933e0a3c42c4553848e0caa266c05901050fde333827c85b3007c00b927e84db020446a400784da0fdc1f382d9076a133400386150c1e3a7c2f28ec8800f133416c826d0b3e0e1402c8037004a0fdc29383b5045614f42ab878d000e1bb489684510c2a183c23685531bca3c8c9af8ef48aa70ed41d985531279133616c826d0b3e08ac1fb85270aba001c22e878d225a1bb41c28059006e00941da83b308be11b4266865501221db42288de526463c723b6cdd726463b0a32acd9d07da))) (q (q (ReplayFast.packedGroup 6 0x46f49c042cd95ea302c5998381021e13d41328b0918ca301c04481d715ea2ccc0088c190bca2b64014897114420b34383870d0ce6076c33084f7039211540808139017608d40fc86950d3609a437492d524b216bc5d080fb10cd13d60088c190b8e075c339866903b6198427b81d1068a0dcc1418ba1054316bc8e8401186e20b241508b0904ca2e140fd84f509ee2bd4583935306e20b241508b091816043c2dd838108aa149409c87ab0dc21b7c56c8029017600440458c51180d1b7e27a84f703ae2bd4583935306e20b2460584690b760e0422a8247237a4934600850b05ae4ddc60242a189ea13dc0eb8af5160e4d4c1b882c91816043c2dd838108aa149409c802d05422e140fd80870f561b7c34d80bb15b2091c8de8c0107da30523d5c56318290a8627a84f703ae2bd4583935306e200b41648c0b021e16ec1c084550a4a04e46328c0701122cd460091bd157e091c1508c1515b207e402687aa966b0dc41648c6507c6301a583c97117920b2459641d79442075c5fe8be505920dc2337c3d126e1075e5108971178a171c33781d70202081c17982af0cd207441a28c6504ca2fac5fc83e5160d25c64b882bd06e125c614e8a210b6a19a40e8837105822f941a18c19271217946058ad9005211540808139046a01344b8846300e21a8c356912d0e764b543e0829f180211fc4844ae188aa2b3c5d2804d0a4e2c8c8d4880a95b72ce42da4ac984d6167c14c475780261d5a555c59f231d29860208483046128861b882c7058628840808c1894430bdc33781d7040e0bcc88c4a058582300a4e5c9cb006200ac56449cb966a00a456e49b3845a434224ec49512f2127498a499d806a050a200c031080125e624a916692c7258c61a497182ca2b624b6cc3518fa258e1f08c5692571ba4491c6ab101502ee026804f017524862c98018918f00548bb48bd80661ff243bc87711c612fc5024877897212ec47447298e52272c25d88d68e831d0449384b312451d0625a8b44820b16f429486370ac6179c3d686ed020a1d02431c2c702c625ba407c80f02aa129242ac7370e661e2c34b89b2909b45b4941467d884209c221cc67d0aea10e2424d12d169e0b44192482189ce0f5a40fc47f0781206e223813f0911205e495911512d901860308aaa819f033c0124815883e4f82409c0b1015615f20b5c43f02d613949ea4811884a07c48da480f89462be430282b085330a6459b46238c46192213ac58304e920361208ba7040915768a480d08ab7168c07180730d5a1e5c27ec55d09fa156a405c0292669150e2a1944290130c2c9f0401980324a7a0efc01903bd201e00c9468900b0064a394803803251da400c01915b5060e00c81828ff70064a2047f980324aca3f7c019250d1fb600c92ac8fd700645304175803205d23f4c01927951f9e00c94128fcb006449047e180324c1a3efc019232d1f7600c92f88fb700645c545938032164a3ecc01925751f5e00c88768fa7006494047cf8032487a3dfc019118d1ec600c88628f13006489b461f8032187a3bec019223d15f600c912080ef006403b40258032009228fc0190a3d008e2be85750cfa186401187c30c711dde8a7849727ae5122218c43102ed0a8e0e782a28e23143c38846bf8cfa1afa0c7c623031d0de60f783788eab090c907407582fe01d2345c68b27711d3600c92188e971a0c45e471383e24492388c51527d91afe14786be8e1f0e2c91f47098c0e2dda0f0c1e123251c0e21093a08d030d2497443a3819e0e8a328ca2d266d1906063914484e7493c8cc827281cf039c27d40d782de035a31fc63f08be118c70c463f9c4211b480a463b8c82194431f461d933a311230bc1a70bfb024c93945fb809e150411693828a2f00c428b451d884a21ca28dc031021e145e9b5838c8a230d4c51d44db83ce1084052912488571ec442643fb89c6137431184f287f30fe41ab835513190fe6522835912cd0fbe6b48f6707da3e1a136c97112c6288442a423f847e09b21c4c423082a20ba1c3d12f237d0e167cf8c271f050e0e60e8db521260f946d3436588261d42180d14116a10b6e0e9840e85af149c5af853b23610b3e03e8408832b13ac244417383ea02bc3be414d818a18ea011c7550e4610541e2941d24bd008687b87748033008c1c1801907120b6c1fc83fb0912049c0a1838905b60e0c1fc83fb09120654180838507122bc416d851d00460e0c00c81470562121c96c85d514460e141c48301094a0b6c9e3866d070e074c20783ef0cca136c0a685fb15e20d943f58803104205dc40381ed02e60a7c16b87130e1e2d5c38487f9059e0d240104365870a0e2418084a505b64f1c336838703a6103c1f7866509b605342fd8af1097e1a0c3ed87e90fb21f741b2861d053e2b8438787110e121e241678583069210aa180c3010a3a144428d85170fce12fc40f430189660c021f7c3ef0fc10c1e7a08f4507c23d3a0dbc5bf036d0b6e28e85110a36145c16d93e705b6207c180c4b50fd50b6e28e8023070a0e1c1c48af1278e129418385fb0cca19b40a681cb03a6138c180840f05b612fc1f78821056205dc1a18807053e0b5c389872316a50b6e3f5838507122bc49e384a50396199418385fd0a3a008c15887d906861f7414f81b905b61fb427587d28bfb0fec1fcc4bb07f117be063840e8baf) (ReplayFast.packedGroup 6 0x3d2c11d90409a83402479f823b19d934fe026853d2705348e67783ed19f9339e1f29028994b329495f4ce5a83205da49ec5ed0f7d0aae12d82ab068514462888a268d031a0449e4c8f8afa129a644c265238223925cbc7bf17a91ea63d48c8907c2323a3d4c3ed07c6348a2fdcf5d20b6342c75485fb1e01131e8718b97213a1ea2244c489023a131a670d2af1ae5008633f802109f51b3613586cc99bf0c6c9d74cdd81f203c40ee4cb98b8e4f6a19bc337095931f6346864a98eb17140924c6981360f4a632c8bd0445315e1ee8d129033206462b45b582a216d262bd3cf0f7d31462928ae29877060c26e4bd188ae1f3218cc34502fa28841a0431386d61df401281dd023e0bd2185c31106320c2c189891c86330c640bb4a8182aa2f4218ec60915010c6618e831911e130d61b481dc985f148c61745ad8d1a16b43339256985f08d429e8c02984f131408e848c983b0f746d84ae3846a2b8a431c02910c530661d38024940336145004c1798760f948844c158c4613ca605c8c511960c3c46b4c079ebe332411a8e7e980b516c1134c03a44601ca600c5270a463dc25fec7dd176d2fe68018cd497d7059c0b48c9297cb181c1784be1a5a645425ecc60705e92f562b8851e97a3110c2524b039606113c25549bd919612d44de469d8d3a13c25e7d19d0ae12f263058e6c90fb024c20746858d0a44c227bc369095a13dc43e4bc58cca15c4303462f8c5e4a6a5e0c54d0a3d2ef690e822697532ea451041c7838e076407d4a1fa736287c4974bafa872486a5d6c6bd0f091b7e5d286df030d06ae0fa81aa97530bac1708248974f16d43574ba581ee03bc0ee4ba18c1a234231dc7a10c7509de13b82f489b702e426d4b9b800e0ee2407d16d101d2e5e3d4847121c52e2e092802490fb18a428f4337866e182428f445588aa21f20b0c16115312a061d2854c90fb2a0425a891488ab12ec22a4873914221cc44f887d0372220a5c2c3bd0782109c90d4b7b83da20b25bbc36d0a8646925b9d4291ca92db669f8d4507c235025abc4bf113d182e236846f2151181e30586070a3d225620f88948ad715ac2564895884222525a9c177097e23d25a2c60f02ca0b5259dc4bf125d2ce66c6860f1b212cde092874c962b05a458a4b33966618543099080966b198c33a85ae8fd71fac1a24b33a01a183c8044b2d848e0f02590cc2517d12c5e6cb80df01b6341a58ac167192d26164c28cec961b0fec2774b09840e05440ee877d0d5d2c1e39d81690d5a01ca0d6c1cd038a06b2580c1a5033e0772141c46d02ca2c8c28b873b00160a0a57ec117144125c65b1860f12e21cca155c2ab0a3d2bd6207842c90ab183c235885516c52bce35e851e95c7013429e92de95c316d41134add822e009241fc52f28f104be56e812f105204cc411412f825e04c441f4add906221cc096884495b7435c86c859f1f190986152826100492b6604d81dc95a7096c2b84acf8a26098a562d2fb0fa92aae2be84a495430df41c08f78944319cc1584a0d900a1382502d13924b64d4a4ecc495021e16ec3018978939706040be80248f5f18445b982390f5e25c634b84fc92db462c5098f8707b63dc212fc25f03024a5a4b1c3ff243522f602f805b03b9219e09185d1166120f629291288ffb4bd40a9845a8faf14b491c476f847614f44ec46f188e21dbc3788b1e8f57129c0aa81468f531ea4736406187aa0f4c2b584de80230044030478980221ff238ec0111179150e00885428e1b0044a2c470780222cea26bc01109ad1c060088b168dc3004450646df80224fea35ec01124a51abe00890fa8d2b004457e467780222a82339c0110d790476008811c8cd300443eb466180221c02310c011232916de00886208b6b00448f744f980221e2227bc01122e113d600885b6898b00448a544ad802219da0eec01103b91156256891687e700440cd85b6801f1494007437182ca14b450242cd8a5a47e2141c6ad1015076e1bf81f901161c720ebc01507a507462dd87708023004427b8430839314542fa41398b720aca080c59f270502ee2628978802325c42da801101764e249ba8be0817700440eb89710b6a02ec5f08bd50bca2b4c22a810102722ce45e74139846a04e457a8971165a00a429384670f8227645cd40bb81764e1400881d709f2072412385e5237a4934590850d18fa46344b141c98cd2074405d8345002216d40e481db16c2099a0edc4550ce6198427b8bc118fa16bc55541c988aa04e40eb8af5039231a45908b9715e630d49028381007a1f044068c7d0e622dec8968771046a4b542dc82d1055d07261b881d70ce6076c33084f70b8e14c4080849b06e6005c141820504520a8457040bb859a00440eb8af50392074413281a908aa0dc409c83f30b8e17942988101017608a427a8b01158a2c540148adb161a149c23389d90f8113d60ed81d70392179413280fb18ca13d457185b507c62ce456e44f58202081c0ed86730502319427a8bbd175113d61b8818d0ce6198406d883d10820a342d78846817707e4103837108aa319433981db0cc207248de82051396005c15885af01f60a04168842b159e2ebc5808ba901762d3c1c0810f27290fce1328c650496075c1f98b2109ea2bcc12391bd12d913d60c6802d011231a4087838103ae02ec27a824116f62f040fc86ae89eb)) (q (ReplayFast.packedGroup 6 0x1336266901b2022404a0c3c01d030d3a86815860f205d3a7e21f849f1f593a4e1f2902697d733d40b28e1e8c632fac8e5456d8ada18c2632c5b518c923868e688e11e8d17a62f48e1908de40722f1c5e3170939f68b9851e9b9b1234248849f0d9d36de8c387b4830f006c0c388bc9b4f181c1774bc9805601b2589c5270a56411a585c02b006232522f4c46b08da38a22f1c3bd22621a8227fc5e909fe178a53ccb13026d08868aa86a1094612942a48ea0843f2c2c10f8be704420564a2d4a0d82360aca4b9c34f06b629e21fcc3f9141a28ca305cbc90c15227e44f8973150e0d4c533455d892a157244fc97306b20d2c53a489b913620c425b889e9b0b10845044ab589622ad26bdc18318d11d4653e89fb15221d445364d65803e3ebc0ee4bc5873e35ec3de4917922e12cc48e49b3839626ca268c49109a212325afcaab102d1fee0c184e28f13201426f47558b3a3802176c26524a100d68de803480b319b45e240558a1648ca01ac055006a03d45cd8c0b006a015407a82ed064e369a02ac0590f1200d401980550ff6364c2154055806a00cc02c87890106014c02b805522a24c043aa4789806a00cc041805700a616c4215861d84ca09ea02ccc0b006a00cc04182ed064e3d3479f932d1e8200d4019808300ae39f402c8f43173a06243c48def1e4600c45af87310e761a4c36489791e9245b479582bd22d10bb601a82ed000e5004176832b0c390bb601a82ed01ea0cac6058da6985737c47b182c11e592dce6fc82c91f250bb601a80330106015c463877d1d3e0cac61582ed0fde0acc332932d006a09949724b71806248da4f0c9d113c2239c142891a939b009408dc11b1b09267618e861e8f1300cc0cd81a10f111d568d58dcc8c3b00d4019808300ae015446382f31b8627320f7c1ef0d7d116e6f88f531ec61bc479640f98b0e153203cc4c5028d00d678f83b71e6a3a4c6b28b731d263cd422d80071e3e01e4214924d0a1a00d430e8a81133a36dc1e892eb0cca2ae201acf1f16e603e4078845b006a4c2c3aa84c50fbe489c1334ad793a212fc5b8445b9e3e0edc22d49e185262b5a22dce931e6a116c6b248c9919222c24d5c9e11355116e78f8b731e6a001c749842908b64934988850b0a1a12348f88fb90c3b474430e8db69f733cd4003843f07a236da75cd14f0f8d116e78f8b7301f203c479a800706d62be492693110a1e1234248811d08b6133c6db48c9918a23249a488d89c7b0f549b84b739e6a3a4c75c8f351d26231c00380370ff619b49784b6d96da2dcc1f283ed1c793ae65048eb911a13ebe17a818109353eb62b383d08c7b2c3c28c863c9f0713cc4ab4f8185660ce41334f79a21e171c61ac11f023630d415744d189a2116a4abcf6d1f3e0fb46b743ef92ae0fba79acf1f076e0cac605919e9e6311b46fe49e193c20a4c14489dc953b2a748524f239e8211b46f74f1fa37a2e6c1f448fb91f6124277ad44d102d15ae2fb89610d79159e2b3856a9ddb0b247d24ee985520bd2016c02d006200bc69c4ee783ea48a24f0ca37050a278251ec4131479302e1858c0b1dab337c9f489c29153045c454469d8d3a12326d7c4eb090d35a61f583dd1b5d0f7e76a8d6907be35ca6b4c3eb07ba35a276acd6b1f020f947c843df87be3e1a72cca090846463a6dccb0507da2fda54eca9d21d53596910830905261ca2670d06d1b72063472c49cd8cda1fea4adc3171399255e67083e11ac925164ad8957052625126b2c3e51ac924de04e8266895f12bc49b4ecb9e9e3d1c2ce8f4c9d934b848a7490f921e49f24ddc9bb0fa927365fd947b0fa9256e4ad897e937751ec32c49b7936e26ec1a689cc931b26347d047fb918e3a7c3fd842a9d7b0964012498d88d63db24b9c973131a0d344bd46559d7a1952760d3fd1e9a183c7a84847930e106c4234ebd9d7a0a2414a886a9d7b284414388aa9d730a548c746558caa274a759c593050100b66b2802d1be5033606687de92b72514142895a92af251414489569d5f181c3f74e9f802e47d274ec66d05e93a565f3854b0ca12f4622e8bd09d2716c42138267229e0edc1da8db786564dc43da830b1b6d370e98087ee9367070c0d44863809a26ca40dc46910c5041615f81048ab708ec2ad451b88ce146a378c0310de11c46273881a83bf14340ef46278a321c4212fc0411b850326064825e883b107492240758c4e01d2748c4cf08e614341eb801f0a1e1162732c07f00f600922dac2070b691d2e25f874a92df11a44b7456586fe1592708c23d28c51b8e11a86e29c1f14f474e4e0d81a60772266ce0d07ce1332706d02d07b640da155c17d0555182e3058e429c1702ac0124de5a69a4d4a5e4c46b179137364688a0905220a1c6e64c758b8e31d26ebc16f259937563be82f089c3138c270847309e5373646f84bf13f5370e58d850f04090fa61f48d73245635aa1f4c3e91ed20fb47c843e987d60fa47b84da79b4e3d1a6dbcaf911a12836543835b12f5246627984f109a21232482c4e308e628321b2c919120a237c1b289129b6b0c545424dad861e0c344984daba2be15e26d3cf4f07ce3d021a3c259068d36861f0902885570aac1a24d9d91a21ca497884a7074e4bda6c8d043202e0f9c8194d85823e07726bdcc690ae135765dd83ed15fd356e0be8ba49ab3171c4724d5599f2) (q (ReplayFast.packedGroup 6 0x4fc01247d188421f4289bc16702d23262158c2b1055e047c8ef44d1874e134278fc213230d2d4e78f8b528e9b1d34890c59304fd22f6147888089f3081c0a884f8844b22f4112511da23a05da38cc7190e61222e96d888b1d813f7e32e8fde8f371e6c309861521b90e8e03d821902ae0e8a7facc8f0afa3fd288ad121222944ce0bb8e079c0e5032894d0450c1e410234ac0410d29449679f8f51057e3caa26cc4d9226144868908e0305863d8a890c2c5058e37c288fd45323d544767ee831b11b5445e4b2831b1169445679f8f51059237ba560c11b05591646502848a88130e842c8840894a321e4528829714752a7e560827f035a02ca4fec29713f9228e11a8dce912741bc3079072896f032c3f29144882b105425b8aa2882b10542118417153d1056451841511252eae8b9914d038207340c082e100ca0c4a544d1030049275644a8baa8af715ec54489d4a21f0ec457c436587620d942165109a26635c27c5c2150fbd2bd61d88af48abb15747c550fb8fbe089a87ccf551cfe3d6c24e8f2ca1ef3d7c3078f62915b107c21088ac881b032c20650f386d20ab20c1c1831435438e03f8e6521a309544c94ff58cba3fd2865c7c509191c0638081a8900f4d1440350c788d627a2040c0810069356e1b48d5a90db41440bd4199833221b27e4c7b124de264a766cd31045a3b3255ac7e70625291e25e8ab48cdf06843374973a86e291c474474b88621d2c4b94b17962e3f22426c84d055d40b6153902c81a7112459b405d80ba034a36fcc270dbd42a6a1a849094f329e403844498f6211244c944ab8f6212ac4c9c74d04f525de7428f8f046a33424b9c97313260d444bb4cb5845e08ec65a45a5852a169284ec0150409424e4978831052e2452845c76f0f81422624884870232472219ac85d066a212a3fec51526a61ff25fecc2517fa2fa2830c0ab01620092828c03b22c630c408a833ea09b458c706d451022604545d249ed93be0d244f6494986922522171c8bd05c63832819c041049a174a817c2412341131e020823087f30fe40bd85cd098d40b656f8b82a05313ac0d84b7396e63d62813d35b2392044c17a4bd98e3e2f641924b3784f607340e98b36951f07340e281a887770eec5475017861248841468876880f0f0420383bc937b4e2c4de4bfd827e05045fe501197ce0ef2780cea91a164144780929320f1174e13e87b104f619b4333874d022e174a774c74d04fd222644488169b5f220c0a3877d022e0bd2547c7b104f6074c774874c8ea344e46368daf18611a069a68adf07ad144632e937286672a3c1a48357122105ee288833302f61a02288c17b0a220cca1b2c0cb081d033e1b08751097e0d92065c0cb019d400e15388fe9bcb379489c48438cbe153220cc41910853fd67ef84a680eb01d415645978a86165a444c39709b313648aa4883802a4c9a422c889108a0d2c4414ff1814a1fda7f5d2c12236173c972433d83ba0cf45064b838efa0bd24cec667133929d600e8b828def1bdc543834914e93f8632e8fe09fd3455440b4fe791de23f41a688f08b9b4d345298341067e17349b04fe18cca19b419b44d994a64d3489c4121824213624b0ca53159a44e23d1c2af12c21c32068c7a301a13f7e332866d0ce20cda61acc35056125ae4b58a5106a628aa115c41f04550f8e1f183ed219923ce0bb88f3063628c27eec9dd13f60c5446f4a85834a067c3834a5f934a251c1a589a694af4e9c9098e6308ca391250dc80509c50bf617e8a1b061e0be452f42fd9436295c17e8a849fb74d8c0394fd987ce0f74826430b809a14f41854fd78c2618546e543cd879a181a7eacf3d1f123b947cd82b7036d3f069a290f29aff3cfc67680db1afd286e0bb8a330606286a703cfc1058e0aec7034fc19c760ae47df46618cc23f0473e4fd3806200ac64b4fd18c3e192204ac01103ba02540124b17962e037c0718c849f93358c7ac80dd199139f63308e7c8dc3045c3704f239262245418788f49c7b453c1334d17a30624ea3c3c787208515b619d856c9253413c83083e120e1241e1f68d16917322e448388f3269224a243ec08d10f9256e04e895a9c1709ac3714e0587c233ca44bc1a724e5212e42588971081348e6918c829b6f009c6284da1a02e35566c583ed20852f3e972934d28792ae68ef934d18d12abe15f82c91c0928e61648f229277410c6d090168d9f19942a6466f827e066c00880248bc7111c5574573934e26d41a889c483af09240eb44a1927612cc4a141d79816075c1e083bd084e2f9c350858b243a2e1434287df245a1a34a1185e3002a0ef4350921d09421ca451c85731f9112861de86a105d6056c5f38baf10f61b3c6aa430ba3c6155a0ebc30b03ae36dc46841d7a60216c421383bd0616508c39488d1074e0e9471e81d7235a010428684a12392009455c80ab0cdd128600f81131b39075e2508ab91fa21234221844103ae0f4428f93710406382a0ebc50d0b0a2f3c10281d726e13f46298871f040a0f447e4c03d26e138f659a93010d1a16dc2d78dcd268d128625085310e3e081400a803d1c7937362f585ed0a3d2f3e1328bce894312342508dcc86170c2c6524fc7816202ac3f74fc38b1603327e0c25b0a3d3ee64e1828b133d36ae2958dab07193ebe2c580189e6b09740124f238c6e2bb278fc4b902ed) (ReplayFast.packedGroup 6 0x3bc01e8241040202a413284d108520ec48ce832500b22ad2268c3a701520eb401e84d10d3a0c92268c3a704ca02a41d6934701ee03bc01e824123be23fc0be8ba90fa60c9455a900309a11a7632684eb09ca03dc077877d0dbd19ce0148c50875b0e9c132824111120c921d3c3a717fa309407f869d0ce63b0c40283ac9dbf3e7c31b8fa0875b3b0c5fe80ff1da63094214848b1eba0904299804502f6099c8a783ac900b14cc1208429076238f44024ec38a6603fc2088ed304824d1c32684e50d6e10a41d894270d9e197402282f7064a0bd454480ce920b3d6c7b08f551ebe003c7b146738d3a14cc1d3824112090eb612d87c522da28143f693c3075a2be22b6c6730ada12b2482c26701fe10a48a780ff07622ff47698c251d862014245916b064a443c50282f50cda1adc8e8480589e211cc48284e10cf619944024ec381fe0ec4769916b268e193436786b708e61974634c4a723a11f161a1866526e51a761d384910d3a0e9c13387c507dd1a761d38241040207fc133869d0f8b23ec5fd469d891a2ff4761869d0f8a24846344ec3a68e1adc634d16b18d239eca044eb9831a3692752ccc502ca183c01491e49cf71ea40b28b6c99d309ac028915c998b14a42918fa483b701340ed4c15a2d647425f4c42927790fee30691d0842314f410843a7984a2fa407f8c2104ce0e9c2148eb8874f099c0ff832501fe30847698c25048210a41de8c1509de453c32e83fb05ea174422b812305660e9c3f64c878ace1e421e6c3cd00b11b3e9a386ce982b30542774c69870620741648b6c9537104c54d4c37918650ca567c39725ea0eba50dd47b159e286a60dd1e9159e3f4260bc04d12f91ea63d48c8697c30fcc761461d84821872451cdff1146324a5e6cee11f4a3ce47b78fa31bfe11c408242a38c8a190c151406380c60092189d4270625201627186671009026e04d83d48393142c0e446b38d6604d25bdc2c1210128f66628cd885ff2f3417f90ad0a5242aa17fc52317c104065bd8a3d02020bfc60d852b20fd04066538d0d197a343c29e8100947b28f482a4be18a4a42ba5e4c10519d12f066648e7f009a2dea59ecb3d1c8d2dee7a98cc918363d7a59fcfa31a6a08b476849ad8cc626b259ec2c9215d28f68298d011d4a0fcc77d497d979200ac59f44d589aa31a21f1c3e307ca423a4afc17b1039192632e8665230a120c32447198e321f0240ecc17186d1a6629686988ffb371487483ed21491ef683f8e6f059243ba370c41f147918d63e98ed28b37207403944f78cce2f02243c59b0c6911de0f98b7a85b33dcc76c8f2f020a3dc2092c1d3024a032a0d1ce7b1d1a3a3c0828e74833b3d747d08f9f1e6e041476f40958c5e0252066c4f70dc102562d8832b2846025424380cd22da44e48548427048e42241de8bcf0f7a2812066c3250656025421380cd28464c04243824721120904020839705ea1ff488682d90ef90256066847711520cac19282df11724ccc13381ff048e4d6c1de819d0346025223bc0cd08ee0c948aa832b2602109c20882f70482091c5f083bd072a28244b980b7211522e60d39450819b16c4066862f8d1a4d1c2d742e3a0ae3edc1608e2a819b109ca119301166a033431780ab01620b8c195848d22f60c92171c491034a067c273848d064a1df41718a8526a6004457c42e38efa0b8c17a462f819a123424884f10f8a10fc79a891906564cb42788b35084e0c940fb8a0912e61c1c16f824708625084050842708220ef44af83950b5e099433c862f02f62d944be882503c22cf445c4f35a65a162c01e87de819b124406684e72602508c2468427064a0cac71e917d15f21db43dec3a7074a4ed410081ff172e3cd43de517d884e091c3fe517b90f6084c89c8be0819b123424884f112061f1421f80cca2ef08d47d240cd864a0cac50483ef07061d7c0ff9177019a457a8bbc43112fa209438185d912391ff61de9353170a1ff49df46cf8c921b3c7e84c5798ae346a8b8cdbd1cba06348384cc5996e332466d8105198929260ab8a489d9b3c340438da49ca339448294caf9d9a08ec1178cae9ca342b47e58f0b020a42aa689c3e11ca1321e68d8d1307ca321a879c01f0886323a407caf9101d2dee0f88b7a944343cc51044dd80c213725bbcb77050125f64c084b312f945a664082351a91459e045824ea2cb3da42368df8a2bf0a2c4b94b5f91060c8c5af5157850e27ea8a6cc210779452e01d8146a29316d41134a5d9e563cfc15e8dee85f70bec52e5147803e0aac13148438b46240233dc65d108518e633d8638a287152c1de4b8b8ff22e2a76ac5271da9445e686822d1d551a7634e84f2a0eb4bb4460505ba37a0f02402c4ad0a9a20127ddcec1222a05da754cfbb20ea416c24e8ea8a117422c14588250cfe1d040f88b3ca1171d040f883610b065114412486590ca02ca09fc13f09f13f0688b81769dcf27941458a3a9893069c7e04a89854a2a2252ac33306a20d5c17d8a5487e708b462441cf839e0fca76ac02b211511461178450900f4cb44034bcfa29e2f3a55cd14f15710c461888ed48bc7139c2f14d3f815e3b9a5d4c65d17512c0e2878b02920b20144824c498b3e34fa1f9c1c107e50b5e1be82d69577312412448af957610944574847824617443a64419908e109420c8846a2831fe40d7513d8282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6429580af0e2e378c8ad935b1e363bac31b85bd057e179c3d9873916c51c5e78c803d16aa1c5c7758a7528d92d5676e8ef3046e0dbc5aa4717821a0af418f8f070a560f2478d86370b7a1c5a18fcabf063d1c5e34f85e6863f3bcc76e823701aa30840b4871700e6378c354831f1e2a11fc78d4bdf82d218542ad49b78f6e378a3abc081197d1c5e2408f148d03184c40d431f8e2e1b140b18029058e184c45387cb1e26043477591bd22da08a4168831e82bb3ff40ae87571f9d05763408fb502ba35f479e8fff0b3e3efc1b78265136e508c90483410c2a05dc9c68a98936f14cc3408fb51f7e3cf41b78a37058638540218ffa8eaf05746be86811f6a3efc132803d0eae4c04a119209068205ec0558dd514451d5e79e8fff0b3e1a047da836f146e0b0c3ab8e1482bb05747ff46818aa633ac7ff8ffd0a461a047e791bd157e08a479e8e990b3e14f402686e316ce09ac3ca8eef0d56099461e8d7c8d033ffc340875797be05741f38d7d1fde286c7fd46819f7e154c6758fff0eae3ff429186811f9e2afc4db46818eae38542a98ceb1ffe2f7c340916b033a02bc79e823b0b3e5202340cfff0a561d5c2a98ceb0d0209044dbce991e7a167c371826504d63bba340c03d28da09942868f3d04760f847fd8fe501262dd43409183016652242738b41136d1d5e7ff815d1af910062678bfa839f0594236840080a71d5c0298013039e06843104c19848e06725a9c5630ac23c6a5a3cb4706b60d644d34b47928e0d5c4a54aaf996a319a1a9c61b06a62d1a4d6c5630ac23c4a3a8c24106551c667ce8cd50e323dea2c7cb4107ad12ee2fa81b30b8a323a09ec4bb027a06b43a880b1015626b455784eb0c8a4a242c7866d0ce22bca2c7d2891606163a557d18525e2323c60c844d08864a2468b49ad935a46142758816935b1d4405580af014204f40d68817141213ac4d6893b1b2224b42138141231e019c82090430b3e03aa496c42d0b6e0f523a8c13d035a368409e81ad125912ee09e81ad287619348bf80bd102e2d4c25d892d016202ac0d38c8f22da381c26ccaaf281e38a225dd47d102d09d6441920a827b04f45114141877a0ffc1e0413d835a04f4275943b0bda46146058aa704ea086c30f864b028202c4055813f1baa4d2c01242f3a23a3f74187830d11d105062759185035a40a4886814105e22a243a842759f8e4434179413d9816305440b84b90976513426c8f1f230e2be494a892711d2092c103839504ea04f49424c159e4630546d68db4982b05dc18d8a32925b4dc4390c92d04cd16b63768720835b30bc60a852f18620ec42d68c1b16c206b45e0847916822ffc8c284a7015602bc1d891f3014231148a284971869311690d8281186930c660d8c15185e2d840d6852f178211e45ff9185094e17ac05780a118620efc2d680350fb630d2618cc150a5e30bc5e084791682306c5b08bff230a129c4d691f3016202bc0508c3123062fec2db8a9f186b463c504872512e530c66178c1518362d840d691f3015e4ac457a4c2f983640a46104c278b26507a60dc7b7182b50ec6104bd397060c925e6d2f121e6306205ec65d01792f0605883928a8b15142d74af3839214c45794b739cd6344c7214b51864a1f9c1954b4d838e067259fd325162306741954a758a1e142c53a8b3083a30e040e84095a2d6025256ad1e1072d2b3e9358ab5806a03fa50dc1a72099256e17785c70a3d23fe2b1825091132d3456a8b108a8315046744805a2d621648b5939c8dab1b5442e470d823a1bea36fc4ad05c21c3234ec2c117a504960e681248ce72f347af465b98f62cfa288d117047608bc6534289a2d623444b98289231d06be037874716a106760ce80ff033a3b4c61281010482099c02082010cb605144418323046207d40d7817312b6286c27685111835196e5fe91c926b619cc324865a8ce72ff43ab8ed30ce60c9497a839717d119ce5fe811908ba3b4c612804307623aa43e2817a8cb7409c19243cd80b20bd20cec65b020202bc120820104ca40cc0a283bf08ba00ec618875727b20c948138397159e19241e684f1182a067232dc101015e41322fdd339077d164633384e089a311cc1c943ad85ba30d21d3d0e5014639ba18ec59f1a610406268864f075a0e9c12080d5015e0804132869d063a05ec0808f591cfe33247b18f5f1be243fc339431da69a1c6c19f83450cb6199c73e84f1063a1642080c4d111860e9c01e822904820eb405780a904ca1a740808c4501aa1b7c2fd907d1a1641e471a860f02ca156a36fc473064a455460a46b9a2d648ea2fdcd0720e23a9c71885fb20dd040622e80d50d7205ec0808bc08d734d3435c410188ba03540808047004a03548658f008d3b09041328c45015e193c8b580d50c9a477c1e08473064a455460a869d12ea107c5b984308d3b3d647b08e7f19923d7c6f890ff0bf7059461744d189a20e9c07b80ef075a090411480af04ca1a741d886df02f617ec7b08cc91ec63d7c6f88ea51ea91b7e057934d09e2122c08e87d3282a0c922fdc69d074e00f410083b101de187413280af09a20eb412080d50dbe17ec83d859f20f11b7e8b584f11006474234ec3a704ca02bc26883ad0d3a05ec9a680af0d711a761d38265075a090411480f701de117406a8c270fa6011c08044d1875a193427283a701ee) (ReplayFast.packedGroup 6 0x514403c82cb053a13e417d805304ca028409e813f18da07a418d89db145621bc0f78a2e86370c6c62d41e99476277451b887111e207a435f431b869a23f418d8176827f0b2c14e8265027d01e60668201059602ac0d0819b034e0bec42185fd0076069c1188079056e3cda09fc191027e3222165c1a705f63d7214ec2fb053a51440d38f5c853b00ec14e8231053a04fca1d935a827f045c066803b027e4b04159817b01561c2209fc0cd0402099401d935b033602ac7f5813f22e63aba14ec265053a0644828429d84ca033410082fb053a210c165834b02f6069c0cd81a1015617f609f928f0cd209221a5c225287619342fe90fd262e3f52165c2fb044a0b2c5148a33069a0d2c5228967034e1932165c2fb019a0804165817b034e2f044c642cb9892193214eced71e9e3d447958637020a11743c3829d0c9a010c87e82ca8f0f1a5419f470b858a05da27cc26509f2174ca28460184fa428c2f9889723e513e60668265149a0bec100803b0462051419181a7027a2f047ae8a230be60b2c7a842fb819a09940298397149a28b4100803b09f251440d3819b01562b1c09e8a510ba60c8c5e0807900c2262c1b782fb0665174e0d081a7007604fc947899280f302ac0d0819b034e210c01d832300f22f045d844f980a60e5c27c94510076268c1328a2d034e066c05587b700c224ec0668265149a288a27cc633019a09940298397149a28b4100803b0ba6085427c886d034e066c0558feb158e04fc3c3832314aa0dbc0308c3b1462289c51a83c50c0113e65268a2d28a2069c3c38901085a30da165ced71e9e3cac7a08f4908ca0412066d15b00a60994a36850f019a446ca2881a7158e193419087b50f0e15ec14ed12518b628ba066d1bd0656302c0668843007651440d3819b034202ac09f807906462ec2066cc0b065646f401a915b00a609940508ca5053a19b413e8397019a331c7a88f4f1e9a3d0431b8854853b3f1c813425f9e723e8c77081051f49089689282b7058a0572066ccc91e7e3d7c7b1823d0c22274c4e1885921fe1a245b28c3f133e28b44e34053a8a202ac0d0819b04be0334421803b260237540298035237a51b40eb850b0449014e066803b04be514405593011baa06840cd81a704ca210c511805309f204fc08c84c518422ec2029c5b1108644ec12480530cd2044c213870684bf4c04066803b28a202ac12f813f17a5097e980803b064a0cac1208dae819b097ca1182f7022e0994421803b239208c40d3819b034202ac7f584f9227a19bc972877d0cd23f0c03280cd22b2032c2d88411019d097e08b8265007647240558feb09f2370a066c5b108224c04a1182f7022e0a7413288430076049c8e48231034e02ac33792e518fa203c159825f0a2a143c03e80cd0cf210c438582cb097e0cca385c9d505970b2c385877b08ee13ea4ead38d156e0cca1cbc397022e210c01d91c9046202ac337880f149521064bf89fd10810e5e1cb945091734724192811307990e5e21588b9171a27541208325072e292a4eac0ab0336217401d813d033227544d187b7223e2ec649d8d91080601825c6c0ab0342066c421803b098a077401281591495275688f87869087210c59a81d50ce20db44ea90fd18d11d76169875c93ab2fcc5df8b8d13aa431a5c6c0a113aa08241328b8d17322e7c5be810517752e365f98bbe908702844ea8209166a2fcc1b68843176221746388bd7057e3032421c9d513d22cd44214ae7865e276a421c151176209945c6826b01aa0dac6358bf115ce00d407a824718b2210c5f749d597ea00ec4ea8151040e07541b58671006a0ca43da8ca5015236724eacbf5166a0db421589d5034e2ec24eacb3506da2fd4215867503b251bc9398af528ca27525fad32517ea30c40ea8671102e0ecc2544c3197ea2cd40ea8671014211ec253836d010230d25fad2b502a12fce33a86630b5e30c42f2826501020dac888815106d20db461e8c4117862fcc5fb8b8117ea2e72620c36b144530f61b5836d17c61b545cf4c3182a2081c8ad932504912f760a8836906d60db442f885d17ba09ac5c98b7f1722167c14f8a6b051631025eec36b06da217c0a88861053e2b445ee8bdb0a46167c371486186d20db44f7886113d51e1e3c39006985f08d489f8b4e9713095413c866d03fe1fba583cb8305ea02b47694a2582ee28941818a3a8d2b0da40e081cd02f21a5256cc3f123192b1e0bc8feb067d28860b2896e94033ae472349cd958e02744e649cb801e40c23ebca010fad0ba608d82e915b200924dbc9cb23bd1f5e81b8e931b0d1b5e3eb86d7128d1f5e09693e48f7319741708a208eaf4af43dc42399a8208e411b8d0c8d4b16ec35243279fc2128a18fc75701aa0c7c73b804d0fae46f4783802b1e2e08d403786a3225a2d3c16883270f6a3bca3ebc31f00ce3c5c124831f1cee035476e87d71e0e00ac2938ae30b3e3c623ebc229171230643eb80d518420ec424284791e1e378c7898029092a4e623ebcedd063e39dc06a8f110b463c6429183e715c63c1c01489b68e2f11c43eb431f985e378c18f8f070e2e3c5c29382411de608a401580d518621174583838c986305140578266985f1c5c76e82411de6058c77e8b5586de0b0c47847179dfa099c5aa803d063e3c1c057930f1e3605146f184710e2d2d5622e831f1e0e)) (q (ReplayFast.packedGroup 6 0x202c03682651f2e3c94143916687c746f41148495101630b4351431fa24e30841db92c500860ec422e8c8d1b82350c6d482fb8052043c24a8165185a1a8c128d33f17d9073e0e78db121920f8c96881cf1b6243241f185b3217e394c1db8d21258a0ec486280a32161093e32284f2839f16cc85f864121920c7c0e7908f0cde394c018852b08da0e34398873b0e6e1bb4364878b05f64314127906516d6146c867424f807a09940598f1720ca3e14042856316d6093c12890cf04d60d3c75f88a7079240aa17dd08f0a56394c018846d071a1cc4376803d04ca02cc78b9065010a158c128832d065e1c120e7c31f0c82423c2d990bf219219bc72980310a56313c0c4819f034a4194236803d04ca3c5c2b182fb219e0b2431b8105039e2bb47f18d21218a048c38e86210486009411483b51d7e02147c2854121610bee13290650a36431423a82fa8a3711b4087851b1a42179481582c316e1146e0b2851a85f711b483285c50b9a0bec6908165039e24541a4890885f714c4627871d0bca090c8158f850f62059c17d470786de23c218fc641211e16cc85f90c90cde394c23685b3217e03d46908641211e43243378e5301aa14ac59181650e621cec60b897d0dda1ab475f8009008e013c03990b10452152c111826904ca2c9418f464198421904729848121911c1689c8fe28b671c1420882cb219216cc38487071ca51c2624081a709e51c1e20882cb07ba1c14320d0c916c2433c96290c520ca043c2dd846f05922dac3d687b30eb21b1c21d87cb092a34841d990b08b670f748648705082216cc8b587090c821c1c7298081163a194a383c0af0e0d1c265b093468b670f7438290c916c24d1c20885b3035a00fc20880b328ca2252383c48102890b2e16583eb18390b2e1658dba8d7f14645814381a6662bf20fec38103f919be4218a1a8cd7149c85e41d983b2321a334c01721e50cf6335833c868f19b43dc418183020d1a324c43517b1191e1b58d648c3b19b45d4431986d20c6208fc11f1f010cf62e7833c8737210c82642cd858e0b32068c0d107350eae0ff820104b61fb41538607075518060ba8c24875708049b2851f07561f9a2fed4230d1a191c2f588008ba71d1c40544f9883e2a6a209c41f0826261a27bc19d064110ce5a389c5135e0d544a94407818a3aca1a5c0c50fb50c6e53a924c8023101c7248e7300220fb46a34011869639cc7018e710b3e10cc2038e490a5600445a5806704760c6c1f383e11cbe395c73684f7071a3b543998ddd0d2e090485e89c91c9a050447d877717cd13de22e87cd08b32dd42678519087a1164559811c8867101c724802b0695101e001834b8696327a1ecc23d0c2a05a48f240038006380a18dce71002238a430a8169127d000e738823b1ce6148c2cf800301c60f6472f40039ce20c6c6a38e730b3e08ec008843310ae000c72683b11cbe2f7c71482650482101a001c23b0022167c2918d95217a000c3c6879704ca1bb437f8deb1c7621d414d834911fd10ce7388e730b3e148c11d84331cbe0ec4726853b217a300c3c68693096a4c6a219ce710636351c5ef8e2918422d2c033819d071e51b2203cdeb07e6377218dce711ce6141c72683eb0762397a008c34b193e39cc70180111a8e39c42d885071c9a0fb418d40118022395c73988331ce639c4291834b193e380c11d85b10b320f661d88e4d217a1e3434994931cce4b147364011807a45ac04985b1016600442999243084e0f4c2738e6c802339cc8b585b104ca37ac2b181fb007a024c0598e710a460d2c64f8e0304764c042cc8b4b1c920dec0158e6d033e06940088e4d217a0e5c29d878d0f2a0fc43c086930e720f4c98d838d099e10cc733401181260ffc00883d3231a133c2898c8f21e10e5e293823b28962e521a5ce03006a08a41218ddd1ce639c429e85230b3e155c3c686ed225a11446f582651a8e0fac1f68e5f076e392218dc3b11c9101d68b6884d250601d217dc91511c60a2c41842cb87ca42fa15dcee710f1017e1998fe680b7081c0a8932d00b6017c580429d8a4a13f42ab90bd0c22383a0c1c0150126060a0fec1fd187107be90d82ee83d34ce4602419b9dbe3d72065cf2d1ec60aec79f4079865e09ac4f884bf11b9014e0668201108601e41238053019605148a58aeb033606845e08113098a101c38340cb80a6033403c824104020994300903280a7033403c82410402014c132803b01960e5c30e8a2d20660eec3d8827d2146174c0e68483222246041ec88b88197033403c8247048208040658cd91f463a3422e81e900863e7a0f4cf71027f1f044248730819704fc06680790482099406581e90596069c7ce41e9864a01e2065c13f019a01e4192824704820804132884300760b2c0d381a101564a3c89e866f0fce032c7448cd51086099416580ab007619bc168852308ba07e429e8b4f0dd21b9439c87c1053a07a42dc85d1154207bc3c185631db50b2e813864910d90a7622e8265108600ec0d3819b01561df45c183cd0cba19b43248061175a11ec16c41ef86fa0e54132803b0a464d6c05581e90b7214642e893570b8e1e0c1eb89ad001e2d4a0f4c2df05c22c6c5d584f725c904fe0668079048e33241208229064a3d7c73f853d1ec211741688b4f0dd244b439c878d0f822dbc7a98f59090a11ec1d8890480f3) (ReplayFast.packedGroup 6 0x4154855823b01b607f48d693a90636183c75b8a751f9a0afc0bb41fd9b4a009c7238a0102ca3f6c0534127863e3c341a382471a3607f4014812704823adc026822920aa09946d28a0100de1a9c35880a7011242440a0914e863f091c68d81fd2156090475b804d1ee208a418f434783fa42ac1208eb7048e346c0268f710452036c6d282651e1a0c7e495833083fb091c68d8f711c8e07f406a80db00a636920fece4700820c7c4d190a1048e090475b822903fa369402980af07362cb20fecd1b215614f402680a128c2099c35181fd225a444416892d483fb3f348558d1b009a5184351912d26fe09a401381fd011242440a089ba863f391c1238d1b04823adc7b8822913d242ac8578c1900a6369406d831b809a183ca3082ad8e8e0ab217dc9471642213a036c2fb00da002400586b3014d0bee35486a70d8a1ac4a35813485b3036c0718dbc831b3d840c68d728443088474a41bf8c6e06fa165c80510ad0ab611a883c843b28b48c6420f87fe4632095c03108e204aa0dfc32f037d082e04a842c839f18dc72041bf86be1a720dbd07b031a371a0d7c1651991069e86190df07ca36fa0c9c2d91ea5020e040808282571a6458f410b809e06ba016c5331be614342358e0102161ecc39c8b63163e0f84649802d07ce37dc6fe8df916ea0ed46fd800f1be9042e09585331be611ac2908e010c1e17546f8863709fe177c88a85030b76042a095c5331be611ac290860f1bda4c7c15f8df0821737ec8b6886705a2373c61785531925042612180348203028c83b40e181c204041bb90b6820303641f580e107620ddc86b40e181b20fac084810101c2042c1d892d121ad042e1f581090202038496890b68203040408583b1216e4b1485a410b87d6435c96290d2821343741d890ba82032da41f5810107624172080cb6920dd038672d83b11c95036606c8dc10716449c07085750aee3714610845d008a010c6378d431b96043c2dd91bd020236a424a843b0eb61cfc4bc8d53157e090c6c68681191904066b88d4307620ecc6dd85b101fe32340718165106d038606c8dc1008a0e2c89380e11b520ecc6468dc5008631bc6a18dcb034e3662070c0d91b82308422e80450716449c6e2804318de350c6e5810f0a5216ec24a843b0eb61d6439f87ad12f239846a982c7157e363206cd2c51b8901ae74884730726005400b863c801b005c59840038006073c1f090a507ba435c1d890b7076e34c4610845d20f20034734802902ca01ac870847921d614a431b82c901b23fdc4078a0481b304342de936e80d7013c610845d021e0f8a006c3dd21ae0f8485283b71a620ec485b804f184211741f28dc518d61edc029847b21d6438429486370b76125400687ad1cc2177c1629129033a46f2006c6930eb20e641e284368007073c1f283dd07c2000c6d19097001a19bc722400d839e0f841f28da307ba425c829800d04ca3c2c03590190586036429880e10c664ffc7e581b7213e171423a85f681c340641328f0b1ede0dbc070832d065e3f2c24d9345027a28ea070d1bf0b5a0d7206cc1cf07c20f946d183dd212e414c006806b20320b0c8569317203101ae82982651e1600f44f4806b1a32179412390ad118e04049be8fcb033e069418d86211ede3ad401283b50a0a048c84286f3213e1d0c4bc406b85ee0994785808b03f600f4614837f0052059409583c9261e3ad4114804d1ede141413586f30dde1aac34d86e500d60424085810d041e082c06c80e1037e14fc10e412ba0a6099478590ad02023f2c7b781a7213e219c8b68eb505a20134116850504d644bc10541298396070c0e9811b05be477c1564101859204342de8192801b0f841f28da307ba425c01e837f01aa03d40778d191ede00a413280a9015e3c2c0fd808b001a04041e4930f1d6a09ec114804d0a0a09ac37986ab0d3601ac094812b12a904067b790532032058c5aa400d9ede03d468c802901de03dc829803d215a0b24006810115ee4062080c03d01de03dc4f4811d004a42b407a8127020211bc728820514ea0d1c524916c801b42b478581fb024e414c4f48a57213e39440878b6b02361eb424c80248007073c1ee800305962d8429992c521ba010c8698e5b001a34a483781a7821e0b2434f8b6a801b0f7429980431cb64b14869810f184211745b090dd076642cc24a8c2d0f5a2dac8374003839e0f941f0831f16c2000c610845d090211cc1db83b1193634bc69b8d1d021e125461687ad16d63432001c1cf07c20f9418f803f0006120442181a71c1a0522001c1cf07c20f9418f8b61001a000c96283b11cc6392c24a82fb1c26142440783c68a132afc6ff8dd9045a09943b19392878f38940b4936c85f70ec4725804f258a398c24a8c2108ba073c284875b0e7e0e641e382fa82734e9409c42fba58a398c1d88e4b1842117428487610dea09946f388ff065e38da09cc4a322aa2aac2528a810cba1994047809103861d345d3400d8a660f841f2831f076200fc268802916c2003485a90bb02ca14a42dd813912de1d4c3d98b6b20b904e6164905c801b00fc1c9845d09a22d8417d90e7001a0b2483b400d809e003437986ab267e202a006cb61007e13441c9845d05f6439c294804f0ac2146c354878b0d8a1f2c0068107021a3fcc13290771e4a18dc47f85e7065a04e228dc1650052))) (q (q (ReplayFast.packedGroup 6 0xfb45c941c7838e091c98e41c78cea198c15685af02a209ac29e89e90a4e0dec1b4836b06da071c42e886110be0a7c18f8ac315de2b449a18a5a863f19d433182ad0b5e27a40a88bf101b608245ee42ad93d22c645da8c1102a20da41b680a1108609941048b4317222f6c13582ac859b05440ed8b2716fe2e0415e875c83b70544135836906da076c5978bc3055b0af457341db82a20dac1b6836f0bc2279c1698b2a83571e7c3c587990a4a16ec0e8854f0bbd0636301931881cb058c1664079901e3792032c06d00ca17ac610406580da17142e3837700ca2afc02280e5184212140c6826500f106362998c5d157e3b4c3244127815e18040d540e58a6631741bb831f01ca06dc1a38d3281cb01b42e285c706ee019455f804504ca014c03ccb371f3e41ec7678f2700f23fe2036c5330be206341bb853318ba2afc02282ad0b62308423c806d0f62077c12a925d04ca3fd444a8f9f1a560b64504406d855a308424284790b6206341bb8127035a01948de82290a66317455f8045230a47cc7cf806d01ca0994a3785710a3e14d420488951cba435476390c11e4200a408781da81cb16c486c8267036e03943ea8419003e12da156cc2106ee14cc55f847912160ab40ef85930a3e46141d8854c855b14cc2fe82ac831b14cc55f840706ee308423c832522aa0632190d1d1019d06368b582ac824f0ddc2998abf0cce508c093818d0d6e2674156d1d11f3d06363338abf0cca14cc093861f0a9a508c1bb83a10762225486c41278a6617c2036cd0f272225d2032c04500da31bc610832104b20114299825b00ca18a41298515228e00940238369237a306403681270452317455f845d08e612047fa818d14964c0419d418d99b238047b08fa7031a00a40b282c914f103766b980dd1f21019619082590a66096c28f8c5d157e049c129806d00ca0da48de8c19055a0efc1d0804318420f5422e83bf074216c4196889522e10ab6299851f237a08a402183b10cf62004367837f19b23e8c1568e0080cb01b4190825b024e14cc62e8abf008a06240bc8c2108ba139c23f848117fa26cc5478bfb0f8a0d7428f832d076201943f68324865b16c41988409112a0cb21aec04500da30840bc8abf024e12044d987c50b960cee8168324865b34ac6de8f9101b60cb2198ce6f193a38046ed8d4500220cc406d8db68663479c70042ad855a3a32036c33106ba049c19d853318ba01b4699907b1f3e371c06d884a8677049c1908331073a09642998c5d157e01140bc9107221a0cec2d8942306862b741d8806486ff0cd442e819926aa47aa19dc32106620d74036825304b614cc347833b0cca19b43038381068605e41bf433b86620c841ae868f25f601b41298259024e30841bf913d02f24434883825304b60da42998c5d157e46f45a887c5064a0cec2b683ab0b2d0dfe83d83351f3d0d760228c1b0c9a121455e869523d103960728c8f23a23362072c1b703623e7c6e380db01c90cc609381b700da0d1c19841b7836e39aa1a3ce6b0362371c1a380db1f3d0d1e0b28822866314cc62e8d3280db14cc62e8d33237a049c610845d06d2306424280d51b8e39ac01381b700d90cb6013806d82ca01b2190c12704cd0c7e24285f2855b3e9c0fec04d1016183c156412786d214cc62e8abf008a09947e4812720a207f483f8fa3065a0c8418f432da37a011460c8c6f21d107f655f853318ba049c13291bd008a07f455f853318ba09949a6804506d246f411480d5183231bc7cf832d066232746f48ddb18123952198cecf1a6605942cd826b1e4d0cb68ce871b038232ca0fecfc9065a08a4a37832103fa33647008ee31d1a3e1c02691bf12461bca0fed46f065a0c7c0fe4321a846219218fc335265a26da0fecd0f1e0a3ab483383870661049e022853304ca3f240c8817925ca02bc8b986650cce173ca1180530a3e15341d083b1112a39746958f9102ca318a006d0ab20aa049c0fe835d001a0c7c9728d3f064200f47b8930f28462cf450c432183223c346d28ecd006a0c8468d82d105ba0d1c75b431f824e0c7c7e6837f215e44e485085bb05fe0e6400681fd1e1a42ac1e38da51ee200f4055880d1d6e14f4117826b132a159418b9090878f4154093835d07320c7c7e6913906fe42bc85085bb1c8e42ac5ad86c70f664cea18fc399001a07f4786812720aa0cbc4d28f71078e099c057886e801b00341cc831e878f0a44513439986ba391c0939055057a2cf47e6837fa61e005c24d431f863e346c0069055024e42ac7b8823b14bd0036093803506ba391c0fe812720aa42ac68d837f14020e6445a88b1057a2cf411a8fcd261e47040068eb687330d7472381651a350dfe1ae8e471a36415409390ab007a3dc4987823b167a4d3a1afd46d04cd0d7609391ad27520d7499090aa86bb049c8d693a903fa415415f8fcd05f6099a1a3c189065a009c5a786e90dce1d0c35a912b014e46fc06e9091179e42641f883ff172a421a17dc0cd015e4d6a0fec12720aa42ac1328da5063e346c0fe91ad27523dc411d80db100a0bec15f8fcd14ea0c6c75b42fb909e26ac129817314bd07f6093826520aa28047238da5063e346c01381fd212242ac0b28f710476036c17d806d057a2cf45748fcd214e048c37d431f824e00d20fec12703fa00d468d41fd824e09947b88da50112) (ReplayFast.packedGroup 6 0x471c11d822d007a3aac7688205261e0994286850f155e39e40828e9707ce3b14001918d2306068c657411782a208a40a391bd238a068408b818d1ae2099401e946d1f46301c987850d0a1e097c00183e7231a460c7ce89770347100c9a68a0d15660aca0c6c1171f46051c11491bd07da471208bc147045246f48e282351d1a063411481171146456c0a38235237a47140d0826505f6068c6034117828e08a48de91c503421f0439a879d046a07ec08b81f91a9209947468c071cea18dc1648563244a1544a2e41f9828e08a48de91c5046a07e20fdc147045246f48e282350a6251b48b481f987da3a320d0c1a108da228a0d0c22922b611ac08b414799b2335c114814719b64c3c01e81a122d1051e1148cd7237a332c2ea8147114607e401e916907da33620fcc2291946335c8de8ccb08e207e4102850d19b207ec6408265196e158c1f383e119a2333c66a8b75041e334c66685bb05ad07ee1148cd9034346f41f68cca828f08a466b91bd1996475c66c8147031b0fb48b4414784ca0bec51e411799b645dc74740f3848229d41024077a672455490d40579ed20794827807700ae298484a40df8fda086412c4077965a456a02bcfc520260dbc15b85b1146d00ee0a8803b00a6045c0a3814503421312002ce371be2015c7158e39000a38c406f8c9701e634f4283807681e738e402b8e2b0a660ec41328e2d1bc20df40fd8563059a38d206fc057076e38aa002c0571c5614cc0c6924d031a091c70b8df101e6374c11784110b6238e42cf852300ae38ac299804520c61e343cb86ed225a1bfc22883dd1bc238bc04e856f1d5e00141328d3d01be0a6c43f82f910e906366f880f31ba638e42cf8523192e038c7058ae31bc2009c10640f39be238e42cf8005031a325c11d80e305960904079418d80ae38ac12191bc80af063464b833100ae38e4121833b1a7a0f8410e81971c5d0cee1f68e38866337c471c8e370b3e374c117852b043a3784197d063065b1e34122c6ed225a114210ece3907da08361328d3c831b38e429580051be238dc1f6859f1a7a0f841328e351c5e37840c68e0b1ba6016c1208196831b38e46f883ed1a7a0f84717809300ce0e2c002820d04920632106c151000a38e41f68d3d1c6a0f8471783e71c6200f40498e170166067c0d2826500b6065c93b820d04361df45848403150908366f88e391c6e001471a83ed1a7a016c1f08e2f0b3e4ce41138e2d0a262b641cb4197a8da142c286821d0445063618b81d7085500160028e2b1c7206340088e371be2167c0cb8c97047625c20cbc1511c6e38e46f8859f031a00440028e2b0a5645ac01b80350452080460c82431c2e374c30889010a7a0b442aa878d0dda44b4228820d07c237841348e2f04b21f520c6ce3702a2001471580d51c72065c64b8fd3031a34f405680a904ca37c46f08d9507e60f841f38e2d1ba638bc718806312c60ffc8ce80ef01ee15f43f14197a2d638e42f28e171be2167c621418d9c7200141f68e2a800b001471b4077876238b2002c0d51c7201dc71783dd07ca38c469e8e3501ea37c464b823b0762001471640779c7201dc69e83eb1c6238d41d8806b1c5a38cc71c804518de003c00840779c72148c06a8077076203d46f88e2d192e167c11d853b217a300c3c6826502d21bb48968de11c2e114455f8dd280ef45ac71c8e310b3a38d45b0801100ee183c96e4077831a031c71a8b611c7238c42ce80a9015e02848b58df100ee325c11d8245138223544a7819723221c9c0b4872e848b054464b8df1033a03ce5ef8e1680ef05445b0803501e601dc122811b166644ca0c6c18d1ba637c406a8e3907e609946f0418d8102325a002cc210a761174239847f1c6600442dd85250c1e042c24a800503190c7e9ae866a859b14ec01f8b6109a2004471985250b76311ca4942b9818a094c13d87d9042602b401a8c2482fb0314129827f0cce05f2156c2531f91096612d82591d5d0896543857515050856450857511390736129833f039a1d5a0bec25301920d140be81ff004a01b610a899280c301841128117007a14c407680ef132202bc07680ef103e031c8b586e10ca629ec2098355025a38d2030c225007a045c3ee81d3039a31d41e4826501da031c07780c101aa0ab4610806d16c211e403080031f1a349c5f08f1c855b2cb4987422582a203b4077819d20b5045e0a880ed022e2c4408b80ef22b61edc5964117818a00f43ee8117018603b406380ef018208941248205181646f42868791099908961128dd50bf508960a8865d0cca1524570913127e9032e11280ca85433e3c7a38f93143a37e214fc15118320922104c58b1b25076e45881331189075629990f4838f12540c64151838e46f40e3932502a2081c0ea867104920ecc25481db0cea198c1b682a083b731049928b9c838f05441b4836b038e4c945ce81db04122bfc5cc884304ca0b4c5948b7d05722e7c1978a1683b7071c4f480a11ab9071e992829f038e0284421820904ca19d4331836b06da16bc42f885d055a076c59382c317010ab60a88be305a62f1a14fc1c70142210c1048265055a45ac05782cd06d62f8c609859f1201071e1b68369038e1f5444489e8838f0dac511829f01aa071c1568151045e2e045828ac917ed0a7e0e38b3513d20dac1b686d51b71071e4f481c715f6)) (q (ReplayFast.packedGroup 6 0x186030916b05ee171c13291bd18ba07fc769811f184203ec07f834708fe11e43ee8411064a052c8aa82a5064101862e382b102520b8416e91bd18ba07fc133806101524f14189436981020f02140c8c1116e0c3c45a426196a21534130851e84c7318400b8c5e8347245c25a84bf1515065620881a281e344e47f440d1827a03440d6826301e2065427586450c8614c42f2832b04820a04400836906db0db41de43698a3e077c5274281865607fc12080d1032a098c32285c106d201f410e84e8832b098c0ca853104820934a3681b0832b06548f9827d05020994883419581e2098c0d6918501a20f348f992b1085607fc2748531064a06542fa44e98b8e2f4a1e6c0ab126e1f1a0cac263035a03c48c28b83032a099c94e8053282d06560d682650f8e06c42b789a30b1d03460ca813d035a098c1e6851b016202ac13283c9253a13a48c280d1171e2f4a068c53128da08a42f2918307a60fc4192928905a2117406883ff1f3e14867b683e71f19034638c8e8101a23d92274c4e909d64a248c1451b832a1c840d843cd84c60654078804100a6268c1338b4117f506560d680f1032a014c1f741958a3602ac058813d035a098c298826507924a74192877d079a44e40ca92d68a3704f413189b3205214c419592d7064a09040d982f48a2337cc6fb83e11c01098e131813c8a13486c5bb42638c5e06b40788263287610b477a832484c72cb4195813c81e302bc078417588524632078c5110a3613ac0788bb7018a030409e8267008208c496c82630a1a08149448b4c81e3146c2758509006a03c40ba451b8102441c5db451181022c82030c0ed00c20922284c0af159d141629d8e828a07133c21e845089f314c496b44f78082268a27ac5270719135e01e80b2897714b458f916f0e66140c3c744138a46045c3c9433d8cca0cf4178437580064d4218eccfd19ea0fac641426d8006436a112c6f7146628a41a68a4482df243c136826902dd07b60b7822483d705543e9416f83da05bc2148a2d04ca2ad20b7d16b09f207b401a816f03d60314a0d916b063a26244048a40863b07ac0b780c503da00d4a0d831d028a0a4c1958630863b23d440488ba83d707b40b7899b018a00d4a0d831d119e07ac8b589c90d12107ca2f877f0e5a0dd418689a8863b25341aa89a885fb34cc18e8cd482eb07d40ba80f5082507b6112816f03da135c17e817d113e031410081ff0fb612ec9a3827e8977095405e86bf102d0bf606282010fb617140be84d7036629cc17e808109763b4c25384b3126a29c225dc1ff040230840548265097628b455d42fd864a084c35b821d0cda0bf226bc0c503ea05cc0578601082507b611280c502de30540f691db04f710449c541ed82de089413d821322d607b213dc2250d6e0874336827b05fa0c9213dc225018a09ec60a8c2104ca48ba17ec20103fe126c96b8b8283db0bf4a1081ed24410896112816f22d6238c0f58a0313be0c340f6c1ed27c50896112816f22d6277c4f6835506ae256450381f5015e48a426392d8844b45ac501841f11c605bc4ef830d06c107b6395877b291d078625f8ab082df27d426b841122d62a0c343891503da28cc040817312f6051449c945f0eea46440b780a1184a078453392b9044a13cc73541e1869e375a0b7c1e10fee2a1c0b6816e89af45ac5418687018a28cc48a91db12f624e404091790c9e028420f81e10fee2a1c0b7c16f2572299a268cb95009e4e5a266cd771b12360c24e8d4a88b304b4002415182a21162262c15109ed04a60a881288273054409c44b782a24e3a174c15105d112b60a88af28937054460c432782a20c9a24cc151125906760a8819c8913054436f445182a21c3221bc151158110660a887a28827054438043f382a22c021f1c15118c90f1e0a88e9e87570544506418782a2061a08dc15102350e660a88566872f05447d6438782a212221c0c15119b90cde0a8833686ff05445d6437d82a218721bdc15117490db60a8854286d7054426b436982a21af21aec1510d5d0d1e0a889fe8677054433b411d82a20472198c1510b6d0bee0a884f485af054425641dd82a20772166c1330bb6004215fc34f0009097e15e82bf0021096600a801f0031087600a821c845f090410081ff055908b6526821317121ada10ec01f21a1083e1008043077900667c58018841b005c1528dd483f705442b541f98b6a09220d5c1cd02f500b60168dfe834716c444a41a1819605da0c6c2670faa0fba016c02d0021051e235846d0021045e1148035022e063406683ed0cb503360c681170452051c0d081a3045e033463f8471007a4c3c55741a3834206340a3845d022e08a4646803d261e2abc01d8471193506860c6814708ba045c11491c7047608b401e930f155e00ec2388dd8831b045c114818d047608b48de8eb4831b045c114818d045e46f4654418d845246f468c4147822e08a40a38511031a03346468c9b22b6196c557826505f62f2466140cd822e1444114822f18fe324406682650cb645ac057859f20a225d20c6c147022e08a40c6822f18fe00f4132946d0cb64c3c650850d0b3e0f84557856328ba32ac65786370356024c5878cac831b051c08b82291962323401e865b261e000c557826528da024c65786370592330c286831704d6460c4f284e513bd051e0a881170452) (q (ReplayFast.packedGroup 6 0x3da45ae878d225a00ec000821105a20b4c8888f328077154c7a3841522b6090c7428f8f019a3da45ae87950e723e441f684f51ad6117401d40cd882a456c1218e850452154c7a38149090a0ecc79980cd1eee0b4c2ae44158aa63d1c20a8f93082f0b147ac44159f1e4c847c941198eee4cc2066c1190b8a0332203ca1d1e8d101689b8bea846708cc4f184f482570b2409543fd828a24e407a43cd828a03d21d6cfa30c1e3e9a1c4c2c5058600421c3c0af0c0251fa1c0c091077903f63e980fc86e70dcc497828d12290dce0f69092825f04bc49c8297143d0d1e0bd90008673019c1de432194460c946d0919d127502ee511832501e9014602880bb10150c7e23789d886270fac06c4301800643a2170c42104290b7e068814482a7054c31a42d9810206748de4077a436127c03b42af882a0aba158c1a3231e0a5c50442af8712249420b8836854b23e42ba88fc854723642ba88d484e30d64138426f8b3e000a128c4f128461382110d04501ea0edc1d8904919fe40940148165258a40fca4987450d5a094207ace271c4609bc70f80f51c3230849628e2508fe0ec4152801081eb389c15780f51616325471282a30e661a5c711826f1c3e0fb469d852b1bde1dbca1283e11ba2386c1328e1d07fe1ffc11042af87da34ec1588093055d0ac615783ed1a7600f407a82291616325471282a30e6a1e74399869704de387c2958def0492167ca128b671c3614041ff896300c615e48ce857d0c6625c4226948527fe004207ac3ed1a7609bc70f80f523fa0ac2137cdef05b23864208826e85b30f9c713421d843a0c5a160d3c317c90ac671383b71c320ed470d83ed1a7637447128def022e167c18f82651bbd09be70f8e250b4609bc64a80390766389c2d883dd07d638747118d3b00d6024c555918e84df16c47138e1f01c638942d183eb1c4634ec5b080110c1e22ac7128e1f0b46020407f916b07820ac4008860f015e09bc70b898f06aa2a52158cb611c450abe1f08e1c854714ac151838c854b386c0078e20854711746108e1907da0f841f38d3b1c3a388c70f81510c7d09d6180949284df4c8471242618bba004210fc5bd05822aa20fed1bd006a404206fc2f718164c04a118a23154e08040ff87f903fa4b9406f834283fb0bdc605930114462a9c0ff87f903fa308410f82f11baa070c05581a90902450210fca2318160bdc8b585b126024a34a2382f303fa0ec4a1c80d127fe44e40d182f70516241476093af00bd07f617b8a2318164c04a1c85990b62109c94681ff154e034455d824303d64d941778fc7003e070c0e993ff031a099c1598275139a0e0c2dc845d06ea207416287ae83df09bc3a041eb85ee07fc12187ef144507a689883af0a8e07ba0f3c31514f9071e321864505ad06f640c92b08293121427c40478a76071a004c2c7023e0594014860f001246f4114933d008e0ec46c18abf1a9d011e8de822900ce011c2ad8d730b3a13f43ca86ab00e6238455f8d48808f354455f8d868013047c03382c905820b1c307852508de0f041de8411072a05245b187310e761cdc399873d0d5a1d9434b84c1092607a442a828312e2202c03991d90cfe079c5a4924b0012011c02485010a6a14e429b83fd0ee606f40b890f10796121c6d941e980ce08ec6b08d5f077a40bc6a441499b0235e48178d4c823f08d40fe40f194fe226414b8aa4819b010447280d1029102c6769815903d502468b580b10762024421383b50142099401e80b3011a47b407880cd023e4c3c04a8728823f45ac1329423007a02cc04783450126047c0bd916b040200f40598093011e4c04958934723e60cc42c387bf0b8a3734586411f823e07167b08f5307c23d5a08fd42322d61d7c4c592b109e613c410584e3088a1e12078c24117cd02c61d88091015602c4132832506564c04068942304822e0c9ff92e5012a03c2048c42707620ed40eb9143243607a400a808d0122024c0559423023e47b48989155043e17440e241e9a2d6135c21383b1076a075c90e91432436418440980b10d0a4c04a1184a703d21a8435f844d0eee09940e2c201172d07060ef8eae81bb0b6406e411fa2d64cb4113858b268a43ea081c9fd289d03ee0bb84b312d103b67dc829122ad018652f806112960d3c4da406186aa252200bc5310b8e01840e081c3002e18941598373003e101c95380ed002e171c31282af227203448b580fa802f01840e080d122d6005c1928c5d01fe09941a2913901f745548c781a3086230dc1aa93d1097e41d200bc061038607048b585c7070203ec00b81030c960c9488285f505c2101c23f82d70ad210141de41038cbe197403081c103860e040e2810303fe0caa081c325054a44142e38ebd04c2096c1d4851e802f03ec03081c103860dec20882f70b8e44e415982af06e6005c00f801d05c2101c61387d505ae1fec32287c7076245ac57885ef064103ee03081c1038603b61bd826680c3171c07d80d100c203b47bc811b07560eb417082df0c4a07743238339030a047c612810322c600f4a3683130bea0ac41518bc5070d0ac62e385f508220bdc8f9807d08ea4554094c3610345047e3f5803481db018408f80ef01da0f0208fc0c304ce047c192832b03fe1fb208fc267018201842e380fb184e4a9c3ea84890c8a1f1a030c5c700c203ee20380c50759) (ReplayFast.packedGroup 6 0x474409440cf85ee0204208916b043a026c00b832515f250548e88d7b23d2052c067409b8e3e01541e8809b0f110936208916b0d164e2c27d88250d721dd42ba863a848b10444de412781020ec42978c21008a11e48de8249027211fc3db842922d6463c2188127017f09140408249040e446411680be8273129409c8ed2817f02048b582fd048a288c0b4828105e62be43a084310afe02fc0d191d106aa09ca122d0411e96167c8214231800e193424082de83cb079480285b1186e310a0f2d07120de148c01c8d070a6609340008c371d4e06c402690631dfe1e5413286ab1b2e2c5ca3041bd98ee3fb20dbc59f151906c62cf8523065d06ae99f800680af010456e40078b6200040f28057212e001c84b85232131001e00382690362404c000904f06de06ac51b4007877200040038a8d047634520d8c247048234543718eb0829312249394057a09e0524000836910ba425c84c852303ca06ac80982470482345475880571c7e00a40d882651e1209142b1826b0f3227e41ab85788363345484b90990a4607946cf80db15c5015e68a800103ca425c1b4805300ae367c8d3909b01b631420d5c2c50586426c02b8e3e82930ee40008be7022e079454640cb883a4b0c8db403b8b6214cc62e81491842032c0228109006a02041d9803b1116497425582ae80771e6c01d840723d640e480f9035206e11244e541a79f4a0b1c6ff40f3a2263b2a065c1490a66317402285b1007203cc06581a703560e248899220835705dc3cd908d0b4248820d3c0f3076601145af40cb9d8205dc88a8231019503ce2998c5d029200d42d880f300023b040bb9115019612049ad864d03360e1c45740f38a6631740a480390b62099402283b30102069c0d591130fae453c079918e83570e240bb822b0f35069e2998c5d0766052401a80390b620994021847b093e1f5c167836f09c629ec0d34149984214cc242847f037a099401c81b1036e10d438f81ab029106de23f81bd04ca12140d885b10d8611e429985eb230a47cc1d980810a9a127c28f83df036e077c08141bd8d8614cc23f8c5d0aca06b40de85eb0f6202042b389f71e95159e621831505e60fd4a2345658d8611e42428533008a10d438f8b37029314cc23c83b3010216c419381488ac30c3c493455d816e0a3c40841e783ce23ca2a7c0410645140628089eb117a140453544639de2355c1f68ef88833352c75183ed1d35101e5118a4d080d098607a846308de40fa098c13104c1101e3cd91ea85c71064063843684bf0b8c12f815d0592382218acfc105020c5420344b1886a1c7c2ae41b799c235a40db449f9d92127a257c4b1097a22921a1c5f102f6170c1a142fb80820bea16ac54f148e12bc16a455d9b4e288a2adc4cf0df6007c1e944d5885a13541bd45559a3e1c3c62b454f96762ab2073c1f101cd151e21480fc8a87051450f80f481d302dc074445986b6116229fc165002114e6516887687030e041e045379e623db228dc53128d9040e42081030dd5140688089ef05162212167d2e1059d13f629e853b1d7507065268255038113e68b589e1128a04b44d544eb962a26120edc6d703b513a68b5891b12fe04b451b44419fbe3fd433484411241036606c8dc889c7184c3854417882e381a104c20900f913863af92b087b724a47ec906707b6415226cc4bf02a913261c18b6d26e228741ba44b385aa23a224fcac517f512560bb938d02ee1b4c54c42f9a4020be2244c0af00a5016602c8b82890f322c4838d3288c318540aa444d859237b2222c25f1855106e20d8fbd0592057220dc2bd16f50be651b834d145507ce0f981f1111d0586512816105f20c3c531406d8c5a2b4a009c01300d9105e1c484d884c711e4131420d803e083219fd2e502f2173c19f4359a4a22a7a108c08117d1060e0148a2082b3006c0c14155842205641ac885922d605521acc8d70422275c0ac89510e0605da108cc0b138608444e9815912a220540bb42118d1a08444e1815912a205dc60593e086234d1c2f5893c842345ac42c84110836454c4e3415982b208444e188d706220d82108c21113a6270c4e7828d133e00d40b9421182b203444e1821101be4e2a108c9c30422275a0acc159084221620acd16b083e274a0aac9d312a2270c4eb88d706b2107c66f938a81fb020406385ab02aa056407e44158102201a206c46d01e908ce2938232829f053c8db440791820c344c0436d8d760db213bc1d304ed0b4e51a8a3b09922592150c5bb08c2125421d421186ae05da0b3c00f1acd03363d4823b06e900e6565803918420334242847b166602041db83b325ce4164839907120d6003c83740cd807202041db8167032a03320b3c005076e020401c85b1186e24fc5518167200900e61db85b1007230841db83b3071e03cc97080810293292c72c800081e751d43f4844308190336802861520dd000601d8c21000100ee01d8f93000211fc7c64001878200046fc8f690062459401d8f931f1e149c2988c5d1e8e08cc3618e84807717540008df9019a46f40798cd1007609047c7811f1d0903ce0008acb054103360008df908de3da401883c1006e3e3c30784f5043e1ccc7998697080e03cc742811710790006000853300820e4c00084811f1900ee7a38613082e05da000c3c11f1e154c7a3841522b608a41218e85019a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4a0d80c1013e3094769833b03ea015c0d440b181022cfc04080bd2836030404f8c251da60cec25b80b100b245ac298868f010205cc02c80bf22d607ec89e84e708ea0ef469f84a706da0eba05ec14d017e027c058805909e602f4040847509e210fc21483bd2436045c14f8145086609120a6c09f085238f20a2c2f71576302a05ec4f12506257a058c09f017e1f1c04f82670162027405e41399e7e35040a240bd88520f52058c09f017e1f1c2b78266813f02bc02c809f016204e427840b1816201642f980ef015e03dc17d80bf0a624fba04fc09f017e02f40ba81c4817b016405780ef01ee0bec00280b10baa508405480ad082202f417b8153179a093205ec09f017e020411c80bd02ea262a05ec0ef015e03dc17d809f016202fc02c814d015202b4040841109e611d42758c8f02ea4a0c4648429157502c604f80ef015e03dc17d80a900b202fc20880b1017a00140a6815702da054c639900082db020411c84eb000a03dc077805922d605b420b82c704ca046c841934d0fa60a8c553843682db02bc02c841122d6231447888fd054a22d447c828d06a6236c0be88ee82af001402c808122d644546648f611e7e058c152414d89e2460c4c540bd816203bc05780f705f6016405f841122d61a2c09c84f1230602f45b94139815e0164918817a817b5084278918309f624ec1c2877307120dbc3b4893927760b4a058c0ef015e03dc17d80a9015a016405f8081033a13143be837b016205ec0c284f123060e145b984f905720732058c0ef015e03dc17d8005015a02a404084c50efa0dec0b682f72842028402c80bf082245ac13d84e90d1613ec3ba91910b02260c2ba891920f5027e02c871f0a321434077809f1d6602c428680ef015e03dc17d8059017e0d7c2b7825b02f6001427c81c48163027c040829e813f027c28c850d0a2603bc05780f705f602a40568059010245aca36819d0fb62c240e5868f016201f47dd40b18732144c16b806d0c560cf40c38226813f1c7c02cc09f065604e405e809f03b60cac192801722d60b9417381570bda07fc05880a904ca01648c2842909a902c604f8081017a05340588017017e30948f4818c83b7027c195866d0273090404f8325017a005c0408138829b027c1958325017a005c040814c82a74e2c49c413982720bd2058c0bd013e005c0408325065602c40a6c14d042604e474e40b1817a02c404f832b064a005c040807d02ae054c769940482af4a2432e84ac82a702a405e809f002e02041208b068163027c1958325017a005c04080b102725012058c09f065602f42f685eb06960c948b583fa813f054c04f80b10cda199432e8157038f10a405f8081077a14241444157813e054c058866d017e45ac306860922c21adc08b8ad682a7027c6058f4b027a027c605810b09ca054c21481ec82a702fc183410b88220d841fe40b1813e302c09e80bd082202c40a981c70fc20ff4085836082a7027c6058f4b013e302c09e80bd017e042c2f6946d1b410516546806127f1042e8b581450a860ff40b780f50526076a058c09f181604f405e80b1038e042c27c81530799042e04f8c0b1e9502c604f813d017a02c40858153981613e407a847d18aa010464782888217027c60580bf060e027c60580bf147e467a058d16b085230ca04fc153017a14c40ab80b1013e4f042fa409f82ae02040a981ff017a14c412484290bd64f4c5e6834b021603040548ab9013d055e0408429017e2aea0a9c0bd0b82054c298834a82a7020403bc249085201dc05f8081077902f605e842902a6020460582f7041e04e40ab80d1017e2a9c178935b045a2ae410687d3099108b6068935b2755083e511815282af054c51180bd02a603440a282f7017e02046058c1502720bc43e6913908ae294c0ab862282a710a40a94157954e44c40ff8a8882a7054c05f841122d6055c326832b027a07b426784e5028a0ff4607816f06c107b61e883d30a1a42720abc081167e054c05f813d26e20e6c07a830709f202fc9b8934705d9054e0a98157017a02040ce80bf26e202040ce80bf015a02a45e68aba82af02040ce813d017e10448b58543028a0ff407a937106c20a3407780f7015a21dc0f691dd268e047400c4153a29e02040ce813d017e10448b5864d029613942678543028a0ff46078361051a07b20a5d19d04cd04e60ab815282172ebc99c40cf846a0c6a05fc08101aa0ec406780bf237a08a40ce908d0272411c67e90232096149413a810b207a00a41ce80f4827302048de80cf033a02fc8468139221e288a09cc081033a09241038429082245ac8c781a30d12288c66f822d124e23a48e885a6817f033c1d8933f017e443c09c872907220e3c0aa872908520204208916b097e233440188d3098a1ed446583c506c23a843bb89e0827302fc88780cf076210a4040819d0492203c61080450a66200c09c8119073a4b14001814b035b105c0bb414b8c2a44a205fd33f019e0ec4214808122d623448c78575033a049c0d68431017e45ac8c78575024e02040ce8431102e10a410784e5222a47442cf8777000502c604080b0824f4bcc25040cf824e1edc29783b1085202048b58c2108ba0e4423f8479237a2afc03280cf029617c42dc93a5231e000c17e859f1bfa3dec7ca810f008d052e17b841122d617ac192834b15f2) (ReplayFast.packedGroup 6 0x10b2062d1bd03ad030e0618d071992168468740c3818a16c468780c32442120468540c5818a0f040228c6f1a1503161e080051a2202146838d0f237a08a406282c719da2afc6648ca7036232f41f582651909031604293211a21030e68083e71a0d03061148017237a343c68080bf197a09941f68c84817f343c12582671a160f8402d81971a0902f68a181d6815f18bc05785b1256228fc2c39301066203448b5932d28461a3493c8dcd09de08040ff88010b8a1fea057c26525624d1c298835e810b41fc04280c1015e4b4483c40afa0fe000c83c80050072343404280bd076241740358100810b02fc6cc80c3013e001405780c5210241e4035808520ed03166cc80af007e31bc83c40af815e3662061c00320fd03061f69052815f414c05780bd8b62031483780c1017e41bc06280391a1a02f48048053000a058c0618f5e818b41fc062906e817b41bc83f80bd018b0f9c82940bd817a366401e906f017e00e429991bd157e16c468682291ebe30dc1328eab01c63c0c026826b0d9a4e0c434905d0a6a264c0ef87b10ca2181422740bda0fe0fac8374085818e0314686803920a602f40728084817b031c0628d0d20de00e405e9052818f14a483f40c588d2043c062905301d2031c06a40e9818a414c072c3ed20fd03560729008818f414c042906f06e23ef48828eab10c63d7a062d07f000603146cc80a301c103160148469021e02fca37818902ca3d7c09a86c10eb20a8482e83b120de16c4061cc3701c620da05fc0bf00723434061803f20fe000c83c806b18de41dc8408529018a001416c90091666206a062c0bf018641e42409328818702fc02c906f01830c4c83f40bfa0a6016483780bd87ce41fa057c05920fe41e400180930142021484084d701a217cc38f8820810b366483f8f5f00b209947818053000a00f42ea8003012641e405981a509a64b9404282c708364024882821d1d5609ac43b84e707ae10f428c83aa810b016404980b303120014238852d010a100c1f9877d0de22dc47de810f16b241da042c189000a00c48ce84c3099e02bc83b407f8b62037c1db813d22d6019c01a807b00fe021421881a3102e049c05683570b161f7c91685f90e22125c80040ad834628244b9828b0179021601a930100fe08a42d880df076e0ed497f859915f24bc425184a9010a02ac0e181d326e2502c6d0919f08a2027426782ff08c604641e88419015a157c13594830f1902f650481a3024e36140748972816305941854083802a006c04140af88ce043c6268b70815b155c14e84fc8153029418a409f81260522040c25307ee21ea03bc1ff0402084c0e0401780b2020403b80af0152005c69580010c9e09946838cc10ac6027c69280ad000e155469384d3068a05ec31980b11a5a02f49548c98817b34ac0188467272236aa058c0590b7611940828ce326b604ac64c40ad8102016400b80771a0e000461080ad16c2120416c8d2d19ea10141628706815b020400b80591a4d027e0408059002e01dc054809f000e4b14693409f80b20004040916b0e1e349c26783d3092e151c8e8401780b202041e091bd015a027c058805900ee2d8429780ad01024f6405e82410c92461400b9372817b016403b80af010245ac20288bf11f2246c1aa906c816346f4056809f00b200041c581ab010245ac06a849b080a24fc03986a70dfa23e414d830f285d02b602c838b035601dc05787b704620794132886c813f46f404f849b00b2000446191e70f36444c1618176813f016403b8b6115b501de04080ff00b3027c3368665017a030402c80ad016201dc93681810082050c8d681150226356c0624059813e19b432e805906fe03049ad8077818202f403b809f0cda016405f832b181602c407a926d09f2042c7a88f411e92123c38b87310eb2175ca4640c1817a027c332865d010245ac0fa80af283605cc61280c101860f8c08b80ad018e015c69f8ba105c5031e0408b3f017a02040b9809f0cca02bc6128c0b22d6506c0608077017e031c0208c0f233e12340b740c7840a03162869402817b027c332865d017e0204056819d053e07e405e81f5015e506c0b98c25018e0d743068aba817b03dc040809f0cca1974056819d03f20a7c05f80bd018a03d4077901d20323eac38a8cee81ef020404f86650cba02b40ce81f9053e08042e582eb06fa0d2c57240ef8102027c332865d015a06740fc82010cda0164077817b0cc20d041328c2481df027c0568081053e199432e819d03f202f406280f5201a33b41b88fa8818b027c0ff8201015a020414f86650cba06740fc80bd00b202fc0a1811502260dec155817b245d02f605f8a230c1a086410840ad813e01642e0878480ef01dc057809f0b9219b4332865d00b209943c280ad01620c6491883410c1a4d4a056c09f0cda01dc13292510b9202f407780f7023a02a405780ad0cca197404081f906fa092410083411612147c0908570817b027c336865d00b202041bf8b3e80ef027c2e4866d010201dc062817324da09fc35b82570a92147c2988201016301640bd808122d62cfc605813880ef027c05f8081184601dc60580b101022cfc04f866d0cca197405f81c7233d01de0588081167e01dc04f40b180b2027c2e48784813f01648b5868f0102027c76980b1028a0bc405e941b03b202fc0af41458102)) (q (ReplayFast.packedGroup 6 0x453c0ff826702d3024c05941518b62411c7d184e102a23724104808501be16bc142817a82a33e8c09d8d35208e036c0c6414b86ea000c0f28ba301b104ee98085b100fe08a41db83b5027613840a58151082a1ff4121820103d612c462a890282a30dd447b81090179052ea059047082a000a09dcfa31ede000c1f684151ae1043e98083bd25fe508c01f822904ca090461080bd03564674049919b179e178c273915917a502f60018fa321723ca486693671da102b61c592ff0b624c043af93711aaa4ac48a780ad04920ef405e8b8500c62ef408c827f099e0942056c5b125fe453c980806700fe0ed408484f309e244ec97580ac820f0ed41d88be700c70ffc083896322aa48740f486850c1a031c1c08063078e0dac3af895680c70ffc063859912c645540ad86850926152c34693ff05fe368406684870ffa07fc1008e1102d2018c1608795079e1d9c529845d0981041e1ff896322aa133c8a7814a810f041c02d808717363d02043c05b020e021c132901b20320ed4807853b1de23d040848e9b065a104a043c10700b6406c1da900f1b0204240438109076a403c80c8f411d36406c29d841326e236843c684010d2625e480a40879de2158c0438e9b1e82045c2a041078076016e67e805b19de01140838cf5076233c467d8cf9258a31bc67b800f19fd041e02d8cef19fa10441ee831d19f233cc5b0806b0356072c67f8cf7031203d413085bb017e0b245b5810f0f5a1ecc3ac86c7087612d409b405b99fa33e4083805b03963812083c38b1a45016e1c58d2301ea0f841f38cf319f233d402d845d08ce054467b405b871606dc1f08cf3198e0a3c049803d19f2016c012810709a6099405992e5031202fc65d8563161603d4295838d0e761cd4364879d027615e41a88357260506de0eb8cfb198e045c12481b6851f167c67d428d8b1a15c2144c1ff00310a1e0498496850b07fc88180b285030cc46e6426b99b60b24649401d818e393a009c01d002501f603e805484b7107c96442038a5228e20dfc2c9037d07f6303895a83733d5c7b083e51ac506a606a825a834313cc2418481012904ce2ba891a8227065c0cc85d902f9040676081a081db3f5c59c40cda252185430990ea818b479c1358dfe80eb1f6415382032241015619580cd01da0a1c1478a8d0b621044980828b02aa4bfc4dc81f10d0613ec3b9874f2682290c1e189bf00ea03140808155134e17648de80551816448a02ac05527fe4f6a062d301256218bc2c393dd0a6232e42fa4075819a03b4143828f151a01d4346862f0a8a4c440624075819a03b4143815505160a3c54689b10bfe16c420892ff137207c434184fb0ee61d3c52189bf26820f0c2c1810106c604cc03a947a81db03b407b8113100a06e2089c1fd022d03b60668285100a06a2066c10b0ed60a44066806911bd03363b5829102264bfc4f980b901da1a0c2d884110e260284133914f006a46f406641e5a6d20edc1ba411382261dac14a88e7097e0792089c11303c909ee25f814c8217042c089c4bf022504064e289a105160402099c9b5132e0a2c099427384762a348de8265186e02142cf90551b3600bc01a80bf01b620745bc914f20be0fc4268423b817e08ec042423f847e05b2135c755000106e625f89d0802f005c0cb419d847206640cb817d0372067212dc0c7000109460e984a6849b0efc21380c1077908c6118808f011a06ac06084f10b22103a122ca2d018d0306118808f035609440634017802e030204fc017013d02b600b80ac847f005c5ab4239802e140211ac017056108c600b948680bb005c02e41f3802e07ca104c017041104be00b812e845b005c17040f1802e03c20cac0170329085600b82148457005c165420b802e082a02dc01700b5040e00b8102844f005c2bd4053802e014a10ec0170575086600b84988423005c23b420f802e27da106c0170fa1081600b8af483f7005c1b241f9802e447a0ccc017033107de00b88ac83eb005c11541ed802e21120f3c0170669026600b809883cb005c32a41db802e28220ecc01710e5072e00b8616838f005c28e41c3802e273a0e0c017047d06c600b8a188357005ca3741a9802e10aa0cec01710bd065e00b885c831b005ca234187802e4cb20c0c01718c505f600b91ea82eb005c9a240b3802e02ca0b9c01703ed05b600b883082bf005c41b4157802e21ba0a9c01710f1053600b88288293005c4274145802e214a0a1c017110904e600b8880826b005c4434133802e2142095c0171055048600b882e823b005c41d4115802e2232089c017104d042e00b886a820b005c41c4101802e216a07fc017104503f600b882c81ef005c44740ef802e2242074c017106903962ce831280b323cc18681e6802f005c20f801700b245ac8c780fd01ab194c25f86ca8133226c25780988187339c6c540c182060d9c2808133057d00e601c80051cfe3d7c79f8f5308da00c4119403b876e00ea05fcd0f017e340404280c31842342c1d8847f08e6030205fc0bf190a0fb468740bf9a1e02fc682808501860f846808d0b258a0ec45b080c19a12340c0078d10817f02fc676803d010a030c02c8093199202cc2cf80df188502fe05f8265197902fe05f8ca70182343c04281b1199102fe061805904822afc1328d01017e32f2060c0c30822030408b40c780b2) (ReplayFast.packedGroup 6 0x35cc368803d02d2062c0e2403f802a38040b28f7108da00ac0af8039071a1cec35680731f461544082403998023e8a019c4210001007e1ca83388037019c8de82490762018a00ac03300a2007c01f85b100724dc400a930101360ec400d92c5094500fe01c80c32085007e00a801f007e08f4230403f803e014401c80150b3200fc00180d91f4608dc06d822a807f00e41ba401f8072014401f801f0f51014697f805080b33174286808307a901468a7803904cd013e2068086807300e401fc015006900e600f838080670054195401f802a46f200dc1a303b60a444684015802a006c00f803300fe00f41008393070100ce00d8015015e13cc132803d1842014c0b485f307f2262a00fc01b002a091c610838080370054029801b007e007c00a80af048e090c1008e65007201fc7dd8435011e0d0a00fc015003600cc00f824700fe02ca01fc01b002a1d7c2d7867900ce02bc123803b25fe01fc142841500b20d1a00dc01504ca006c120913b0b62024402780bd0649006e2d8801501224bfc027801b015e4c04028803f16c211cc06084a301be016c07a8221168a027a01fc0150b62006c1328091009e1d7c01f80af26020d64036883f00f203340d6406d8946027a027c015003602bca11804f0c620e3c1328fbb16c210d41a0805f1eb9013e02882290b32013c1208dfd19aa3e7c7448029012d013e00d8473009e16c400a8091154202bca11805104521664132824125ca02c403680bf1ec2029c7ad406d80be12fc24a404f8b62005405780910499006e1c08015802a013c1179301048244ec8a8832504ee44e47f48015009e09048a892a30402074c324801b0129013e00a92911446013c02d806d0036005413482290b324dc497f914f08c601bc80d8d8101b60a62037c0ad00db006c00a92ff00da453c89d8241233e005497f806d229e49dc89d406d80360fba027c0150b16022200dc5b100360054022810725224a8c2c593010822096451192f10862068c3d381268037041c00a9301048214cc022913b1f5e454407c82570a3e0c941548276802b0144037806d002a006c0278cd9020e018e7be8229048230840328e8d1f4e1494307811f04ea380423d8f98809f018c00d806d0b620144027853b226a014429d810707ca3dd2083c3b10b61013e11480510a4616642ab87950d561e3434985b100360ec4036806f020e32046b39493009e35b4405839d1a71041e11480510a4616642ab87950d5616c400d83b100c60054036806f07ca515c66782410a66010c52c880b1bed029e29185570f1a1a4c05394931db502c629e8504814f148c2ab878d0d2607443b894930b721e147bf40978a4602c200dc01b00c74bfc71e401b80da0fba00ad2ff002a01bc036801b077a14cc0318ec10136037c317809681373d3c6b083e51e89025ea2b80430c6204144608943256e1b72031c06f00360ef4022801500da31bca2b401b8b62005403683b107dd005603782492602508c2d892ff00c6034434682190b6a0e5c00a801b012e45240b982e903d245343468281031d018e04d92ff0b6210441e1806f049201b4031910f040e07bc4b94063813616c403780630491026e0378107014e16c497f824900da508c99c8119077a1044299809b008611fc3188128813714cc0878631013620fc094cec1123a230413889428137026c245410f88f6137c0bf91c8820f4bfc037824900da041c08c80df233e30842738f4a820f16c4208806d01be3d3c6b083ed1e82443c094406380c60ef2053c06d18423e0a036c0a700de16c41de875f013e043c124933904360804a1c815b22aa0b04083806c821f027c053810f012a04ec03780a7013e043c19291550ebe4ac4028854f02a22db473d838308de183c498413b80de029c04f810f064a45541de85b10f8e0ffc09d83090a9e182c43b828b047d04ee10585b0821f0c948aa875f256250c2053c5b10762029c05ecaf9013d029e2d883b100de4c040288c21064a288c02d80a7017a362c2839020817b0c941d8847f258a120425180bb044210c40ed80db0011029e8218d8f258a036c25181da80df01bc044409f8346457c0ed40898b5e19e403385b1048e4bfc1db807f01120164056808680b3063402c84db062902262d786790b6210448cf818d00b202e4054871280df16c42c385890b0a0ed4123824304020edc03f87bf0ebe01bc0448327274a112c27783208113161c2c28247006e08042d8807f0ebe01eca11881704ce31e48a381b906223af40bd406fa602409c177918703fa2f443138c15233d016602c88f30ac2244a028d2ff021e38f404f8051021e03642d883b109c204ec11483010006052c86690b9004e036c027808900de1a9c35880a7031213cc0d08473074d027e2d8813b0356024404f82650452090405e41aba5fe38f41ba4151a5fe133c2ad809509d9027e97f914f00a2138409d919d231a027c042934d0e3e02541128a9d099e295a028c5b10276043c6b88fa304520fb40018f6f1f3a0edc070806b19ae09042998f971d16010c0288dfe821f16c409d8091048e043a09dd2ff02a2000c8a79385027502a6054818c82774bfc0a88003229e04ec0ff82010356062409e81b719f63d346c68ef700a6463407a80850e3e00a482482030c6e06fc164903b1f62211c10e41b781be06ae97f81510006))) (q (q (ReplayFast.packedGroup 6 0xb0c7a5406380c6144407a804b056e37b2031c2bd05863cac02583068093002c1f08229048e05042888283199d00b600a800b003e005c132803d000200b40b483e70a423d4c273819f03ee07d438d857506a20122016c0010016284c00fc02d00c6000400f803b00a601945b08bf880cb00b4029803b00c6000400f80650015007e00a8421003d019600a807303ee07d431b853f04d5018e0318017007a02841d8806508e608c40558aab00e101ce0d7800480e300544b981db0e4a463a037c0150266247a032c015076200b4005801704ca014c032848b00f200a4036c177097e0a92032c01b0762104400b802d00be00ec132847927fe1e148e093a500ca02ac3a58f5c80cb00f4029812501662ffc5c583a316a2288c52e843080c700b41328a2d00bf00540d4402d802a00ec00d801704ca00f4029802d00c628b406a80c704024ffc0e680d30482084c2028a2300be4012031c02d00360804132801516c200ec01e8053032e06640c0845902062ffc03184eb06a208e48e085f080c70f24324405986a208e2028c015032d00b600a820f003600541328013145a00ec1c5820100a600b41df80590482084c0288a230176021c5a281650ca640d202cc265145a005c01e81df04fa428c220942c80a30054008838b0482084c5118087222640e4071816502bd00b600a8244803746f400d80550a36005c132803d005a51b4285805100a61232028c123227245b44c987cf019201d2016c015005a099400d8055145a146c02981b1002a0574008825f082e106c15e90830b3e0f84546906900b208ea01cc015018d00b600d802d002a06c2016c0150036070c2ec82268037005428d801704ca00f4029802d007244548de9105022e2a3400d80010aa6014403182c90a22012c6fe4063800a021473f811f017d014602991150aa6014c8de8f73222a44147478fa51ec6005c22e813f04d500e68de8038808f18c47608942807300b4005801704ca00f402980391be614441f380511bf900e628d802d0016005c132804700723dcc01e83e107ce3e24028c04b000100e601e802d0016146c01c863700da0144132801700ca02ac049804700c613c2032c0b303120192036d105022e26ba032c45d1e82184c27f87b30d8e04dc0b180351995018e00a8ed91ece022c005856309864d344b680c707e20f2c3a4878b16d644e47b54051807a099400b802d0a3600e4023800b07ce000402583e1039e3e12025c09309a605a497284e7034a10f48c1811b07e614643be82b4808f014c2484039810a46f487b8f6300a6001400b845d1ea600c425d8117220a287479f402d8016146c00b845d04ca014c8de946d032614343398029091a12440168b75006213d439886ed00723d8c87b821f1e5900e60e78ee502ba31dc7c4402998561114226815c802f00a400b80d10be5005e01c80290a62099401e8053016605a4047804700961f242fa85c50b862c3400a864b0bf2005a025cd5915be05ea023c03d02d23084014853104ca0f6c028898a807300a402380d10a6200f42fa81c90b8a012c2778038809703440ac80b2808f17cc01440398072014c0234049802a028453b8143084219fc00080e7147e02d405b827f13dd00e6024800b04ca028401c4049809200f406881688093012c005826501420122025c04b03aa00a42988265007a0e14028c01509e613bc1278643018e05d40c387fb051a317c2e287e5066d012e0ea896c8093034401c4047984214da01fc015188500e600a9221042a08b400080c70e4a14e2014c0150052002c01f80d1007248842ba8048807f09940148039007e011c0cd804983c224ca023c265005200e4279803f807a4d1c0ea80a102ea05a40c38ee9136e071443b801524421c940f640399842014c01491748067005480b402b867e02048b982170a3d00a600a82650052031c5169016805300540148c21000e014c1e081470aa6488460a911280530054014805300660344015819702060b340be4033802a00a41328053032a28b40cc819702620602015c265007a03449a381751dd100a602980152442168c2d087bd038d006e00584110b3a43fc77680c48017002c66c81091d1a002c66c803b0052014c6b98f71005e154c7a7802b0016336401d8f710052117c2358f9909ee3e9a005c02900361edc005401b875a002c01480531ae63e8c0198f4f157e01947468fa7019e006c06e4033805200cc26384811f3d00ce0148f3b0f6e114c7d34029805200cc0058cd8805300a4700803319b2019455f8fa31f4e047c746402980663364005801500523df41d880011e9e3e8c30a80331c0233640b18105084624fa014cfa31c0200cc66c8f4f02c600a41ec823d17da4cf460086a31f4e1a4c98d94930926098c7cc4033807638047b8846d1c0200c401a85531e9e090c746802b84663e8a005cf710016014c1f483ef12ae00ac7d38b630e621a4c0198f990802099a019cfa3002a524c019402b802a00ac1828a611f323cec08885bf1f46011c019cf7d07fe031a015c46b08be3e9c1828f9880170054700816500160004019801f883e057a005c03f082238040b28f7108da00ac01c838d003e1cec7be86ad1f46002c0388229022e08f43508f4f05a20b749ef8f3b0a3604346b980a50a2d002e7b8846d02ca2ee400580490096145c0c480a503c6) (ReplayFast.packedGroup 6 0xfc0c6805f8aba0bca02ac05900a204242a9810100aa4b1c08480050076288c021925d26f1015601a820100f604242a980371cca3af48e490e304ba04f46d3805480a3016402f803b091a00140848553082e04040bb80ed00a21db49638447013e49745118659221501462a98101082e00d408490e300a1017e02c803b006e22a401a807b1d7a4cba02ec3b5280d01660028266801715d40054015802a09ca02ac0150339014e00a82d4809b005411a404b802a4882024c0151519011e00a812e808b00541b94043802a083a01ec015041900c600a8204805b00540fc402b802a07d2014c01502dd009e00a8bb2804b00540e1401f802a070200ec0150301006e00a817c803300540af4017802a050a009c01511cd004600a8114801f005447c400d802a2a52004c0151421001e00a891a8007010427b87aa8003002c00a8017000a000c2918019000e35d4884800d00020f7c072806b1ada003c9108d6709020ecc69c8c810012060a006c019002e00140038d7500064b141d881671ad9001e1f580010032004c00b92c5001a14cc01d8abf00860ec4003400d802e4b141f580010032004c00280030a4600340088533157e010c1d88e831efe047c6fa400d80263e6c3078533157e010c08b8e87001a37ea008c019002e0014001800f01464b44008401986ee005a001c017000601ac7cb8d7101c214cc01d80431bfe028c66b4017800a00643db839d002d006600c80051add0066610803b07d6000466a8dfd07623e747bd8523003a028c7a58f95157e11e47d0811f1d11004e01d80130002006c005859d1d82007c00c8c20803f0054318893e8027006c00a801f0c2a0014610800b0076004c7d0801708f618c449f8575008e034450e80a91a71004e00a83b1000a002c01d92c5090218c449f81050aea011c06888c1014a004c6ba401f80163d447a592c51e920ec40078f42803b009c1ec401b8a6601149c38ec10076335c2998f4d1f4a002c66280051ae203840138c4b1f3a1aa402192c50f1637fc0d386a51f2d0066242848108f6014c00bcfa11ade002c1f58f951f3a00041d8800f1ef5004e6b681671ae1003629e804d0ba61562003cccd1926328c66d831f19a50016002803d001a4c3c13280d1030e26dc0ba8019000e00540c3817500a651b4285850f04460acc08b8029151a251c0a483f51329003600280d1001a05d400c400d802a00f41328017000a001c10080d102d205d4059808d0026006c00e800101aa00348a2401d802a014c01e80d102d205d400e8187136e02cc04680c7001a081443e932f073e03ec15e80491e5d007600a801d0015006e00a80a100a600f41328017000a001c10080d102d205d40c389b70026002c00d801d9bee0f846f983dd000237f40fd847f268d006e00d812d069e0054486812b0e4a237200dc177002a12fc47c88db0e4a0532009c0151eae002c1ee81c5000207ec02f800da48e1f92003c015000e00140688175003201f401e80b3018e21f41cf91d0800f005400280d102ea006402a820100fa00f41328187136e02cc0468169002e001c009800d228a17ac06a889302f90066002801704ca00f477487e1268d004e068820100261d349238018802700540cb8103069e08e2003c005007a09940688187136e05d40b4801700a6142c28a853508121d3402a82290566004c1ed801508ba0354003826d003a00c4293838d0e621ccc37686970aae09bc79081bd2181004e00a803d0a1603440ba85150e9a00ec1df83a523a1003630f8bd4800b004c016801f0036080400b8265007a014c006800500ee00540cb811303f24004015900d0e3e460a002c015000a090412383bb017e05940c0400d864a00540068013005a007c132803d004a012c2ba89012002401c0498169092e134c972819c8097288c80540258026007c00b803d144600aa006c013003e005c01e8025001a0584015d001200e139c0b4400d802600b400f801b002e11741208247010a003405f4025803600ac120802480570054009802d003e06640b0828720010096009802d003e006c0158247004900ae0158161200100ae00a8093062e0662012c013017e00b400f801708ba0214006c00d0b3e0092006c00d1daa3ab2012c0151281004e00a804b015600b400d801704ca00f40158059145a004c01287f901aa031c032806305f20174348834d052e055a031c01501e2018c036836f06922e1c14b815280db005454b80ef15260f14065406589ce111c26e4063802a29bc09a829714ed017600a920106ae0d442ba8a650272436406584e7078a29a202cc015032e01640cc402b809602ac016801f0036080400b8265269a064419f92e502f200ac8b9871b0a3e199c3328015032e00f4029811327fe0e2489182410a9a0ea424883a100ba00940d2811a80970054016803d016605ec06481e6805b0054016801f002e1174132803d00a6018c0e2809302d23d740c480c709ce067c0d2804b145a100c1ff918303ba144c3be845b06ba140c87c4063805a002c00f801b002e099401e8053014201940b48511070a13c4036934d00c60d6c096834f122101b600a80c709e228b49a6896b0aea054c39289e480cb0054016800b003e006c00b8265031201b4031c053009237cc15e82c91e5e4ffc7b94049802a031c005803d00a614ac02480631bfa)) (q (ReplayFast.packedGroup 5 0x2c010402781a22572010c4bf0025004625f88ea801b00048cf40078612001c010800d0aa200440138019003e1b6c4894027897e0032008c00d097e0034341800700421544108803d0032523c2d287bb11be007c00c800d0d06001c0108551042200f40378005034651341cf87f506522f2c09e83c3116e00dc05285a90376362c32b84cb262500361088007007a008401280f7123a01a40178a910d0e03dc8db8c530ee61eec075881113021da44fd80a1016a06ec05c8a7d001a0f0c92f926715321b64536400d8b2a102c5e58031076a1ea2003c00d00220084013800700d20cac01a402180a2252c06889c5005626fc30c8049028a10940f881550aea00842ec800e805727140248145236e1de43d2802b08722664566857280a30144015818900c1014602a8058805701240a281f100b201544da802b00b2014402ac7f10fe605140248253029e2662015c0d100562712028c9b50092051434380d71295008e20b800e8033006420f802301fe03f4007818d27c1008e00c8687001e0414068811d0bb215d420f805101d2186401180210c7204840da87c30e464bf48e783c303b610bc1cf93cd094a19b416d405181a2047400c8575001e04142ec84b902da4d5c273878521d9013e272918502d500ae30d825a801f05dc13d802b001e016412586f9237500ae0158177097e236a025c003049100ae015800f236e1dfc396869118160de2015c04b001e00ac348829706c20bdc03b404b8096480c476404b801e00ac348829706c20c0c0bb403f98160d8201dc25300b100de05280e6801f05dc25f800e806b000c02d403380020fba017c00d01ee00bc54c81f3291e1de43d2843913f61dd43d08acd14da125460f402f81ee0034068898107ea27ec0178185257100be006868701ee29b467280d68007019c01985e50a6200d4017845d009e06cc0018816805f00fc01780330d8600dc2f2803500ce021c002803b07da0174266403f8066179401a8531000a00ec01f402f8066179401a8531000a00ec017903d007f17142fa84751b4100be03380330bca00d404380051b1e00bc82386c31d4600dc7d98b13262208a422f849d071a408c39983b50d2e03cc83140378066179401f932b0d8600dc29882ad006a001401d8043233d00fe01985e5006a001401d93110d8601dc8c3809f233d00d601985e500ce4c44511803f031a01dc02f4033800a099c02a8051007600d42a98fbb0066094c03b80bb1446011c2f4813d0096076414b830880ab042402884c7006e154c01a854f11060804080803303be3fd440b4051800a00ec033805900a2154c01a807b00aa015c04e825526e2) (q (ReplayFast.packedGroup 4 0x1400080210781002600382f70022003c605802b2231001e006803f00160104006800700120804191888300b200dc7fa801a8013009400f84bd0051001e01d8003006a00340078009000e00ec0088059005e00c40058041001a080401980488023012c009400b8076003407a801100160072008c00d007603d400c8047027a17cc011803d004e098402240078022001c00f8015052601a41a480168033016401d800d001e00140048037000600d40138019003e12cc6bf80db009600e41998dcd01d900ee006803f001a0cac3a8832500862b540264033807e013401b84431fe900360068001000a000c195802116590036002800c804300840194015802a0162004c03b0011006e00d800880930a240044043845e002201fc269008500b6134802c807b2584004401d84d2007201cc217001100de12b800880630954004402f84f20022015c2130011009e00580f48043050401c401b88aa026414b80528027045c008c4d9003e001c0248019084a00fa005c16500690026004801100162852004c0130042009c004868711d2003c00d810b025a12d45058877009e283c0b88ff08027004c068895d00560022009c0d1097e004c459802b801e0bcc40a401b8842042a008c0110017042c005801b13f6003c1ab867c804312fc46f400b8086) (ReplayFast.packedGroup 0 0x38009000200b400740018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31926 : (runProg 6 (evenMask 217) (s31926,get4 s31926 0) p31926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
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
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h46 h48 h76 h82 h86 h88 h90 h94 h96 h100 h102 h108 h112 h116 h118 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4428 u96 96),(R Z7633 u94 94),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z5486 u124 124),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2006,(R Z6496 u94 94),Z2006,Z2006⟩,⟨(R u63 Z3031 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4838 u96 96),(R (R Z7731 u94 94) u116 116),(R u100 Z186 100)⟩,⟨(R Z1180 u88 88),(R Z5732 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2180,(R Z6717 u88 88),Z2180,Z2180⟩,⟨(R u63 Z3268 63),(R Z7310 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4988 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1400,(R Z6048 u88 88),Z1400,Z1400⟩,⟨(R u49 Z2514 49),(R Z6829 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3553,(R (R Z7440 u46 46) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5146 u96 96) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6302,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2820 63),Z6972,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3765,(R Z7539 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4704 u124 124),(R Z7656 u46 46),(R u65 Z30 65)⟩,⟨(R Z965 u81 81),(R Z5518 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6540,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u127 Z3152 127),Z7112,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z247,Z4888,(R Z7757 u118 118),Z247⟩,⟨Z1259,(R Z5826 u124 124),Z1259,Z1259⟩,⟨Z2230,Z6764,Z2230,Z2230⟩,⟨Z3341,(R Z7340 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z450 65),(R Z5029 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6100,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2541,(R Z6860 u116 116),Z2541,Z2541⟩,⟨Z3598,(R Z7472 u118 118),Z3598,Z3598⟩⟩,⟨⟨Z708,Z5221,Z708,Z708⟩,⟨(R u100 Z1797 100),(R (R Z6360 u88 88) u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2875,(R Z6997 u46 46),Z2875,Z2875⟩,⟨Z3823,(R (R Z7563 u46 46) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4757 u96 96),(R (R Z7682 u46 46) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z998 82),(R Z5569 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2112,(R Z6590 u116 116),Z2112,Z2112⟩,⟨(R Z3203 u46 46),Z7131,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4919 u76 76) u124 124),(R Z7801 u118 118),(R u79 Z328 79)⟩,⟨Z1298,Z5918,Z1298,Z1298⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6786,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3412,(R Z7375 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z503,(R Z5055 u76 76),Z503,Z503⟩,⟨(R Z1495 u94 94),(R Z6156 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2610 49),Z6893,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3647,(R Z7502 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z742 79),(R Z5265 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6400 u88 88),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),(R Z7024 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3875,Z7588,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4801,(R Z7705 u94 94),(R u65 Z129 65)⟩,⟨Z1069,(R Z5650 u124 124),Z1069,Z1069⟩,⟨(R u44 Z2139 44),(R Z6660 u46 46),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3251 127),(R Z7159 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z370,(R Z4958 u76 76),(R (R Z7837 u46 46) u116 116),Z370⟩,⟨Z1371,Z5996,Z1371,Z1371⟩,⟨Z2345,Z6810,Z2345,Z2345⟩,⟨Z3467,(R (R Z7408 u88 88) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u44 Z575 44),(R Z5102 u90 90),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6254,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6947 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3706,(R (R (R Z7520 u88 88) u94 94) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z759 15),(R Z5428 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1930 38),Z6448,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2987,(R Z7071 u94 94),Z2987,Z2987⟩,⟨(R Z4092 u76 76),(R Z7608 u46 46),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4524 u96 96),(R (R Z7640 u94 94) u116 116),(R u1 Z8 1)⟩,⟨Z935,Z5496,Z935,Z935⟩,⟨Z2024,(R Z6510 u94 94),Z2024,Z2024⟩,⟨(R u127 Z3061 127),Z7097,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4852 u96 96),Z7740,(R u1 Z201 1)⟩,⟨Z1189,(R Z5740 u96 96),Z1189,Z1189⟩,⟨(R Z2184 u108 108),Z6723,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3273 63),(R (R Z7316 u46 46) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4995 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z6060 u94 94),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6833 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,Z7446,Z3564,Z3564⟩⟩,⟨⟨Z671,Z5175,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6318,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),Z6976,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,(R Z7545 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4737 u76 76) u90 90),(R Z7663 u46 46),(R u1 Z37 1)⟩,⟨Z970,(R Z5525 u90 90),Z970,Z970⟩,⟨(R u100 Z2063 100),(R Z6557 u116 116),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3163 127),Z7117,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4896 u124 124),(R Z7765 u46 46),(R u86 Z276 86)⟩,⟨Z1277,(R Z5841 u124 124),Z1277,Z1277⟩,⟨(R Z2240 u108 108),Z6769,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3355,(R (R Z7349 u46 46) u94 94),Z3355,Z3355⟩⟩,⟨⟨Z460,(R Z5035 u76 76),Z460,Z460⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6114 u88 88),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2546 49),(R Z6866 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3616,(R (R Z7486 u116 116) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R Z718 u94 94),(R Z5228 u90 90),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1801 100),(R Z6372 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2884,(R Z7006 u116 116),Z2884,Z2884⟩,⟨Z3831,(R Z7567 u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4766 u124 124),(R Z7686 u116 116),(R u1 Z89 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5575 u90 90) u124 124),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2119,Z6600,Z2119,Z2119⟩,⟨(R (R Z3225 u94 94) u118 118),Z7136,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4925 u76 76),(R (R Z7812 u46 46) u116 116),(R u79 Z340 79)⟩,⟨Z1307,Z5960,Z1307,Z1307⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6795 u88 88) u94 94),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3420,Z7382,Z3420,Z3420⟩⟩,⟨⟨(R Z510 u90 90),Z5061,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1501,(R Z6164 u118 118),Z1501,Z1501⟩,⟨(R u113 Z2635 113),(R Z6918 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3666,(R Z7506 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z746 79),Z5295,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R Z6408 u94 94),Z1885,Z1885⟩,⟨(R u113 Z2952 113),(R (R Z7034 u116 116) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3881,(R Z7593 u46 46),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z158,Z4810,(R Z7711 u94 94),Z158⟩,⟨Z1129,(R Z5658 u96 96),Z1129,Z1129⟩,⟨Z2146,Z6672,Z2146,Z2146⟩,⟨(R u127 Z3255 127),(R (R Z7167 u46 46) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z378,(R (R Z4964 u76 76) u124 124),(R (R (R Z7849 u46 46) u116 116) u118 118),Z378⟩,⟨Z1381,(R Z6016 u46 46),Z1381,Z1381⟩,⟨Z2384,(R Z6815 u116 116),Z2384,Z2384⟩,⟨Z3505,Z7414,Z3505,Z3505⟩⟩,⟨⟨(R u44 Z585 44),(R Z5109 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6268,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6951 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3733,(R Z7524 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z763 15),Z5440,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1937 38),Z6460,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2991,(R Z7080 u118 118),Z2991,Z2991⟩,⟨(R Z4104 u76 76),(R Z7614 u46 46),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4544 u96 96),Z7644,(R u1 Z18 1)⟩,⟨Z941,(R Z5506 u124 124),Z941,Z941⟩,⟨Z2030,(R (R Z6522 u94 94) u116 116),Z2030,Z2030⟩,⟨Z3086,(R Z7103 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z226 65),(R Z4858 u96 96),(R Z7746 u118 118),(R u65 Z226 65)⟩,⟨Z1199,(R (R Z5745 u96 96) u124 124),Z1199,Z1199⟩,⟨(R Z2188 u108 108),Z6732,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,Z7322,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z426 1),(R Z5001 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1408,Z6070,Z1408,Z1408⟩,⟨(R u113 Z2528 113),(R Z6838 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3575,Z7461,Z3575,Z3575⟩⟩,⟨⟨(R Z693 u46 46),Z5191,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u100 Z1753 100),(R Z6338 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u127 Z2849 127),Z6981,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3795,(R (R Z7550 u88 88) u118 118),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4744 u76 76),Z7667,(R u1 Z44 1)⟩,⟨Z978,(R (R Z5534 u90 90) u96 96),Z978,Z978⟩,⟨Z2084,(R Z6564 u118 118),Z2084,Z2084⟩,⟨Z3175,(R Z7121 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z290 86),(R Z4904 u76 76),(R Z7773 u116 116),(R u86 Z290 86)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5852 u124 124),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2246 44),(R Z6776 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3375,Z7355,Z3375,Z3375⟩⟩,⟨⟨Z475,(R (R Z5040 u76 76) u124 124),Z475,Z475⟩,⟨Z1468,(R Z6126 u94 94),Z1468,Z1468⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6878 u46 46) u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3632,(R Z7492 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z722 u94 94),(R Z5236 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1845 100),(R (R Z6386 u46 46) u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7013 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3847,(R Z7575 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4772,(R (R Z7693 u46 46) u94 94),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R Z5585 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2128,(R Z6620 u116 116),Z2128,Z2128⟩,⟨(R u63 Z3232 63),(R Z7148 u46 46),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4931 u76 76),(R Z7817 u118 118),(R u79 Z346 79)⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨Z2328,(R Z6799 u88 88),Z2328,Z2328⟩,⟨Z3454,(R (R Z7395 u116 116) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z531 15),(R Z5071 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,(R Z6238 u88 88),Z1507,Z1507⟩,⟨Z2665,Z6925,Z2665,Z2665⟩,⟨Z3682,(R Z7511 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z750 79),(R Z5301 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),Z6414,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),Z7056,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4044 u124 124),Z7597,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4815 u90 90) u96 96),(R (R Z7716 u94 94) u118 118),(R Z165 u36 36)⟩,⟨Z1153,Z5687,Z1153,Z1153⟩,⟨Z2156,(R Z6698 u46 46),Z2156,Z2156⟩,⟨(R u127 Z3259 127),(R Z7171 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z386,(R (R (R Z4968 u76 76) u90 90) u96 96),Z386,Z386⟩,⟨Z1390,Z6026,Z1390,Z1390⟩,⟨(R (R Z2398 u102 102) u112 112),Z6820,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3521,Z7424,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z622 15),(R Z5127 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1620,(R Z6282 u116 116),Z1620,Z1620⟩,⟨(R Z2750 u118 118),(R (R Z6956 u88 88) u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3756,(R (R Z7529 u88 88) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5452 u124 124),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1977,(R Z6480 u46 46),Z1977,Z1977⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7084 u88 88) u94 94),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨(R Z4209 u96 96),(R Z7619 u46 46),(R Z4209 u96 96),(R Z4209 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4665 u124 124),(R Z7649 u116 116),(R u65 Z23 65)⟩,⟨Z951,(R (R Z5510 u90 90) u96 96),Z951,Z951⟩,⟨(R u48 Z2038 48),(R Z6532 u94 94),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3127 63),Z7108,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4882,(R Z7752 u118 118),(R u65 Z237 65)⟩,⟨(R Z1205 u22 22),(R (R Z5752 u96 96) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2203,Z6741,Z2203,Z2203⟩,⟨Z3324,Z7331,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5007 u76 76) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R Z6090 u116 116),Z1412,Z1412⟩,⟨(R u113 Z2534 113),(R Z6845 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3589,(R Z7466 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z697 u46 46),(R Z5211 u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1787 u36 36),(R Z6350 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2859,(R (R Z6989 u94 94) u116 116),Z2859,Z2859⟩,⟨Z3810,(R (R Z7555 u88 88) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4749 u76 76) u124 124),Z7672,(R u65 Z65 65)⟩,⟨Z988,(R (R (R Z5540 u90 90) u96 96) u124 124),Z988,Z988⟩,⟨Z2105,Z6578,Z2105,Z2105⟩,⟨(R Z3198 u46 46),(R (R Z7126 u94 94) u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4913 u76 76),(R (R Z7794 u116 116) u118 118),(R u15 Z309 15)⟩,⟨Z1291,(R Z5868 u124 124),Z1291,Z1291⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6780,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3392,Z7361,Z3392,Z3392⟩⟩,⟨⟨Z483,(R (R Z5045 u76 76) u124 124),Z483,Z483⟩,⟨Z1490,Z6136,Z1490,Z1490⟩,⟨(R u49 Z2596 49),(R Z6887 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3639,(R (R Z7498 u88 88) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z731 15),(R Z5260 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z6393 u88 88) u118 118),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2912,(R Z7018 u46 46),Z2912,Z2912⟩,⟨Z3866,(R Z7579 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4782 u124 124),(R Z7698 u94 94),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R Z5605 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2134,(R Z6638 u46 46),Z2134,Z2134⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7154 u46 46),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z359,(R Z4936 u76 76),(R (R Z7828 u46 46) u118 118),Z359⟩,⟨Z1366,(R Z5988 u94 94),Z1366,Z1366⟩,⟨Z2339,(R (R Z6804 u88 88) u118 118),Z2339,Z2339⟩,⟨Z3460,(R Z7401 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z556 79),Z5095,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z6246,Z1516,Z1516⟩,⟨(R Z2671 u36 36),Z6936,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3697,(R (R Z7515 u88 88) u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z754 79),(R Z5418 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z6436 u46 46),Z1923,Z1923⟩,⟨Z2978,(R Z7065 u116 116),Z2978,Z2978⟩,⟨(R (R Z4068 u76 76) u90 90),(R Z7602 u116 116),(R (R Z4068 u76 76) u90 90),(R (R Z4068 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4825 u90 90),(R (R (R Z7727 u46 46) u94 94) u116 116),(R u100 Z174 100)⟩,⟨Z1168,(R Z5707 u124 124),Z1168,Z1168⟩,⟨Z2170,(R Z6706 u116 116),Z2170,Z2170⟩,⟨Z3264,(R Z7304 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z397,(R (R Z4976 u76 76) u90 90),Z397,Z397⟩,⟨Z1395,Z6040,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6825 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3542,(R Z7432 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z647 79),Z5137,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1631,Z6290,Z1631,Z1631⟩,⟨(R Z2775 u22 22),Z6961,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3761,(R Z7533 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1998 u47 47),(R Z6488 u118 118),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7088 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,⟨(R Z4364 u124 124),(R (R Z7628 u46 46) u118 118),(R Z4364 u124 124),(R Z4364 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4464 u124 124),(R Z7635 u94 94),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z909 82) 86),Z5491,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2007,(R Z6498 u94 94),Z2007,Z2007⟩,⟨(R u63 Z3037 63),(R Z7094 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z188 u76 76),Z4842,(R (R Z7732 u94 94) u118 118),(R Z188 u76 76)⟩,⟨Z1181,(R Z5735 u96 96),Z1181,Z1181⟩,⟨Z2181,Z6719,Z2181,Z2181⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7311 u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4989 u76 76) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1401,Z6052,Z1401,Z1401⟩,⟨(R u49 Z2515 49),(R Z6830 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3557,(R (R Z7441 u94 94) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z659 79),(R Z5147 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6306 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),Z6973,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3767,(R (R Z7542 u46 46) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4733 u76 76),(R Z7658 u118 118),(R u65 Z32 65)⟩,⟨(R Z966 u81 81),(R (R Z5519 u90 90) u124 124),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2046 38),Z6542,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3153 127),(R Z7114 u46 46),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z249,Z4891,Z7758,Z249⟩,⟨Z1260,(R Z5835 u124 124),Z1260,Z1260⟩,⟨(R Z2236 u108 108),(R Z6765 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3351,(R Z7341 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z452 65),(R Z5030 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z6106,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2542 49),(R Z6861 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3613,Z7473,Z3613,Z3613⟩⟩,⟨⟨Z710,(R Z5222 u90 90),Z710,Z710⟩,⟨(R u100 Z1798 100),(R Z6362 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2878,(R Z6998 u116 116),Z2878,Z2878⟩,⟨Z3826,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4760,(R (R Z7683 u46 46) u118 118),(R u65 Z70 65)⟩,⟨(R u82 Z999 82),(R (R Z5570 u90 90) u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2113,(R Z6592 u116 116),Z2113,Z2113⟩,⟨Z3209,(R Z7133 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z331 79),(R Z4922 u76 76),Z7802,(R u79 Z331 79)⟩,⟨Z1300,Z5954,Z1300,Z1300⟩,⟨Z2295,(R Z6790 u116 116),Z2295,Z2295⟩,⟨Z3413,(R Z7379 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5056 u76 76) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1496 u94 94),(R Z6158 u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2632 113),(R Z6898 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,(R Z7503 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5266 u96 96) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6402,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R Z7025 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3878,Z7589,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4802 u96 96),(R (R Z7708 u46 46) u94 94),(R u65 Z130 65)⟩,⟨(R Z1075 u81 81),(R Z5652 u124 124),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2140 44),(R Z6662 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3252 127),(R Z7160 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z372,(R Z4959 u76 76),(R Z7839 u46 46),Z372⟩,⟨Z1375,Z6000,Z1375,Z1375⟩,⟨Z2347,Z6811,Z2347,Z2347⟩,⟨Z3498,(R (R Z7409 u88 88) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z579,(R Z5103 u90 90),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6256,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6948 u88 88) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3724,(R (R Z7521 u88 88) u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5429 u90 90) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),(R Z6450 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2988,Z7074,Z2988,Z2988⟩,⟨(R Z4093 u76 76),(R Z7609 u116 116),(R Z4093 u76 76),(R Z4093 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4528 u96 96),(R (R Z7641 u94 94) u118 118),(R u1 Z9 1)⟩,⟨Z938,(R Z5497 u124 124),Z938,Z938⟩,⟨Z2027,(R Z6512 u94 94),Z2027,Z2027⟩,⟨(R u127 Z3062 127),Z7098,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4853 u96 96),Z7741,(R u1 Z213 1)⟩,⟨Z1190,(R (R Z5741 u96 96) u124 124),Z1190,Z1190⟩,⟨(R Z2185 u108 108),(R Z6727 u46 46),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7317 u88 88) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4996 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1405,Z6062,Z1405,Z1405⟩,⟨(R u113 Z2525 113),(R (R Z6835 u46 46) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3569,(R Z7450 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z677,(R Z5176 u124 124),Z677,Z677⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R Z6978 u46 46),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3774,(R Z7546 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u76 76),(R Z7664 u116 116),(R u1 Z39 1)⟩,⟨Z975,(R Z5529 u90 90),Z975,Z975⟩,⟨(R u100 Z2075 100),(R Z6558 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3164 127),(R Z7118 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4901 u124 124),(R (R Z7766 u116 116) u118 118),(R u86 Z281 86)⟩,⟨Z1280,(R Z5845 u124 124),Z1280,Z1280⟩,⟨Z2241,Z6771,Z2241,Z2241⟩,⟨Z3357,(R (R Z7350 u94 94) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z462,(R Z5036 u76 76),Z462,Z462⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z6118,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2547 49),(R Z6867 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3618,(R Z7489 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z719,(R Z5232 u90 90),Z719,Z719⟩,⟨Z1810,(R Z6374 u88 88),Z1810,Z1810⟩,⟨Z2885,Z7009,Z2885,Z2885⟩,⟨Z3832,Z7568,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4767,(R Z7687 u118 118),(R u1 Z90 1)⟩,⟨Z1023,(R Z5578 u90 90),Z1023,Z1023⟩,⟨Z2121,Z6606,Z2121,Z2121⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7142 u116 116),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4926 u76 76) u96 96),(R (R Z7813 u46 46) u118 118),(R u79 Z341 79)⟩,⟨(R Z1309 u18 18),Z5966,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6796 u88 88),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3434,Z7387,Z3434,Z3434⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5062 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1503,Z6166,Z1503,Z1503⟩,⟨(R u113 Z2636 113),Z6920,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3671,(R (R Z7508 u46 46) u88 88),Z3671,Z3671⟩⟩,⟨⟨(R u79 Z747 79),(R Z5296 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z6409,Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R Z7035 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3883,(R Z7594 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z162,(R Z4811 u124 124),(R Z7712 u94 94),Z162⟩,⟨Z1130,(R Z5660 u96 96),Z1130,Z1130⟩,⟨(R u44 Z2150 44),(R (R Z6690 u46 46) u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3256 127),(R (R Z7168 u46 46) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z379,(R Z4965 u76 76),(R (R Z7850 u46 46) u116 116),Z379⟩,⟨Z1382,(R Z6018 u116 116),Z1382,Z1382⟩,⟨Z2393,Z6817,Z2393,Z2393⟩,⟨Z3510,Z7415,Z3510,Z3510⟩⟩,⟨⟨Z586,(R Z5112 u90 90),Z586,Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6272,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6952 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,(R Z7525 u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z764 15),(R Z5443 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1940 38),Z6464,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2997,Z7081,Z2997,Z2997⟩,⟨(R (R Z4116 u76 76) u124 124),(R Z7615 u116 116),(R (R Z4116 u76 76) u124 124),(R (R Z4116 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4548 u96 96) u124 124),Z7645,(R u65 Z19 65)⟩,⟨Z948,Z5507,Z948,Z948⟩,⟨(R u48 (R u38 Z2032 38) 48),(R (R Z6526 u94 94) u118 118),(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u44 Z3087 44),(R Z7104 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4877,Z7747,(R u65 Z227 65)⟩,⟨Z1200,(R Z5746 u96 96),Z1200,Z1200⟩,⟨Z2189,(R Z6734 u88 88),Z2189,Z2189⟩,⟨Z3318,Z7323,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5004 u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6072,Z1409,Z1409⟩,⟨(R u113 Z2530 113),Z6840,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3578,Z7462,Z3578,Z3578⟩⟩,⟨⟨(R Z694 u46 46),(R Z5192 u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1763 u102 102),(R Z6342 u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6982 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3797,(R Z7551 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4745 u76 76),(R Z7669 u46 46),(R u65 Z62 65)⟩,⟨Z979,(R (R Z5535 u90 90) u96 96),Z979,Z979⟩,⟨Z2086,Z6566,Z2086,Z2086⟩,⟨Z3177,(R Z7122 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z295 u102 102),(R Z4906 u76 76),(R Z7779 u116 116),(R Z295 u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5855 u124 124),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z6777 u118 118),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3376,Z7356,Z3376,Z3376⟩⟩,⟨⟨Z478,(R Z5041 u76 76),Z478,Z478⟩,⟨Z1469,(R Z6128 u94 94),Z1469,Z1469⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6879 u46 46) u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3633,(R Z7494 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z723 u94 94),(R Z5245 u124 124),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1848 100),(R (R Z6388 u46 46) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7014 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3848,(R Z7576 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4773 u96 96),(R (R Z7694 u94 94) u116 116),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),(R (R Z5586 u90 90) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2130,(R Z6622 u118 118),Z2130,Z2130⟩,⟨(R u63 Z3234 63),(R Z7149 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z349,(R Z4932 u76 76),(R Z7820 u116 116),Z349⟩,⟨Z1343,Z5980,Z1343,Z1343⟩,⟨Z2329,(R Z6800 u88 88),Z2329,Z2329⟩,⟨Z3455,(R Z7396 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z550 79),Z5072,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z6240 u88 88),Z1510,Z1510⟩,⟨(R Z2668 u36 36),(R Z6929 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3684,(R (R Z7512 u88 88) u94 94),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z751 79),(R Z5310 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),Z6416,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2961,(R Z7057 u94 94),Z2961,Z2961⟩,⟨(R Z4052 u76 76),Z7598,(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4819 u90 90),(R Z7717 u94 94),(R Z166 u36 36)⟩,⟨Z1154,(R Z5691 u124 124),Z1154,Z1154⟩,⟨Z2167,(R Z6700 u46 46),Z2167,Z2167⟩,⟨(R u127 Z3260 127),(R Z7172 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z390,(R (R Z4971 u76 76) u90 90),Z390,Z390⟩,⟨Z1392,Z6028,Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u112 112),Z6821,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3524,Z7426,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z634 15),Z5131,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1621,(R Z6284 u116 116),Z1621,Z1621⟩,⟨Z2755,(R (R Z6957 u88 88) u118 118),Z2755,Z2755⟩,⟨Z3758,(R Z7530 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5456 u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1978,(R Z6482 u116 116),Z1978,Z1978⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7085 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,⟨(R Z4211 u96 96),(R Z7620 u116 116),(R Z4211 u96 96),(R Z4211 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4668 u124 124),(R Z7650 u118 118),(R u65 Z24 65)⟩,⟨Z952,(R Z5514 u90 90),Z952,Z952⟩,⟨(R u48 Z2039 48),Z6534,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z3128 63),Z7109,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4883,Z7753,(R u65 Z238 65)⟩,⟨(R Z1208 u22 22),Z5820,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2204,(R Z6745 u116 116),Z2204,Z2204⟩,⟨Z3325,Z7333,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5009 u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z6092 u116 116),Z1413,Z1413⟩,⟨(R u113 Z2535 113),(R Z6846 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3591,Z7467,Z3591,Z3591⟩⟩,⟨⟨Z702,Z5215,Z702,Z702⟩,⟨(R Z1788 u36 36),(R Z6352 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2860,(R (R Z6990 u94 94) u118 118),Z2860,Z2860⟩,⟨Z3811,(R Z7556 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4750 u76 76),(R Z7675 u116 116),(R u65 Z66 65)⟩,⟨Z989,(R (R Z5541 u90 90) u96 96),Z989,Z989⟩,⟨Z2107,Z6580,Z2107,Z2107⟩,⟨(R Z3200 u46 46),(R Z7127 u94 94),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4914 u76 76),(R Z7795 u116 116),(R u15 Z315 15)⟩,⟨Z1292,(R Z5872 u124 124),Z1292,Z1292⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6781,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3395,Z7369,Z3395,Z3395⟩⟩,⟨⟨Z484,(R Z5046 u76 76),Z484,Z484⟩,⟨Z1491,Z6140,Z1491,Z1491⟩,⟨(R u49 Z2597 49),Z6889,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,(R (R Z7499 u88 88) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z732 15),(R Z5261 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z6394 u88 88) u118 118),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u49 Z2920 49),(R Z7019 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3868,(R (R Z7584 u46 46) u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4783,(R (R Z7701 u46 46) u94 94),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R (R Z5606 u96 96) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,(R Z6640 u46 46),Z2135,Z2135⟩,⟨(R u127 Z3248 127),(R Z7155 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z365,(R (R Z4952 u76 76) u90 90),(R (R Z7830 u116 116) u118 118),Z365⟩,⟨Z1367,Z5990,Z1367,Z1367⟩,⟨Z2342,(R Z6805 u88 88),Z2342,Z2342⟩,⟨Z3463,(R Z7402 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z557 79),Z5099,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z6248,Z1519,Z1519⟩,⟨(R Z2672 u36 36),Z6939,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3699,(R (R Z7516 u88 88) u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z755 79),(R Z5419 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1925 38),(R Z6438 u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2981,(R Z7066 u118 118),Z2981,Z2981⟩,⟨(R Z4072 u76 76),Z7604,(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4827 u96 96),(R (R (R Z7728 u46 46) u94 94) u118 118),(R u100 Z177 100)⟩,⟨(R Z1176 u88 88),(R Z5729 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2171,(R Z6710 u118 118),Z2171,Z2171⟩,⟨(R u63 Z3265 63),(R Z7307 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4977 u76 76) u90 90) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1397,Z6042,Z1397,Z1397⟩,⟨(R u48 (R (R Z2478 u46 46) u47 47) 48),(R Z6826 u116 116),(R u48 (R (R Z2478 u46 46) u47 47) 48),(R u48 (R (R Z2478 u46 46) u47 47) 48)⟩,⟨Z3546,(R Z7434 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z648 79),(R Z5141 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6292,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R Z6969 u118 118),Z2806,Z2806⟩,⟨Z3762,(R (R Z7535 u46 46) u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5462 u96 96) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u47 47),Z6490,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3018,(R Z7089 u88 88),Z3018,Z3018⟩,⟨(R (R Z4380 u90 90) u96 96),(R Z7629 u46 46),(R (R Z4380 u90 90) u96 96),(R (R Z4380 u90 90) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4472 u96 96),(R Z7636 u94 94),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5492 u124 124),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2009,(R Z6500 u94 94),Z2009,Z2009⟩,⟨(R u127 Z3056 127),Z7095,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z194,Z4846,(R Z7738 u116 116),Z194⟩,⟨Z1187,(R (R Z5736 u96 96) u124 124),Z1187,Z1187⟩,⟨Z2182,(R Z6720 u94 94),Z2182,Z2182⟩,⟨(R u63 Z3271 63),(R Z7313 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4991 u76 76) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1402,Z6054,Z1402,Z1402⟩,⟨(R u49 Z2518 49),(R Z6831 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3560,(R (R Z7442 u94 94) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z660 79),Z5166,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6308 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),Z6974,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3769,(R (R Z7543 u88 88) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4734 u76 76),Z7659,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z967 u81 81),(R Z5520 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u48 Z2050 48),Z6548,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3154 127),(R Z7115 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4892 u124 124),(R (R Z7763 u46 46) u116 116),(R u38 Z262 38)⟩,⟨Z1273,Z5836,Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z6767,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3352,(R Z7343 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z455,(R Z5033 u76 76),Z455,Z455⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6108,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2543 49),Z6863,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3614,(R Z7476 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z712,(R Z5223 u90 90),Z712,Z712⟩,⟨(R u100 Z1799 100),(R Z6364 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2882,(R Z6999 u118 118),Z2882,Z2882⟩,⟨Z3829,(R (R Z7565 u88 88) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4761,(R Z7684 u46 46),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1004,(R Z5571 u90 90),Z1004,Z1004⟩,⟨Z2115,(R Z6596 u118 118),Z2115,Z2115⟩,⟨Z3215,(R Z7134 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4923 u76 76) u90 90),(R Z7805 u116 116),(R u79 Z334 79)⟩,⟨Z1301,Z5956,Z1301,Z1301⟩,⟨Z2312,(R Z6793 u88 88),Z2312,Z2312⟩,⟨Z3417,(R Z7380 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5058,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),(R Z6160 u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6899 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3651,(R Z7504 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z744 79),(R Z5267 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1873 38),Z6404,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2946 113),(R (R Z7031 u46 46) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3879,Z7590,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z139,Z4806,(R (R Z7709 u94 94) u116 116),Z139⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5655 u96 96),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2144,(R Z6664 u116 116),Z2144,Z2144⟩,⟨(R u127 Z3253 127),(R Z7161 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z375,(R Z4960 u76 76),(R (R Z7840 u116 116) u118 118),Z375⟩,⟨Z1376,Z6006,Z1376,Z1376⟩,⟨Z2380,Z6812,Z2380,Z2380⟩,⟨Z3500,(R Z7410 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5104 u90 90) u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6260,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6949 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3729,(R Z7522 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z761 15),(R Z5430 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1934 38),(R Z6452 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2989,Z7075,Z2989,Z2989⟩,⟨(R Z4096 u76 76),Z7611,(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4532 u96 96),(R Z7642 u94 94),(R u1 Z12 1)⟩,⟨Z939,Z5500,Z939,Z939⟩,⟨Z2028,(R (R Z6518 u46 46) u94 94),Z2028,Z2028⟩,⟨(R u127 Z3063 127),Z7100,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4856 u96 96),(R Z7744 u46 46),(R u65 Z221 65)⟩,⟨Z1191,(R Z5742 u96 96),Z1191,Z1191⟩,⟨(R Z2186 u108 108),(R Z6728 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3292 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4999 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,Z6064,Z1406,Z1406⟩,⟨(R u113 Z2526 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3572,(R Z7451 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z688,Z5177,Z688,Z688⟩,⟨(R Z1736 u36 36),(R Z6334 u46 46),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6979 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3793,(R (R Z7548 u46 46) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4740 u76 76) u96 96),(R Z7665 u118 118),(R u1 Z40 1)⟩,⟨Z976,(R (R Z5530 u90 90) u124 124),Z976,Z976⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6560 u116 116),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3165 127),(R Z7119 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4902,(R Z7767 u116 116),(R u86 Z285 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5850 u124 124),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6773,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3359,(R (R Z7351 u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z471,(R Z5037 u76 76),Z471,Z471⟩,⟨Z1447,Z6120,Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z6868,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3619,(R (R Z7490 u88 88) u94 94),Z3619,Z3619⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5233 u90 90) u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1811,(R Z6378 u88 88),Z1811,Z1811⟩,⟨(R (R Z2906 u116 116) u118 118),Z7010,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3842,Z7569,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4769,(R Z7689 u94 94),(R u1 Z91 1)⟩,⟨Z1037,(R (R Z5579 u90 90) u124 124),Z1037,Z1037⟩,⟨Z2122,(R Z6616 u46 46),Z2122,Z2122⟩,⟨(R (R Z3228 u94 94) u118 118),Z7144,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4929 u76 76),(R (R Z7815 u116 116) u118 118),(R u79 Z343 79)⟩,⟨(R Z1310 u18 18),Z5968,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2321 u47 47),(R Z6797 u88 88),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3451,(R (R Z7392 u46 46) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨Z1504,Z6168,Z1504,Z1504⟩,⟨(R Z2645 u116 116),Z6922,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3675,(R (R Z7509 u88 88) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z748 79),Z5297,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z6410,Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R Z7036 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3885,(R Z7595 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4812,(R (R Z7714 u46 46) u94 94),(R Z163 u36 36)⟩,⟨Z1141,(R (R Z5661 u96 96) u124 124),Z1141,Z1141⟩,⟨(R u44 Z2151 44),(R (R Z6692 u46 46) u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3257 127),(R Z7169 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z380,(R (R Z4966 u76 76) u90 90),(R (R Z7851 u46 46) u118 118),Z380⟩,⟨Z1388,(R Z6020 u116 116),Z1388,Z1388⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6818 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3517,Z7416,Z3517,Z3517⟩⟩,⟨⟨Z618,(R (R Z5113 u90 90) u124 124),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6278 u46 46),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6953 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3738,(R (R Z7527 u46 46) u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5447,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u38 Z1943 38),Z6470,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3008,(R Z7082 u88 88),Z3008,Z3008⟩,⟨(R Z4120 u76 76),(R Z7616 u118 118),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4552 u96 96),Z7646,(R u65 Z20 65)⟩,⟨Z949,(R Z5508 u124 124),Z949,Z949⟩,⟨(R u38 Z2033 38),(R (R Z6528 u94 94) u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u44 Z3091 44),Z7106,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4880,(R Z7750 u46 46),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z5750 u96 96) u124 124),Z1201,Z1201⟩,⟨(R u44 Z2191 44),Z6736,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3319,Z7325,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5005 u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,Z6080,Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6841,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3579,(R Z7464 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R Z695 u46 46),(R Z5208 u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1765,Z6346,Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R Z6984 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R (R Z7553 u46 46) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4746 u76 76),(R Z7670 u116 116),(R u65 Z63 65)⟩,⟨Z980,(R (R Z5537 u90 90) u96 96),Z980,Z980⟩,⟨Z2095,Z6568,Z2095,Z2095⟩,⟨Z3182,(R (R Z7124 u46 46) u94 94),Z3182,Z3182⟩⟩,⟨⟨Z300,(R (R Z4907 u76 76) u90 90),(R Z7784 u116 116),Z300⟩,⟨(R Z1287 u81 81),(R Z5860 u124 124),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6778,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3378,(R Z7359 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z481,(R Z5042 u76 76),Z481,Z481⟩,⟨Z1470,Z6132,Z1470,Z1470⟩,⟨Z2594,(R (R Z6881 u116 116) u118 118),Z2594,Z2594⟩,⟨Z3635,(R Z7495 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z726 15),(R Z5247 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1851 100),(R (R Z6390 u88 88) u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7015,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3854,Z7577,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4777,(R (R Z7695 u94 94) u118 118),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),(R Z5587 u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2131,(R Z6624 u118 118),Z2131,Z2131⟩,⟨(R u63 Z3237 63),(R Z7150 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z353,(R Z4934 u76 76),(R Z7821 u118 118),Z353⟩,⟨Z1363,Z5982,Z1363,Z1363⟩,⟨Z2330,(R (R Z6802 u46 46) u88 88),Z2330,Z2330⟩,⟨Z3456,(R Z7397 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z551 79),(R Z5088 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z6242,Z1512,Z1512⟩,⟨Z2669,(R Z6930 u118 118),Z2669,Z2669⟩,⟨Z3686,(R (R Z7513 u88 88) u94 94),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z752 79),Z5311,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),Z6428,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2965,Z7058,Z2965,Z2965⟩,⟨(R Z4056 u76 76),Z7599,(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4823 u90 90),(R (R Z7719 u46 46) u94 94),(R Z167 u36 36)⟩,⟨Z1155,Z5692,Z1155,Z1155⟩,⟨Z2168,(R (R Z6702 u116 116) u118 118),Z2168,Z2168⟩,⟨(R u127 Z3261 127),(R Z7293 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z392,(R (R Z4972 u76 76) u90 90),Z392,Z392⟩,⟨Z1393,Z6032,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6822,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3525,Z7427,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z645 79),Z5135,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z6286 u118 118),Z1629,Z1629⟩,⟨(R u38 Z2767 38),(R Z6958 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3759,(R Z7531 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z786 79),(R Z5457 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1989,(R Z6484 u116 116),Z1989,Z1989⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7086 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,⟨(R Z4212 u96 96),Z7622,(R Z4212 u96 96),(R Z4212 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4685 u124 124),Z7651,(R u65 Z25 65)⟩,⟨Z960,(R Z5515 u90 90),Z960,Z960⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,⟨(R u63 Z3140 63),Z7110,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4886,(R Z7755 u46 46),(R u65 Z239 65)⟩,⟨Z1235,(R Z5821 u124 124),Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R Z6746 u118 118),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3327,Z7334,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z6094 u118 118),Z1414,Z1414⟩,⟨(R u113 Z2537 113),(R Z6853 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,(R Z7470 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z704,Z5219,Z704,Z704⟩,⟨(R Z1789 u36 36),(R Z6354 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2871,Z6993,Z2871,Z2871⟩,⟨Z3813,(R (R (R Z7561 u46 46) u88 88) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4753,(R Z7676 u118 118),(R u82 (R u65 Z67 65) 82)⟩,⟨Z990,(R Z5563 u90 90),Z990,Z990⟩,⟨Z2108,(R Z6586 u46 46),Z2108,Z2108⟩,⟨(R Z3201 u46 46),Z7129,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4915 u76 76),(R Z7799 u46 46),(R u15 Z318 15)⟩,⟨Z1294,Z5878,Z1294,Z1294⟩,⟨(R u44 Z2258 44),(R Z6782 u94 94),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3397,Z7370,Z3397,Z3397⟩⟩,⟨⟨Z485,(R (R Z5049 u76 76) u124 124),Z485,Z485⟩,⟨Z1492,Z6146,Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R Z6890 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,(R Z7500 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z733 15),(R Z5262 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z6396 u88 88) u118 118),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),(R Z7020 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3873,(R (R Z7585 u94 94) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4799 u90 90),(R (R Z7702 u94 94) u116 116),(R u65 Z127 65)⟩,⟨(R u86 Z1059 86),(R Z5607 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2136,(R Z6644 u116 116),Z2136,Z2136⟩,⟨(R u127 Z3249 127),(R Z7156 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z366,(R Z4954 u76 76),(R Z7831 u116 116),Z366⟩,⟨Z1369,Z5992,Z1369,Z1369⟩,⟨Z2343,Z6808,Z2343,Z2343⟩,⟨Z3464,(R Z7403 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u44 Z569 44),(R Z5100 u124 124),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1522 u22 22),(R Z6250 u94 94),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2673 u36 36),(R Z6944 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3703,(R (R (R Z7518 u46 46) u88 88) u94 94),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5420 u90 90) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1927 38),(R Z6442 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2984,Z7067,Z2984,Z2984⟩,⟨(R Z4076 u76 76),Z7605,(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨Z179,Z4831,(R (R Z7729 u46 46) u94 94),Z179⟩,⟨(R Z1177 u88 88),(R (R Z5730 u96 96) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2172,(R Z6712 u118 118),Z2172,Z2172⟩,⟨(R u63 Z3266 63),(R Z7308 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z401,(R (R Z4978 u76 76) u90 90),Z401,Z401⟩,⟨Z1398,Z6044,Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R Z6827 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3547,(R Z7436 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z656 79),(R Z5142 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6294 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),Z6970,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,(R (R Z7537 u88 88) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u47 47),Z6492,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z3024 63),(R (R Z7091 u46 46) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4416 u90 90) u124 124),(R Z7631 u116 116),(R (R Z4416 u90 90) u124 124),(R (R Z4416 u90 90) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4508 u124 124),(R (R Z7639 u46 46) u94 94),(R u1 Z6 1)⟩,⟨Z917,Z5493,Z917,Z917⟩,⟨Z2010,(R Z6504 u94 94),Z2010,Z2010⟩,⟨(R u127 Z3057 127),(R Z7096 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4848,(R Z7739 u118 118),(R u1 Z200 1)⟩,⟨Z1188,(R Z5737 u96 96),Z1188,Z1188⟩,⟨(R Z2183 u108 108),Z6721,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7314 u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z406,(R Z4994 u76 76),Z406,Z406⟩,⟨Z1403,Z6056,Z1403,Z1403⟩,⟨(R u49 Z2522 49),(R Z6832 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3563,Z7445,Z3563,Z3563⟩⟩,⟨⟨Z669,Z5169,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6310,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),Z6975,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3771,(R (R Z7544 u88 88) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4736 u76 76),Z7660,(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R (R Z5521 u90 90) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u100 Z2062 100),(R Z6556 u46 46),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3162 127),(R Z7116 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4895,(R (R Z7764 u46 46) u118 118),(R Z268 u22 22)⟩,⟨Z1274,(R Z5837 u124 124),Z1274,Z1274⟩,⟨(R Z2238 u108 108),(R Z6768 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3353,(R Z7346 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R Z5034 u76 76) u124 124),Z459,Z459⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6110,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2544 49),(R Z6865 u46 46),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3615,(R (R Z7484 u46 46) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z715,(R (R Z5224 u90 90) u96 96),Z715,Z715⟩,⟨(R u100 Z1800 100),(R Z6368 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2883,Z7000,Z2883,Z2883⟩,⟨Z3830,(R (R Z7566 u88 88) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,Z4765,(R (R Z7685 u116 116) u118 118),Z88⟩,⟨(R u82 Z1010 82),(R Z5574 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2116,Z6598,Z2116,Z2116⟩,⟨(R Z3224 u118 118),(R Z7135 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4924 u76 76),(R Z7806 u118 118),(R u79 Z335 79)⟩,⟨Z1304,Z5958,Z1304,Z1304⟩,⟨Z2313,(R Z6794 u88 88),Z2313,Z2313⟩,⟨Z3418,(R Z7381 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5059 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1499,(R Z6162 u118 118),Z1499,Z1499⟩,⟨(R u113 Z2634 113),Z6900,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3661,(R Z7505 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z745 79),(R Z5290 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1875 38),(R Z6406 u94 94),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2947 113),(R (R Z7032 u46 46) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3880,Z7591,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,Z4807,(R (R Z7710 u94 94) u118 118),Z141⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R Z5656 u96 96),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨Z2145,Z6670,Z2145,Z2145⟩,⟨(R u127 Z3254 127),Z7162,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z377,(R Z4963 u76 76),(R Z7841 u116 116),Z377⟩,⟨Z1377,(R Z6014 u46 46),Z1377,Z1377⟩,⟨Z2381,(R Z6814 u46 46),Z2381,Z2381⟩,⟨Z3501,Z7413,Z3501,Z3501⟩⟩,⟨⟨(R u44 Z581 44),(R Z5108 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6264,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6950 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3730,(R Z7523 u88 88),Z3730,Z3730⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5432 u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u38 Z1936 38),Z6458,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2990,(R Z7079 u116 116),Z2990,Z2990⟩,⟨(R Z4100 u76 76),Z7612,(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4536 u96 96),Z7643,(R u1 Z15 1)⟩,⟨Z940,(R Z5501 u124 124),Z940,Z940⟩,⟨Z2029,(R (R Z6520 u46 46) u94 94),Z2029,Z2029⟩,⟨(R u44 Z3085 44),Z7101,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4857 u96 96) u124 124),(R Z7745 u116 116),(R u65 Z225 65)⟩,⟨Z1192,(R Z5744 u96 96),Z1192,Z1192⟩,⟨Z2187,(R Z6729 u118 118),Z2187,Z2187⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7319 u88 88),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5000 u76 76) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,Z6068,Z1407,Z1407⟩,⟨(R u113 Z2527 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3574,Z7453,Z3574,Z3574⟩⟩,⟨⟨Z692,(R Z5190 u124 124),Z692,Z692⟩,⟨(R u100 Z1752 100),(R Z6336 u46 46),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u127 Z2847 127),(R Z6980 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3794,(R (R Z7549 u88 88) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4743 u76 76),Z7666,(R u1 Z42 1)⟩,⟨Z977,(R Z5531 u90 90),Z977,Z977⟩,⟨Z2083,(R Z6562 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R Z7120 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4903 u124 124),(R Z7768 u118 118),(R u86 Z287 86)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5851,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2245 44),(R Z6775 u46 46),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3372,Z7354,Z3372,Z3372⟩⟩,⟨⟨Z472,(R Z5039 u76 76),Z472,Z472⟩,⟨Z1452,Z6122,Z1452,Z1452⟩,⟨(R u113 Z2575 113),(R Z6871 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,(R Z7491 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z721 u94 94),(R Z5234 u90 90),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1817,(R Z6380 u88 88),Z1817,Z1817⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7012 u46 46),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3843,Z7571,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4770 u90 90),(R Z7690 u94 94),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R (R Z5584 u90 90) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,(R Z6618 u116 116),Z2125,Z2125⟩,⟨(R (R Z3229 u94 94) u118 118),Z7145,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4930 u76 76),(R Z7816 u116 116),(R u79 Z344 79)⟩,⟨Z1311,(R Z5976 u88 88),Z1311,Z1311⟩,⟨Z2326,(R Z6798 u88 88),Z2326,Z2326⟩,⟨Z3452,(R (R Z7393 u46 46) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z524 15),Z5070,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1506,Z6236,Z1506,Z1506⟩,⟨Z2656,Z6923,Z2656,Z2656⟩,⟨Z3680,(R (R Z7510 u88 88) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z749 79),Z5300,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,Z6412,Z1917,Z1917⟩,⟨(R u113 Z2956 113),(R Z7054 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4008 u96 96),Z7596,(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4814 u90 90),(R (R Z7715 u94 94) u116 116),(R Z164 u36 36)⟩,⟨Z1150,(R Z5662 u96 96),Z1150,Z1150⟩,⟨(R u44 Z2152 44),(R (R Z6696 u46 46) u118 118),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3258 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z383,(R (R Z4967 u76 76) u90 90),(R (R Z7852 u116 116) u118 118),Z383⟩,⟨Z1389,(R Z6022 u118 118),Z1389,Z1389⟩,⟨(R (R Z2396 u102 102) u112 112),Z6819,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3519,Z7422,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z621 15),(R Z5114 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1617,(R Z6280 u46 46),Z1617,Z1617⟩,⟨(R u113 Z2745 113),(R (R Z6955 u46 46) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3739,(R (R Z7528 u88 88) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z766 15),Z5451,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6478 u46 46),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R Z3012 u124 124),(R Z7083 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨(R Z4148 u96 96),Z7617,(R Z4148 u96 96),(R Z4148 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4644 u124 124),(R Z7648 u46 46),(R u65 Z21 65)⟩,⟨Z950,(R Z5509 u90 90),Z950,Z950⟩,⟨(R u38 Z2034 38),(R Z6530 u94 94),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3124,(R Z7107 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z233 65),(R Z4881 u124 124),(R Z7751 u116 116),(R u65 Z233 65)⟩,⟨Z1202,(R Z5751 u96 96),Z1202,Z1202⟩,⟨(R u44 Z2193 44),(R Z6737 u94 94),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3320,(R Z7329 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5006 u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z6088 u46 46),Z1411,Z1411⟩,⟨(R u113 Z2532 113),(R Z6844 u46 46),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3585,(R Z7465 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R Z696 u46 46),Z5210,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1786 u36 36),Z6348,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2855,(R Z6985 u94 94),Z2855,Z2855⟩,⟨Z3800,(R (R Z7554 u88 88) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4748 u76 76),(R Z7671 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z987,(R (R Z5539 u90 90) u96 96),Z987,Z987⟩,⟨Z2104,Z6572,Z2104,Z2104⟩,⟨Z3195,(R (R Z7125 u94 94) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4910 u76 76) u96 96),(R (R Z7791 u46 46) u116 116),(R u15 Z308 15)⟩,⟨Z1289,(R Z5862 u124 124),Z1289,Z1289⟩,⟨(R u44 Z2252 44),(R Z6779 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3380,(R Z7360 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z482,(R Z5044 u76 76),Z482,Z482⟩,⟨Z1471,Z6134,Z1471,Z1471⟩,⟨(R u49 Z2595 49),(R Z6882 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3637,(R (R Z7497 u46 46) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z728 15),Z5251,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1857 100),(R (R Z6392 u88 88) u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7016,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3861,(R Z7578 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4781,(R Z7696 u94 94),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),(R Z5601 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2133,Z6628,Z2133,Z2133⟩,⟨(R u63 Z3238 63),Z7151,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z356,(R (R Z4935 u76 76) u124 124),(R (R Z7827 u46 46) u116 116),Z356⟩,⟨Z1364,(R Z5986 u94 94),Z1364,Z1364⟩,⟨Z2338,(R (R Z6803 u88 88) u116 116),Z2338,Z2338⟩,⟨Z3458,(R Z7399 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z555 79),(R Z5091 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,Z6244,Z1513,Z1513⟩,⟨(R Z2670 u36 36),Z6934,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3688,(R (R Z7514 u88 88) u94 94),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z753 79),(R Z5312 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),(R Z6434 u46 46),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2977,Z7061,Z2977,Z2977⟩,⟨(R Z4064 u76 76),(R Z7601 u46 46),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4824 u90 90) u124 124),(R (R Z7720 u94 94) u116 116),Z173⟩,⟨Z1167,Z5706,Z1167,Z1167⟩,⟨Z2169,(R (R Z6704 u116 116) u118 118),Z2169,Z2169⟩,⟨(R u127 Z3263 127),Z7299,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z394,(R (R Z4973 u76 76) u90 90),Z394,Z394⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6823,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3536,(R Z7431 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z646 79),(R Z5136 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1630,(R Z6288 u118 118),Z1630,Z1630⟩,⟨(R u38 Z2770 38),Z6959,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3760,(R Z7532 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5458 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1990,(R Z6486 u118 118),Z1990,Z1990⟩,⟨(R Z3016 u90 90),(R Z7087 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z4248 u124 124),(R (R Z7627 u46 46) u116 116),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4688 u124 124),Z7653,(R u65 Z28 65)⟩,⟨(R Z964 u81 81),(R Z5516 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z6538,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u127 Z3151 127),Z7111,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z244,(R Z4887 u124 124),(R Z7756 u116 116),Z244⟩,⟨Z1236,Z5825,Z1236,Z1236⟩,⟨Z2229,Z6747,Z2229,Z2229⟩,⟨Z3335,Z7336,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5011 u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1418,(R Z6096 u118 118),Z1418,Z1418⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6856,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3596,(R Z7471 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z706,(R Z5220 u124 124),Z706,Z706⟩,⟨(R u100 Z1796 100),(R (R Z6358 u88 88) u94 94),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2872,Z6994,Z2872,Z2872⟩,⟨Z3814,(R (R (R Z7562 u46 46) u88 88) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4754 u90 90),Z7677,(R u65 Z68 65)⟩,⟨(R Z994 u18 18),(R (R Z5564 u90 90) u124 124),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2110,(R Z6588 u46 46),Z2110,Z2110⟩,⟨(R Z3202 u46 46),Z7130,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4918 u76 76),(R Z7800 u116 116),(R u15 Z320 15)⟩,⟨Z1295,Z5890,Z1295,Z1295⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6785,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3399,(R Z7374 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z492,(R (R Z5054 u76 76) u124 124),Z492,Z492⟩,⟨(R Z1494 u94 94),(R Z6154 u46 46),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2609 49),Z6891,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3644,(R (R Z7501 u88 88) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5263 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6398 u88 88),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u49 Z2932 49),Z7021,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3874,(R Z7587 u94 94),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4800,(R (R Z7703 u94 94) u118 118),(R u65 Z128 65)⟩,⟨Z1063,(R Z5636 u124 124),Z1063,Z1063⟩,⟨(R u44 Z2138 44),(R Z6658 u46 46),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3250 127),Z7157,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z369,(R (R Z4955 u76 76) u96 96),(R Z7832 u118 118),Z369⟩,⟨Z1370,Z5994,Z1370,Z1370⟩,⟨Z2344,Z6809,Z2344,Z2344⟩,⟨Z3465,(R (R Z7407 u46 46) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u44 Z574 44),Z5101,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1525 u22 22),(R Z6252 u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2700,(R Z6946 u88 88),Z2700,Z2700⟩,⟨Z3704,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3704,Z3704⟩⟩,⟨⟨Z758,(R Z5424 u90 90),Z758,Z758⟩,⟨(R u38 Z1928 38),Z6446,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2986,Z7070,Z2986,Z2986⟩,⟨(R (R Z4080 u76 76) u96 96),Z7606,(R (R Z4080 u76 76) u96 96),(R (R Z4080 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4835,(R (R (R Z7730 u94 94) u116 116) u118 118),(R u100 Z183 100)⟩,⟨(R Z1179 u88 88),(R Z5731 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2179,Z6715,Z2179,Z2179⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7309 u88 88) u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4980 u76 76) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1399,(R Z6046 u88 88),Z1399,Z1399⟩,⟨(R u49 Z2511 49),Z6828,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3551,(R Z7437 u94 94),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z657 79),(R Z5145 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6298,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6971 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,(R Z7538 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5485,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2004,(R Z6494 u94 94),Z2004,Z2004⟩,⟨(R u63 Z3025 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4419 u90 90),(R Z7632 u118 118),(R Z4419 u90 90),(R Z4419 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31926 ok31926)
