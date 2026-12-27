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
private def s20324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 945860935041040404) (lf 57349) (lf 57349)) (node (lf 92487031301390908245950482) (lf 114359142252564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 13282196226605860028456) (lf 819734305072136208)) (node (node (lf 11476787339) (lf 1004411581708681284) (lf 11476787339) (lf 11476787339)) (node (lf 33539064487979) (lf 101162317971504) (lf 33539064487979) (lf 33539064487979)) (lf 16577650871) (lf 138551350525976)) (node (node (lf 117108525670547) (lf 9002812823478508863496) (lf 117108525670547) (lf 117108525670547)) (node (lf 129207314800843) (lf 909828286778523704) (lf 129207314800843) (lf 129207314800843)) (lf 3162407) (lf 116559507816488)) (node (node (lf 127005338443943) (lf 114358605021196) (lf 127005338443943) (lf 127005338443943)) (lf 12618104419007622332438) (lf 3375473) (lf 116561118429248))) (node (node (node (lf 4630585349) (lf 1004418176765280294) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 9002812839971183280166) (lf 64324987412501) (lf 64324987412501)) (lf 16175194319) (lf 1135039057157292048)) (node (node (lf 3154255887) (lf 122609506795594) (lf 3154255887) (lf 3154255887)) (node (lf 1581247) (lf 909835981346619440) (lf 1581247) (lf 1581247)) (lf 140754468946164) (lf 92369446141992)) (node (node (lf 3825410057) (lf 936856483759947784) (lf 3825410057) (lf 3825410057)) (node (lf 7315431437) (lf 108858899480636) (lf 7315431437) (lf 7315431437)) (lf 3309875) (lf 1135009372356165678)) (node (node (lf 31339370061833) (lf 945832894541742092) (lf 31339370061833) (lf 31339370061833)) (lf 1126021967331803290) (lf 117660831105048) (lf 119861129707606))) (node (node (node (lf 4765048839) (lf 105015708942384) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 891806189405732906) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852679251) (lf 116559507161112)) (node (node (lf 1225005488064806920) (lf 134155384815724) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 614467) (lf 7248609328) (lf 614467) (lf 614467)) (lf 2056383) (lf 16912711732)) (node (node (lf 86321998758028) (lf 666609717644263436) (lf 86321998758028) (lf 86321998758028)) (node (lf 16174948497) (lf 909834884116725828) (lf 16174948497) (lf 16174948497)) (lf 3195205) (lf 837769590141796404)) (node (node (lf 12550758539) (lf 909808493555744788) (lf 12550758539) (lf 12550758539)) (lf 1990887) (lf 79172890460176) (lf 1004413776705437704))) (node (node (node (lf 9740061028098951421958) (lf 105015306715186) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 31339638497305) (lf 945849387484594218) (lf 31339638497305) (lf 31339638497305)) (lf 13724918087124272316468) (lf 117653515960344)) (node (node (lf 5570207763) (lf 747672308961034248) (lf 5570207763) (lf 5570207763)) (node (lf 13893165191) (lf 97863783481394) (lf 13893165191) (lf 13893165191)) (lf 3178761) (lf 7084333443002902364200)) (node (node (lf 10805813393) (lf 114358604922892) (lf 10805813393) (lf 10805813393)) (node (lf 8929206034056162730178) (lf 1098989367538286666) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3211609) (lf 16913219636)) (node (node (lf 1071961176664227982) (lf 828743702544842772) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1892455) (lf 6715398548333900709904) (lf 1004418175020449804)))) (node (node (node (node (lf 155655) (lf 105014500917286) (lf 155655) (lf 155655)) (node (lf 133602945163411) (lf 1098959680724336660) (lf 133602945163411) (lf 133602945163411)) (lf 16040943819) (lf 7896071233846752313360)) (node (node (lf 13624500363) (lf 107764958167108) (lf 13624500363) (lf 13624500363)) (node (lf 855786745484361882) (lf 111055640952880) (lf 855786745484361882) (lf 855786745484361882)) (lf 8121032761) (lf 131955623329816)) (node (node (lf 116558232961156) (lf 7453313342881852227592) (lf 116558232961156) (lf 116558232961156)) (node (lf 981897982089117834) (lf 114361558204472) (lf 981897982089117834) (lf 981897982089117834)) (lf 3162411) (lf 1135039058767904808)) (node (node (lf 127005875364007) (lf 936856484028383244) (lf 127005875364007) (lf 127005875364007)) (lf 1108007568553951382) (lf 3539313) (lf 1135024766727143488))) (node (node (node (lf 9463472261) (lf 1098983323579875366) (lf 9463472261) (lf 9463472261)) (node (lf 64325524299797) (lf 114360349851686) (lf 64325524299797) (lf 64325524299797)) (lf 16040911055) (lf 10469408792)) (node (node (lf 9731956871) (lf 111063493083210) (lf 9731956871) (lf 9731956871)) (node (lf 1581121) (lf 108858899480624) (lf 1581121) (lf 1581121)) (lf 16980590836) (lf 864786796436258862)) (node (node (lf 14698127515) (lf 909801898767892488) (lf 14698127515) (lf 14698127515)) (node (lf 1504262753983447054) (lf 115462680231996) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 3277113) (lf 864786794020339758)) (node (node (lf 12416524455) (lf 1098955282677858316) (lf 12416524455) (lf 12416524455)) (lf 1827023) (lf 117660831383638) (lf 16913219704))) (node (node (node (lf 13355786375) (lf 122609103093808) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558581) (lf 7231952432688632627242) (lf 35737953558581) (lf 35737953558581)) (lf 16846332147) (lf 138549739716632)) (node (node (lf 114908697059465) (lf 7231754255613330292744) (lf 114908697059465) (lf 114908697059465)) (node (lf 1663171) (lf 828760194950823986) (lf 1663171) (lf 1663171)) (lf 1958079) (lf 116561118724160)) (node (node (lf 1319055) (lf 936839991353720844) (lf 1319055) (lf 1319055)) (node (lf 1522263958621798418) (lf 1098992671441977412) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 3342661) (lf 138550679355444)) (node (node (lf 1053944579064422538) (lf 1098959680723877908) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1990851) (lf 864776900026302480) (lf 122604674187272))) (node (node (node (lf 11342520455) (lf 1004411580903374904) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023593) (lf 882803388063301680) (lf 66524816023593) (lf 66524816023593)) (lf 139104664461525) (lf 864791188308672536)) (node (node (lf 12013707411) (lf 765686707470549000) (lf 12013707411) (lf 12013707411)) (node (lf 127007486173319) (lf 909828284765143096) (lf 127007486173319) (lf 127007486173319)) (lf 3293449) (lf 819747494782468136)) (node (node (lf 319523) (lf 1098955282677366796) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 13959528552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3162467) (lf 8855301946572114755638)) (node (node (lf 35737416622097) (lf 114359141892116) (lf 35737416622097) (lf 35737416622097)) (lf 16040911047) (lf 7895990169053459496976) (lf 122604942622732)))) (node (node (node (node (lf 1138821) (lf 860288695038050342) (lf 1138821) (lf 1138821)) (node (lf 133053122240658) (lf 828753594659766310) (lf 133053122240658) (lf 133053122240658)) (lf 15772246187) (lf 963886878154211344)) (node (node (lf 86321394720907) (lf 1099000917779185732) (lf 86321394720907) (lf 86321394720907)) (node (lf 9224227823600260169882) (lf 7248248880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980599003) (lf 1080981565829988376)) (node (node (lf 12282159251) (lf 828737105475076104) (lf 12282159251) (lf 12282159251)) (node (lf 614469) (lf 1098979471933636664) (lf 614469) (lf 614469)) (lf 3326251) (lf 864786790262145070)) (node (node (lf 1035927981128999046) (lf 891789699013197836) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 712729) (lf 3309941) (lf 1135039060378517568))) (node (node (node (lf 1155205) (lf 860288695306485802) (lf 1155205) (lf 1155205)) (node (lf 93696104730989123407757334) (lf 882796793678037030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1974385) (lf 14631010328)) (node (node (lf 13892706443) (lf 14966980716) (lf 13892706443) (lf 13892706443)) (node (lf 1441187619047669808) (lf 111057922768944) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 2105595) (lf 95667981582382)) (node (node (lf 14698111115) (lf 945830695786921992) (lf 14698111115) (lf 14698111115)) (node (lf 114912858267791) (lf 115455700910140) (lf 114912858267791) (lf 114912858267791)) (lf 3350935) (lf 116559910469678)) (node (node (lf 101166412513416) (lf 9002758786880050085908) (lf 101166412513416) (lf 101166412513416)) (lf 942183) (lf 783705503086870544) (lf 860278797419986952))) (node (node (node (lf 13355901063) (lf 14966161456) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558553) (lf 93465736609834) (lf 35737953558553) (lf 35737953558553)) (lf 16577880243) (lf 116559909863448)) (node (node (lf 114909770817673) (lf 666607514862911496) (lf 114909770817673) (lf 114909770817673)) (node (lf 15369674949) (lf 97863514685490) (lf 15369674949) (lf 15369674949)) (lf 17248952513) (lf 131955623690352)) (node (node (lf 1269903) (lf 936842190377009164) (lf 1269903) (lf 1269903)) (node (lf 133605092925651) (lf 1098986069003436100) (lf 133605092925651) (lf 133605092925651)) (lf 3293511) (lf 116561117970484)) (node (node (lf 26941189349415) (lf 936846588960456724) (lf 26941189349415) (lf 26941189349415)) (lf 7852597349) (lf 6420223621556246741008) (lf 105012756086796))) (node (node (node (lf 756683911430455428) (lf 1098983324787834936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106115288719529) (lf 1098976173398310960) (lf 106115288719529) (lf 106115288719529)) (lf 134706416615636) (lf 963872580610506776)) (node (node (lf 12013756563) (lf 74770817613832) (lf 12013756563) (lf 12013756563)) (node (lf 13356277897) (lf 1098979471933276216) (lf 13356277897) (lf 13356277897)) (lf 3375377) (lf 7084369471799921393704)) (node (node (lf 1876137) (lf 7231952416195958210572) (lf 1876137) (lf 1876137)) (node (lf 134704470204565) (lf 134148204101736) (lf 134704470204565) (lf 134704470204565)) (lf 3178857) (lf 138550679896118)) (node (node (lf 62126769446953) (lf 7453367392674450538516) (lf 62126769446953) (lf 62126769446953)) (lf 15503777959) (lf 819734300642934800) (lf 860280997248581652)))) (node (node (node (node (lf 1204363) (lf 882810541465698342) (lf 1204363) (lf 1204363)) (node (lf 31339638579221) (lf 114360349753382) (lf 31339638579221) (lf 31339638579221)) (lf 7584210991) (lf 8855401004873196158992)) (node (node (lf 9731940485) (lf 108864469794886) (lf 9731940485) (lf 9731940485)) (node (lf 532543) (lf 114362363183152) (lf 532543) (lf 532543)) (lf 16846250203) (lf 16913219608)) (node (node (lf 14429905047) (lf 114358336585736) (lf 14429905047) (lf 14429905047)) (node (lf 614413) (lf 107759387836476) (lf 614413) (lf 614413)) (lf 3211569) (lf 8855256906177794457646)) (node (node (lf 26940786663433) (lf 9002920912068589207564) (lf 26940786663433) (lf 26940786663433)) (lf 138003407855819) (lf 3187075) (lf 117661972234326))) (node (node (node (lf 1613957) (lf 105014769811498) (lf 1613957) (lf 1613957)) (node (lf 101717107859607) (lf 1098992669428711462) (lf 101717107859607) (lf 101717107859607)) (lf 17181843694) (lf 783718697226534936)) (node (node (lf 7600842263877932630150) (lf 12818677864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 140750441922720) (lf 13959528496) (lf 140750441922720) (lf 140750441922720)) (lf 2105535) (lf 117658213859380)) (node (node (lf 720662262378037388) (lf 6789068428839538032652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8781650092566125265038) (lf 134148204101692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3506497) (lf 138553096257582)) (node (node (lf 10994736881380117200906) (lf 801722100888240148) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1925349) (lf 116557896417296) (lf 105012487749640))) (node (node (node (lf 22541666230281) (lf 882810542271004722) (lf 22541666230281) (lf 22541666230281)) (node (lf 66524279136281) (lf 7748542331546732412970) (lf 66524279136281) (lf 66524279136281)) (lf 9224480056519836713138) (lf 138550142418968)) (node (node (lf 936836693155233928) (lf 936830095480487944) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12027736546106338197510) (lf 9002893911361545863218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3195139) (lf 131956026343536)) (node (node (lf 1564823) (lf 76969840869388) (lf 1564823) (lf 1564823)) (node (lf 133604958691475) (lf 114362766164042) (lf 133604958691475) (lf 133604958691475)) (lf 3162451) (lf 14228062260)) (node (node (lf 131403384971431) (lf 7305739396888977145876) (lf 131403384971431) (lf 131403384971431)) (lf 7852564549) (lf 8855193839290336739344) (lf 1004410478438940684))) (node (node (node (lf 9597722763) (lf 12818645052) (lf 9597722763) (lf 9597722763)) (node (lf 12416630952) (lf 909828284765110320) (lf 12416630952) (lf 12416630952)) (lf 16577880279) (lf 116561117970456)) (node (node (lf 1220629) (lf 74774038839304) (lf 1220629) (lf 1220629)) (node (lf 13289160840) (lf 882806689014251576) (lf 13289160840) (lf 13289160840)) (lf 3195157) (lf 8855301938875533361192)) (node (node (lf 88859811084653856798556166) (lf 828739304498331660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1098995421161226388) (lf 3309929) (lf 1135039059975864378)) (node (node (lf 11216124826914795094032) (lf 9002902902068126203924) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 13282196226605860044900) (lf 79172890689552) (lf 105013293056020))))) (node (node (node (node (node (lf 155653) (lf 105013293416468) (lf 155653) (lf 155653)) (node (lf 92487031319405306755432466) (lf 114359142285332) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7315742795) (lf 8855274904083629555728)) (node (node (lf 13624270987) (lf 909834889686761540) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665770) (lf 1098979471933243440) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121131113) (lf 963883575726948376)) (node (node (lf 117108525670533) (lf 828737102253850632) (lf 117108525670533) (lf 117108525670533)) (node (lf 129206509461643) (lf 909828287046959160) (lf 129206509461643) (lf 129206509461643)) (lf 3211559) (lf 138552693555240)) (node (node (lf 100616656707719) (lf 76972793757708) (lf 100616656707719) (lf 100616656707719)) (lf 135804116164807) (lf 3457393) (lf 138552693751872))) (node (node (node (lf 1409392645) (lf 105014501376038) (lf 1409392645) (lf 1409392645)) (node (lf 33538930286613) (lf 7231952430489609371686) (lf 33538930286613) (lf 33538930286613)) (lf 16175194287) (lf 138548129759248)) (node (node (lf 5301739535) (lf 1004418179181199434) (lf 5301739535) (lf 5301739535)) (node (lf 1564859) (lf 114362497417264) (lf 1564859) (lf 1564859)) (lf 140754468946164) (lf 116559508111400)) (node (node (lf 10537361555) (lf 882780300735184904) (lf 10537361555) (lf 10537361555)) (node (lf 892941) (lf 114362765885500) (lf 892941) (lf 892941)) (lf 3424567) (lf 954868685796278318)) (node (node (lf 57728186064937) (lf 945832894810177548) (lf 57728186064937) (lf 57728186064937)) (lf 9224371956382669815962) (lf 14631329816) (lf 1080981566367072342))) (node (node (node (lf 9597689991) (lf 12818284592) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651826838) (lf 909820588183650346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852679219) (lf 963862685005709336)) (node (node (lf 1225005488064790536) (lf 630578717843881992) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 680003) (lf 134148204068912) (lf 680003) (lf 680003)) (lf 2023663) (lf 1080966175620202554)) (node (node (lf 87971467526284) (lf 666609717912698892) (lf 87971467526284) (lf 87971467526284)) (node (lf 131955422773392) (lf 9002920942854914785348) (lf 131955422773392) (lf 131955422773392)) (lf 3227973) (lf 864791188308672564)) (node (node (lf 15772115115) (lf 114359141793812) (lf 15772115115) (lf 15772115115)) (lf 1892547) (lf 138548128972816) (lf 945860934235734024))) (node (node (node (lf 9740061028098951421956) (lf 1098983324385181746) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 66524279119913) (lf 93465736970282) (lf 66524279119913) (lf 66524279119913)) (lf 1675403390463279156) (lf 131948911951896)) (node (node (lf 5570453523) (lf 7231871349203642138632) (lf 5570453523) (lf 5570453523)) (node (lf 15503909063) (lf 1098976173398753330) (lf 15503909063) (lf 15503909063)) (lf 3211529) (lf 954858789788827688)) (node (node (lf 12953329821) (lf 945832893065068556) (lf 12953329821) (lf 12953329821)) (node (lf 8043744303020015894674) (lf 1098989367538319434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3277145) (lf 131949449314356)) (node (node (lf 35737416622121) (lf 9002839851673342902292) (lf 35737416622121) (lf 35737416622121)) (lf 7047274567) (lf 6862972500923845558288) (lf 105012756545548)))) (node (node (node (node (lf 155659) (lf 122606686961702) (lf 155659) (lf 155659)) (node (lf 133603213598867) (lf 1098959680724369428) (lf 133603213598867) (lf 133603213598867)) (lf 16040943787) (lf 8855301925681393827856)) (node (node (lf 7453250302387237781643) (lf 107764958199876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126004372998078634) (lf 13959135280) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 13872496543863466164280) (lf 14228062232)) (node (node (lf 954848892909928580) (lf 936849886690082824) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1053955576127045770) (lf 1098992670636671032) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3195179) (lf 138549740372008)) (node (node (lf 819750800968704134) (lf 882782499758440460) (lf 819750800968704134) (lf 819750800968704134)) (lf 1108007568553853078) (lf 3178869) (lf 1080983770222166080))) (node (node (node (lf 10000343173) (lf 1099000915765919782) (lf 10000343173) (lf 10000343173)) (node (lf 1499191) (lf 91266713354278) (lf 1499191) (lf 1499191)) (lf 16040911023) (lf 105563585773592)) (node (node (lf 11745239183) (lf 122609103372362) (lf 11745239183) (lf 11745239183)) (node (lf 35738222010417) (lf 114362765885488) (lf 35738222010417) (lf 35738222010417)) (lf 17181942004) (lf 116559910764590)) (node (node (lf 12550627475) (lf 114358336946184) (lf 12550627475) (lf 12550627475)) (node (lf 114912858300615) (lf 13959495740) (lf 114912858300615) (lf 114912858300615)) (lf 3309881) (lf 1135012670891098158)) (node (node (lf 11342766217) (lf 747678905225494548) (lf 11342766217) (lf 11342766217)) (lf 843877) (lf 14631329912) (lf 138554572210288))) (node (node (node (lf 11208351879) (lf 115461539381296) (lf 11208351879) (lf 11208351879)) (node (lf 31339772813337) (lf 828755796904312874) (lf 31339772813337) (lf 31339772813337)) (lf 16443662547) (lf 95661001654296)) (node (node (lf 88520417976457) (lf 7453115184498247565320) (lf 88520417976457) (lf 88520417976457)) (node (lf 1728707) (lf 9002839868166017318962) (lf 1728707) (lf 1728707)) (lf 9445859000902036996286) (lf 1080969474155085888)) (node (node (lf 1564833) (lf 747674510937079820) (lf 1564833) (lf 1564833)) (node (lf 12470512451469747699730) (lf 945863681135755332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3162439) (lf 864793387331960884)) (node (node (lf 1400973) (lf 6789203541226405904404) (lf 1400973) (lf 1400973)) (lf 1089999768121016514) (lf 116558702706704) (lf 1098983321566609416))) (node (node (node (lf 92918464454789) (lf 945860937456959544) (lf 92918464454789) (lf 92918464454789)) (node (lf 66524816023577) (lf 909824986230177840) (lf 66524816023577) (lf 66524816023577)) (lf 1135041812513980628) (lf 1080963973643681816)) (node (node (lf 14161191059) (lf 765686710691774472) (lf 14161191059) (lf 14161191059)) (node (lf 127008023044231) (lf 114361557811256) (lf 127008023044231) (lf 127008023044231)) (lf 3326217) (lf 837761893560385576)) (node (node (lf 352291) (lf 801717706465624076) (lf 352291) (lf 352291)) (node (lf 134704470319301) (lf 134154378182760) (lf 134704470319301) (lf 134704470319301)) (lf 3195235) (lf 864791192066850870)) (node (node (lf 62126769446959) (lf 81370840268820) (lf 62126769446959) (lf 62126769446959)) (lf 16040911015) (lf 8855220860888101011472) (lf 1099000914021089292)))) (node (node (node (node (lf 1204357) (lf 1004403883113906214) (lf 1204357) (lf 1204357)) (node (lf 133053390676114) (lf 91263492030502) (lf 133053390676114) (lf 133053390676114)) (lf 1126030764498567338) (lf 1080980468466057232)) (node (node (lf 9731940491) (lf 1004413780866187334) (lf 9731940491) (lf 9731940491)) (node (lf 35738222026805) (lf 134148203708464) (lf 35738222026805) (lf 35738222026805)) (lf 16980598971) (lf 117655797940248)) (node (node (lf 14429642899) (lf 9002839845076273135624) (lf 14429642899) (lf 14429642899)) (node (lf 7315480645) (lf 909834881834975292) (lf 7315480645) (lf 7315480645)) (lf 3359023) (lf 1080959575597154350)) (node (node (lf 1035927981531652230) (lf 936859782563315724) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8120885273) (lf 3252619) (lf 138551350984768))) (node (node (node (lf 13221601413) (lf 105014769451050) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957927) (lf 936859784308146214) (lf 101717107957927) (lf 101717107957927)) (lf 62129722695729) (lf 131951865233432)) (node (node (lf 11745222791) (lf 115461539561554) (lf 11745222791) (lf 11745222791)) (node (lf 106115624272032) (lf 1098989367538040880) (lf 106115624272032) (lf 106115624272032)) (lf 2105591) (lf 100066027552820)) (node (node (lf 14698373275) (lf 74774039298056) (lf 14698373275) (lf 14698373275)) (node (lf 131405532717255) (lf 115455969345596) (lf 131405532717255) (lf 131405532717255)) (lf 3408193) (lf 8855401021365870575662)) (node (node (lf 1400875) (lf 765693304540315668) (lf 1400875) (lf 1400875)) (lf 942187) (lf 79168327057424) (lf 1004393985495842824))) (node (node (node (lf 13356032135) (lf 134153237332016) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023607) (lf 936856486041649194) (lf 66524816023607) (lf 66524816023607)) (lf 16846315731) (lf 963865983540641816)) (node (node (lf 720655664502898824) (lf 6567707497755597504520) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 14295801989) (lf 1098976173398392882) (lf 14295801989) (lf 14295801989)) (lf 141304157569216) (lf 14228357240)) (node (node (lf 1564827) (lf 765688909446594572) (lf 1564827) (lf 1564827)) (node (lf 118211795902611) (lf 909835983359918150) (lf 118211795902611) (lf 118211795902611)) (lf 3342663) (lf 1080969471201902644)) (node (node (lf 91277957943850287122169870) (lf 801722104512135188) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 7047258181) (lf 756683905725431824) (lf 122604942131212))) (node (node (node (lf 2885787659) (lf 107764957872188) (lf 2885787659) (lf 2885787659)) (node (lf 105565532897448) (lf 101159096746032) (lf 105565532897448) (lf 105565532897448)) (lf 1135041812513980628) (lf 1080966172666970136)) (node (node (lf 14161240211) (lf 882780298319101960) (lf 14161240211) (lf 14161240211)) (node (lf 14027382921) (lf 7305793459875714990136) (lf 14027382921) (lf 14027382921)) (lf 3490065) (lf 819747499211669544)) (node (node (lf 15302197380) (lf 7453313345080875483148) (lf 15302197380) (lf 15302197380)) (lf 134154714497220) (lf 3211625) (lf 8855301948771138011194)) (node (node (lf 62125695639569) (lf 936856484565254164) (lf 62125695639569) (lf 62125695639569)) (lf 1108016365720617126) (lf 837748699420852240) (lf 105013292957716)))) (node (node (node (node (lf 873778601320824964) (lf 1004410480183771174) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 64325255864371) (lf 91266444820518) (lf 64325255864371) (lf 64325255864371)) (lf 7449731119) (lf 963849493148254224)) (node (node (lf 10537279629) (lf 122608834936902) (lf 10537279629) (lf 10537279629)) (node (lf 516155) (lf 107759119401008) (lf 516155) (lf 516155)) (lf 16846250171) (lf 131949449314328)) (node (node (lf 31337759285257) (lf 74773770502152) (lf 31337759285257) (lf 31337759285257)) (node (lf 7315480589) (lf 1098986069003108412) (lf 7315480589) (lf 7315480589)) (lf 3244337) (lf 819750797746552878)) (node (node (lf 57727649128487) (lf 114358605381644) (lf 57727649128487) (lf 57727649128487)) (lf 1126021967331868874) (lf 3219847) (lf 16913219796))) (node (node (node (lf 1105927) (lf 105014769844266) (lf 1105927) (lf 1105927)) (node (lf 100617327796375) (lf 91266713714726) (lf 100617327796375) (lf 100617327796375)) (lf 16175186128) (lf 92362466721816)) (node (node (lf 1187857) (lf 14966161512) (lf 1187857) (lf 1187857)) (node (lf 1153027620231119008) (lf 134154378182704) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2056439) (lf 14631010356)) (node (node (lf 720662262378037388) (lf 666609714691473420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8781650092016033906830) (lf 891820485607211076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3522881) (lf 1080959576134516782)) (node (node (lf 12550791339) (lf 828743699055116308) (lf 12550791339) (lf 12550791339)) (lf 1990885) (lf 963849490866044944) (lf 882810539452432392))) (node (node (node (lf 9739988966106397196292) (lf 891817741525762098) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737953542185) (lf 9002920928561263624234) (lf 35737953542185) (lf 35737953542185)) (lf 2007157) (lf 100059182432280)) (node (node (lf 936836693155217544) (lf 666607518889443336) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12027736550504384708614) (lf 114361155518514) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3219847) (lf 16913219740)) (node (node (lf 1564815) (lf 882782497342357516) (lf 1564815) (lf 1564815)) (node (lf 133605361377491) (lf 1098992671844630602) (lf 133605361377491) (lf 133605361377491)) (lf 3195219) (lf 16913170484)) (node (node (lf 855780147877691534) (lf 7453313349478921994260) (lf 855780147877691534) (lf 855780147877691534)) (lf 16443547845) (lf 756683910288834576) (lf 1004411577950584844))) (node (node (node (lf 10403029131) (lf 12818677820) (lf 10403029131) (lf 10403029131)) (node (lf 105565532897448) (lf 114361557778480) (lf 105565532897448) (lf 105565532897448)) (lf 16577880247) (lf 963875879145439256)) (node (node (lf 1243006692703223812) (lf 1098953083654111240) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13960265864) (lf 882806689282687032) (lf 13960265864) (lf 13960265864)) (lf 3277077) (lf 864783495485456424)) (node (node (lf 88859811120682653817520134) (lf 9002839847275296391180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 134154714382484) (lf 3178861) (lf 138550948331578)) (node (node (lf 11216124835161333628944) (lf 936859783100186644) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 13282160193960349040680) (lf 138548129202192) (lf 891817739512496148))))) (node (node (node (node (node (lf 286725) (lf 105013293449236) (lf 286725) (lf 286725)) (node (lf 102816619585683) (lf 1098992668220751892) (lf 102816619585683) (lf 102816619585683)) (lf 7315742763) (lf 1135009370342899728)) (node (node (lf 11476885643) (lf 1004413780731969604) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 107756703416368) (lf 102816351084699) (lf 102816351084699)) (lf 66528306077753) (lf 113257751363608)) (node (node (lf 85771907383428) (lf 7231952413996934955016) (lf 85771907383428) (lf 85771907383428)) (node (lf 129207314768011) (lf 945870283305795640) (lf 129207314768011) (lf 129207314768011)) (lf 3227943) (lf 963862687287787560)) (node (node (lf 127005875314855) (lf 76973062193164) (lf 127005875314855) (lf 127005875314855)) (lf 1108007568553951430) (lf 3482023) (lf 8855401031261475225664))) (node (node (node (lf 4630618117) (lf 105014501408806) (lf 4630618117) (lf 4630618117)) (node (lf 64325524332597) (lf 936849888703348774) (lf 64325524332597) (lf 64325524332597)) (lf 16040943823) (lf 92369446043672)) (node (node (lf 5301985295) (lf 111063493050442) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 945864778902454320) (lf 1564855) (lf 1564855)) (lf 140754468946164) (lf 92369446699048)) (node (node (lf 10537361547) (lf 882780301003620360) (lf 10537361547) (lf 10537361547)) (node (lf 1695823) (lf 111057654333500) (lf 1695823) (lf 1695823)) (lf 3522871) (lf 7896071250339426730030)) (node (node (lf 57727649128457) (lf 76973062553612) (lf 57727649128457) (lf 57727649128457)) (lf 1827035) (lf 13087211544) (lf 138552827379798))) (node (node (node (lf 10134560903) (lf 107764957872176) (lf 10134560903) (lf 10134560903)) (node (lf 9076653868811560468630) (lf 93465736511530) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7718199347) (lf 1080956277062172696)) (node (node (lf 79724190736521) (lf 6789032397843495747592) (lf 79724190736521) (lf 79724190736521)) (node (lf 1614019) (lf 134148204101680) (lf 1614019) (lf 1614019)) (lf 2023615) (lf 102265051349050)) (node (node (lf 1319067) (lf 9002677717688710758412) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 114362363478084) (lf 1728595) (lf 1728595)) (lf 3260741) (lf 1080963973643681844)) (node (node (lf 15771984011) (lf 81370840170516) (lf 15771984011) (lf 15771984011)) (lf 1990891) (lf 783712106733486096) (lf 105012488110088))) (node (node (node (lf 92918464454791) (lf 105015708975160) (lf 92918464454791) (lf 92918464454791)) (node (lf 66524279119897) (lf 828760191729549360) (lf 66524279119897) (lf 66524279119897)) (lf 1675405039932047412) (lf 8053489688)) (node (node (lf 10134659219) (lf 747672312182259720) (lf 10134659219) (lf 10134659219)) (node (lf 14430036103) (lf 1098976173398786098) (lf 14430036103) (lf 14430036103)) (lf 3227913) (lf 8855220874082240544808)) (node (node (lf 12953329809) (lf 76972793659404) (lf 12953329809) (lf 12953329809)) (node (lf 8929188018558074372242) (lf 115462680412242) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3318163) (lf 138554572144692)) (node (node (lf 26941189333009) (lf 882786895388966932) (lf 26941189333009) (lf 26941189333009)) (lf 7047274535) (lf 7084333429808762830864) (lf 122604942589964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 860285396503117862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266796662930) (lf 765703199339659302) (lf 102266796662930) (lf 102266796662930)) (lf 16846250187) (lf 864770301345923088)) (node (node (lf 1155085) (lf 122608700719172) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078618) (lf 115454224334896) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980599027) (lf 16913170456)) (node (node (lf 116558702747780) (lf 7748461248061741924360) (lf 116558702747780) (lf 116558702747780)) (node (lf 1053962173196812426) (lf 945857083797553208) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3244331) (lf 819750793317351470)) (node (node (lf 1035927981531660455) (lf 882782500026875916) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9076798001593970114710) (lf 3195253) (lf 138553096405056))) (node (node (node (lf 1122437) (lf 105014769352746) (lf 1122437) (lf 1122437)) (node (lf 31339772796967) (lf 936856485773213734) (lf 31339772796967) (lf 31339772796967)) (lf 16040714415) (lf 14228357144)) (node (node (lf 13892722831) (lf 1099000918181838922) (lf 13892722831) (lf 13892722831)) (node (lf 1441187619047702584) (lf 945866977925742640) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1007735) (lf 119858445647918)) (node (node (lf 14698111123) (lf 114358336978952) (lf 14698111123) (lf 14698111123)) (node (lf 131405666967755) (lf 13959528508) (lf 131405666967755) (lf 131405666967755)) (lf 3391803) (lf 119860995932206)) (node (node (lf 101716168335497) (lf 936839991890591764) (lf 101716168335497) (lf 101716168335497)) (lf 942181) (lf 85771570839568) (lf 860264503768612872))) (node (node (node (lf 13355835527) (lf 12818645040) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136309) (lf 828755797172748330) (lf 66524279136309) (lf 66524279136309)) (lf 16443662515) (lf 819750793317302296)) (node (node (lf 114908697043081) (lf 630578721601978376) (lf 114908697043081) (lf 114908697043081)) (node (lf 1613893) (lf 882803388063383602) (lf 1613893) (lf 1613893)) (lf 17249050865) (lf 105563586232384)) (node (node (lf 1826977) (lf 747674511205515276) (lf 1826977) (lf 1826977)) (node (lf 1522279351784587282) (lf 107759388131396) (lf 1522279351784587282) (lf 1522279351784587282)) (lf 3211591) (lf 1080966172666970164)) (node (node (lf 1392780) (lf 801722101559345172) (lf 1392780) (lf 1392780)) (lf 1876069) (lf 1080949682140479504) (lf 860278797688422412))) (node (node (node (lf 11342520453) (lf 105015709335608) (lf 11342520453) (lf 11342520453)) (node (lf 66524279021593) (lf 114361155076144) (lf 66524279021593) (lf 66524279021593)) (lf 138554908754148) (lf 100063611633688)) (node (node (lf 12013723795) (lf 801715503818473480) (lf 12013723795) (lf 12013723795)) (node (lf 8486466157489704943750) (lf 101162049568824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3244301) (lf 864783491727261736)) (node (node (lf 417827) (lf 9002812825677532119052) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 134154378182764) (lf 117112149942421) (lf 117112149942421)) (lf 3309923) (lf 1135012671427969078)) (node (node (lf 62125695688721) (lf 81371108704276) (lf 62125695688721) (lf 62125695688721)) (lf 16577781959) (lf 783705508053106704) (lf 860278798225293332)))) (node (node (node (node (lf 1138823) (lf 105014501015590) (lf 1138823) (lf 1138823)) (node (lf 1089973376620322962) (lf 882796790993518630) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1639371844329750628) (lf 116557897203728)) (node (node (lf 10537246859) (lf 945864786217418822) (lf 10537246859) (lf 10537246859)) (node (lf 1423172670715281460) (lf 891820483057057840) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 16846315739) (lf 138552827101208)) (node (node (lf 12282159239) (lf 882780298319200264) (lf 12282159239) (lf 12282159239)) (node (lf 5033730061) (lf 114362363183164) (lf 5033730061) (lf 5033730061)) (lf 3506479) (lf 138550142468142)) (node (node (lf 1384489) (lf 909804097522712588) (lf 1384489) (lf 1384489)) (lf 991257) (lf 3449251) (lf 963883578008715342))) (node (node (node (lf 1220741) (lf 882810541734133802) (lf 1220741) (lf 1220741)) (node (lf 101717107957911) (lf 114360350212134) (lf 101717107957911) (lf 101717107957911)) (lf 1657386792662171696) (lf 10469965848)) (node (node (lf 13892706439) (lf 122609640243282) (lf 13892706439) (lf 13892706439)) (node (lf 140750441922744) (lf 115462680231984) (lf 140750441922744) (lf 140750441922744)) (lf 2105583) (lf 105563585773620)) (node (node (lf 86322065875085) (lf 1098953083654602760) (lf 86322065875085) (lf 86322065875085)) (node (lf 8781650092566125297862) (lf 7248609340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3440961) (lf 963865985822670894)) (node (node (lf 32438747488267) (lf 765693307761541140) (lf 32438747488267) (lf 32438747488267)) (lf 106994141370981130044981282) (lf 819734300642705424) (lf 860285394489851912))) (node (node (node (lf 7305658333200028598407) (lf 860288695843356722) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772715033) (lf 882798992701292586) (lf 31339772715033) (lf 31339772715033)) (lf 16846315699) (lf 1080959575597105176)) (node (node (lf 936828446616682632) (lf 6789068426640514777096) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1026937276495052932) (lf 936856486578520114) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3162371) (lf 16913170588)) (node (node (lf 1826971) (lf 801717702841729036) (lf 1826971) (lf 1826971)) (node (lf 133605361361107) (lf 108858899759174) (lf 133605361361107) (lf 133605361361107)) (lf 3359055) (lf 105561169854516)) (node (node (lf 91277957943850287122137102) (lf 828743699323617300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7852630117) (lf 7084306408210998558736) (lf 860288693293219852))) (node (node (node (lf 5033271307) (lf 122608834625596) (lf 5033271307) (lf 5033271307)) (node (lf 105565532897448) (lf 882806686598234160) (lf 105565532897448) (lf 105565532897448)) (lf 138554908639444) (lf 102262634922008)) (node (node (lf 14161436819) (lf 891787497708060680) (lf 14161436819) (lf 14161436819)) (node (lf 14027366537) (lf 7453367412465659838520) (lf 14027366537) (lf 14027366537)) (lf 3522833) (lf 1135007172930224168)) (node (node (lf 1368103) (lf 936849886958518284) (lf 1368103) (lf 1368103)) (lf 117112082825364) (lf 3228009) (lf 138552693702714)) (node (node (lf 62126769446929) (lf 882786898073387028) (lf 62126769446929) (lf 62126769446929)) (lf 66527500754985) (lf 864770297587728400) (lf 860285395295158292)))) (node (node (node (node (lf 872488965) (lf 1004411579695415334) (lf 872488965) (lf 872488965)) (node (lf 33538661834773) (lf 91266713255974) (lf 33538661834773) (lf 33538661834773)) (lf 16175194347) (lf 1135024763505917968)) (node (node (lf 10537246853) (lf 1098987173548294214) (lf 10537246853) (lf 10537246853)) (node (lf 516151) (lf 107759387836464) (lf 516151) (lf 516151)) (lf 16846119099) (lf 138554572144664)) (node (node (lf 1677893641) (lf 74774038937608) (lf 1677893641) (lf 1677893641)) (node (lf 892997) (lf 114362497417276) (lf 892997) (lf 892997)) (lf 3162419) (lf 7084387489496965791790)) (node (node (lf 57728185999399) (lf 114358605414412) (lf 57728185999399) (lf 57728185999399)) (lf 999919527894007962) (lf 3416479) (lf 131955623395440))) (node (node (node (lf 2617319431) (lf 1098983323848310826) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 828755793683021866) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17181843664) (lf 819747494782369816)) (node (node (lf 26939175837705) (lf 134153237332072) (lf 26939175837705) (lf 26939175837705)) (node (lf 565315) (lf 115455700910128) (lf 565315) (lf 565315)) (lf 2056431) (lf 131951865233460)) (node (node (lf 87971467575444) (lf 7231790286609372577804) (lf 87971467575444) (lf 87971467575444)) (node (lf 16174948559) (lf 936859786321412164) (lf 16174948559) (lf 16174948559)) (lf 3547567) (lf 1135039059170557998)) (node (node (lf 11745452171) (lf 81367887380500) (lf 11745452171) (lf 11745452171)) (lf 1876163) (lf 119856431300624) (lf 891817738707189768))) (node (node (node (lf 9740061023700435124228) (lf 1004411580500721714) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953542169) (lf 114360618647594) (lf 35737953542169) (lf 35737953542169)) (lf 1675405039932162148) (lf 105557411659800)) (node (node (lf 1204243) (lf 9002677715489687502856) (lf 1204243) (lf 1204243)) (node (lf 14430101703) (lf 114361155551282) (lf 14430101703) (lf 14430101703)) (lf 3285391) (lf 16912711800)) (node (node (lf 1826959) (lf 891789696731316236) (lf 1826959) (lf 1826959)) (node (lf 120410953375891) (lf 945866979402203210) (lf 120410953375891) (lf 120410953375891)) (lf 3277139) (lf 117655797940276)) (node (node (lf 1071961176664260774) (lf 936849887495389204) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 2007269) (lf 1134999474738102288) (lf 909832137485139980))) (node (node (node (lf 11476770955) (lf 134153237332028) (lf 11476770955) (lf 11476770955)) (node (lf 12886417576) (lf 945857082320945200) (lf 12886417576) (lf 12886417576)) (lf 16577781975) (lf 1080969471201902616)) (node (node (lf 10182836929063844724740) (lf 7453286321284087955464) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13960249480) (lf 936857586492817464) (lf 13960249480) (lf 13960249480)) (lf 3293461) (lf 1135012670488444968)) (node (node (lf 100617059377319) (lf 882782497342455820) (lf 100617059377319) (lf 100617059377319)) (lf 1761367) (lf 3244397) (lf 963886881375436864)) (node (node (lf 1466419) (lf 909808495569223700) (lf 1466419) (lf 1466419)) (lf 13282196222757368004648) (lf 7084369458605781860368) (lf 1004411578487455764))))) (node (node (node (node (node (lf 90119) (lf 1098983322371915796) (lf 90119) (lf 90119)) (node (lf 133603213631667) (lf 81371109064724) (lf 133603213631667) (lf 133603213631667)) (lf 7181262891) (lf 954868683783012368)) (node (node (lf 13624369291) (lf 114362364190788) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109995) (lf 108856349261872) (lf 138001260109995) (lf 138001260109995)) (lf 8121131065) (lf 117661971955736)) (node (node (lf 116558702747794) (lf 7305739390291907379208) (lf 116558702747794) (lf 116558702747794)) (node (lf 1053962173398212802) (lf 114361558171704) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3309863) (lf 1080956277599633448)) (node (node (lf 100617059360903) (lf 7453367388276404027404) (lf 100617059360903) (lf 100617059360903)) (lf 999917328870719638) (lf 3506545) (lf 963875881427320896))) (node (node (node (lf 4630683653) (lf 122606687453222) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864341) (lf 828753597881057318) (lf 64325255864341) (lf 64325255864341)) (lf 16040943791) (lf 95667980976152)) (node (node (lf 9731956875) (lf 122609103339594) (lf 9731956875) (lf 9731956875)) (node (lf 1564847) (lf 108858631045168) (lf 1564847) (lf 1564847)) (lf 17181942010) (lf 95667981025326)) (node (node (lf 12550643867) (lf 909801898499457032) (lf 12550643867) (lf 12550643867)) (node (lf 1504262753983479822) (lf 111057922768956) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 3178809) (lf 8855301942174068244526)) (node (node (lf 57728185999369) (lf 1098955282677825548) (lf 57728185999369) (lf 57728185999369)) (lf 1827031) (lf 16911982644) (lf 138554573013104))) (node (node (node (lf 11208302727) (lf 122608834625584) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 9002812842170206535722) (lf 1515577) (lf 1515577)) (lf 16577896691) (lf 92367030124568)) (node (node (lf 114908697059469) (lf 630578718649188360) (lf 114908697059469) (lf 114908697059469)) (node (lf 1630403) (lf 828760191998033970) (lf 1630403) (lf 1630403)) (lf 1958111) (lf 138550948626490)) (node (node (lf 1319063) (lf 747674507178983436) (lf 1319063) (lf 1319063)) (node (lf 1522279351986053186) (lf 114362363510852) (lf 1522279351986053186) (lf 1522279351986053186)) (lf 3293509) (lf 100063611633716)) (node (node (lf 129205167022219) (lf 81371108605972) (lf 129205167022219) (lf 129205167022219)) (lf 1925315) (lf 85771571068944) (lf 105012488142856))) (node (node (node (lf 9731907719) (lf 891817741928415288) (lf 9731907719) (lf 9731907719)) (node (lf 35737953443865) (lf 97860561813552) (lf 35737953443865) (lf 35737953443865)) (lf 139104664576213) (lf 16911859736)) (node (node (lf 10403094675) (lf 765686706665242632) (lf 10403094675) (lf 10403094675)) (node (lf 15503777927) (lf 882806686598266936) (lf 15503777927) (lf 15503777927)) (lf 3260681) (lf 783718702192640040)) (node (node (lf 105563922071696) (lf 76973062094860) (lf 105563922071696) (lf 105563922071696)) (node (lf 8929206032956583854226) (lf 115462680445010) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3514795) (lf 16912416820)) (node (node (lf 62125695688745) (lf 891794094777925652) (lf 62125695688745) (lf 62125695688745)) (lf 6912794663) (lf 954858788178214928) (lf 105012756578316)))) (node (node (node (node (lf 1106053) (lf 1004400584578973734) (lf 1106053) (lf 1106053)) (node (lf 133053390700723) (lf 801731996492890150) (lf 133053390700723) (lf 133053390700723)) (lf 16846250155) (lf 1135012668877832208)) (node (node (lf 1206973497100812292) (lf 1098986074036666436) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1126004372998013082) (lf 6979813424) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16980599019) (lf 119861129429016)) (node (node (lf 5838921751) (lf 828737105206640648) (lf 5838921751) (lf 5838921751)) (node (lf 8634058124478159274122) (lf 101162318364728) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3309867) (lf 837765192095268910)) (node (node (lf 1035923583082487942) (lf 9002893890470824935436) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 991319) (lf 3277173) (lf 1080969471739166784))) (node (node (node (lf 10000375941) (lf 860285396771553322) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855654) (lf 882796793409601574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8855513644349823500462) (lf 117658213859352)) (node (node (lf 11745222795) (lf 13960208488) (lf 11745222795) (lf 11745222795)) (node (lf 1441187619047702576) (lf 111057654333488) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 974959) (lf 1080959578550435886)) (node (node (lf 12550627467) (lf 1098992667415445512) (lf 12550627467) (lf 12550627467)) (node (lf 114912858300559) (lf 134154378182716) (lf 114912858300559) (lf 114912858300559)) (lf 3178813) (lf 1080980470479323182)) (node (node (lf 12416524425) (lf 747678909252026388) (lf 12416524425) (lf 12416524425)) (lf 876647) (lf 756683904919994384) (lf 860268901815189512))) (node (node (node (lf 11208417415) (lf 12818677808) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558569) (lf 114360618287146) (lf 35737953558569) (lf 35737953558569)) (lf 16577880275) (lf 864786790262095896)) (node (node (lf 114909770817677) (lf 630578721870413832) (lf 114909770817677) (lf 114909770817677)) (node (lf 1459221259480481796) (lf 114361155158066) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17249050817) (lf 138551351279680)) (node (node (lf 1269911) (lf 6789167508031340363788) (lf 1269911) (lf 1269911)) (node (lf 120410953392339) (lf 1098986069003403332) (lf 120410953392339) (lf 120410953392339)) (lf 3260743) (lf 138550947823668)) (node (node (lf 1433647) (lf 7231925398996240449556) (lf 1433647) (lf 1433647)) (lf 7315726437) (lf 138548935262224) (lf 860280996711710732))) (node (node (node (lf 11342585993) (lf 105015709368376) (lf 11342585993) (lf 11342585993)) (node (lf 94300641405253634983526424) (lf 97863783039024) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 138554908754132) (lf 138550679355416)) (node (node (lf 14161207443) (lf 828737101985349640) (lf 14161207443) (lf 14161207443)) (node (lf 14027382981) (lf 101162318004280) (lf 14027382981) (lf 14027382981)) (lf 3260685) (lf 1080956277062271016)) (node (node (lf 1384581) (lf 828739301277106188) (lf 1384581) (lf 1384581)) (node (lf 134704470319253) (lf 115455969525842) (lf 134704470319253) (lf 134704470319253)) (lf 3342691) (lf 1080963974181027894)) (node (node (lf 35737416572945) (lf 1098959680723976212) (lf 35737416572945) (lf 35737416572945)) (lf 16577781927) (lf 1135002773273034768) (lf 1004393986301149204)))) (node (node (node (node (lf 1204359) (lf 122606687060006) (lf 1204359) (lf 1204359)) (node (lf 33538930286643) (lf 909818389160394790) (lf 33538930286643) (lf 33538930286643)) (lf 7584211023) (lf 138552693358608)) (node (node (lf 86321394720901) (lf 1004418178912763974) (lf 86321394720901) (lf 86321394720901)) (node (lf 173726931304500) (lf 909834881834975280) (lf 173726931304500) (lf 173726931304500)) (lf 16846315707) (lf 14630715416)) (node (node (lf 14429642887) (lf 909801896486076424) (lf 14429642887) (lf 14429642887)) (node (lf 893003) (lf 107759119401020) (lf 893003) (lf 893003)) (lf 3178801) (lf 7084369475098456277038)) (node (node (lf 31339370061863) (lf 909804097791148044) (lf 31339370061863) (lf 31339370061863)) (lf 189124053745688) (lf 3539321) (lf 138552290508878))) (node (node (node (lf 13221666949) (lf 945860936517435434) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669491) (lf 114360350244902) (lf 135802102669491) (lf 135802102669491)) (lf 1657386792662138928) (lf 16912711704)) (node (node (lf 13892968591) (lf 1098993770618060882) (lf 13892968591) (lf 13892968591)) (node (lf 1153027620231119008) (lf 13959495728) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2105567) (lf 14228357172)) (node (node (lf 88521223348365) (lf 666609713886167052) (lf 88521223348365) (lf 88521223348365)) (node (lf 8781650092566125297806) (lf 134148204068924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3473729) (lf 1135024765519183918)) (node (node (lf 10994736874783047434250) (lf 9002776801278559600660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1892581) (lf 864770297587499024) (lf 860288693024784392))) (node (node (node (lf 1122313) (lf 105015306321970) (lf 1122313) (lf 1122313)) (node (lf 66524279136297) (lf 936859784576581674) (lf 66524279136297) (lf 66524279136297)) (lf 16309182643) (lf 95665565057048)) (node (node (lf 936836693155233932) (lf 666607515668217864) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1630279) (lf 882803390747803698) (lf 1630279) (lf 1630279)) (lf 3187075) (lf 119861130002518)) (node (node (lf 1237135) (lf 828739301008605196) (lf 1237135) (lf 1237135)) (node (lf 120410819158163) (lf 114362766131274) (lf 120410819158163) (lf 120410819158163)) (lf 3490127) (lf 138551350526004)) (node (node (lf 96218744414351) (lf 7231952420594004721684) (lf 96218744414351) (lf 96218744414351)) (lf 7315693637) (lf 954855489643282448) (lf 882810539720867852))) (node (node (node (lf 5033517067) (lf 115461539381308) (lf 5033517067) (lf 5033517067)) (node (lf 12886417590) (lf 891813885987192880) (lf 12886417590) (lf 12886417590)) (lf 7986667575) (lf 138550947823640)) (node (node (lf 7748434236364146507923) (lf 114358336487432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13960265924) (lf 936856486981173304) (lf 13960265924) (lf 13960265924)) (lf 3178773) (lf 954868685393625128)) (node (node (lf 56628540203047) (lf 828739304229896204) (lf 56628540203047) (lf 56628540203047)) (lf 134154714497172) (lf 3260777) (lf 138553096355898)) (node (node (lf 11216124835161333678120) (lf 9002893894868871446548) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 66528037642281) (lf 1080943082922737680) (lf 860288693830090772)))) (node (node (node (node (lf 1409359877) (lf 122609506500646) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299827) (lf 1098969576328527910) (lf 64325524299827) (lf 64325524299827)) (lf 16175194343) (lf 1080943083460100112)) (node (node (lf 702640716170477700) (lf 1099000917913403462) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 516143) (lf 1098986069003108400) (lf 516143) (lf 516143)) (lf 9298289549712696230074) (lf 16912416792)) (node (node (lf 3825410069) (lf 7453367386077380771848) (lf 3825410069) (lf 3825410069)) (node (lf 565261) (lf 108858631045180) (lf 565261) (lf 565261)) (lf 3227955) (lf 8855274920576303972398)) (node (node (lf 57727112241161) (lf 1098992667683880972) (lf 57727112241161) (lf 57727112241161)) (lf 1126021967331868826) (lf 3383707) (lf 16913170552))) (node (node (node (lf 4764803079) (lf 105015306240048) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 882798990016774186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990771) (lf 864783491727163416)) (node (node (lf 1225005488064806924) (lf 134153237332076) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 581699) (lf 115455969345584) (lf 581699) (lf 581699)) (lf 2056415) (lf 10469965876)) (node (node (lf 87971467575436) (lf 7453151215494289850380) (lf 87971467575436) (lf 87971467575436)) (node (lf 14027448465) (lf 909834883848290372) (lf 14027448465) (lf 14027448465)) (lf 3178821) (lf 138550143025198)) (node (node (lf 15772016811) (lf 882786895388868628) (lf 15772016811) (lf 15772016811)) (lf 1925351) (lf 1080943082922508304) (lf 1004411577682149384))) (node (node (node (lf 9740061028098481635332) (lf 105015306682418) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524816023605) (lf 114360618680362) (lf 66524816023605) (lf 66524816023605)) (lf 13724918087124272316468) (lf 14227505176)) (node (node (lf 3422724115) (lf 6789149491433807593480) (lf 3422724115) (lf 3422724115)) (node (lf 15503843527) (lf 1098992670234017842) (lf 15503843527) (lf 15503843527)) (lf 3326211) (lf 783718697629237288)) (node (node (lf 8191210140627507527822) (lf 909804095509233676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092909203) (lf 111057923014730) (lf 133605092909203) (lf 133605092909203)) (lf 3539287) (lf 14630715444)) (node (node (lf 1071961176664260750) (lf 828743702276407316) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1876165) (lf 783705503489703952) (lf 1004413776973873164))) (node (node (node (lf 13624254603) (lf 891820491177246788) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 101162049536048) (lf 1531963) (lf 1531963)) (lf 16577781943) (lf 105561169854488)) (node (node (lf 1243022085866012676) (lf 801715507710803976) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1663051) (lf 936859785516105784) (lf 1663051) (lf 1663051)) (lf 3326229) (lf 1080980470076669992)) (node (node (lf 96218610196615) (lf 909804095509331980) (lf 96218610196615) (lf 96218610196615)) (lf 5839151175) (lf 3285391) (lf 1080980471687282752)) (node (node (lf 32439284441139) (lf 909808495837659156) (lf 32439284441139) (lf 32439284441139)) (lf 13282196226605860044840) (lf 8855256889685120040976) (lf 1004413777510744084))))))
set_option maxRecDepth 524288 in
private def p20324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa64156434b85860d2a16cc2bf05b10d1e161834686930b0c1a4453b8a7a14ea292c53d0a4913d629e84f48a63159c2ab44f38ace13ca006c531001913ae29884ea8adf16142c1452d8b3a14b22aac59f0aa915ae2bf858e8ac715fc2b145298afe14a228dc5930a3513b62c984ec8ac3166c2b045198b3614622b4c5990ad113562cc84d48ab316642ac43b58ad60ed22b4c569076915b62b783b489bf15b41da400d89be003226cc4d90019135626a800c869b0b0c1a6410d874a043215bc2a1056d2dce25e8c24858b0b145b94c2b858a30aa60dc2a3183530162038c0497f705945fd4be585922f925f3c2c917cd2fbe22b8bee97b70b245ed4be185922f825e5c2bf17952f661d28bd897770a9c5dd4bb785462eda0eec2a703b90cee1d4833a87370e941cd42d5858a0b52187c2c9061d0c261648308860f0b24183433587520cd219cc3a9067108fe152823e84870a941214245854a0912148c2a305210a2e151828a85130a8c144436985960da21b1c2cb06c50e361d3838c87170e9c1c54389874e0e2211ec2a504790906152824088eb02bc23a4b9385462e4a176c2c705d90c2e164830a861b0b24186436785960d9a1c2c3a707090e1e1d38386856b0a8415a42b385420aca1d1c3a507450e7e1d2839e873b0e941ce43a1874a0e8261bc2c7186d0d861658360989b0f745f84bc582c62fe25dfc3a7177d2ea61528bc4806f00dc5d44c4b81b2012c0c74c49804e0b3a2cac3c108d9148e2ca8522988f108c21c4c45824e04e2621c46118830b3c2a38590987f037c6144c3d82c60ae261dc4fd0b2130e6023805305f130de02983f105d92df605980af00350b3e15e82ce8de304bc5be4669883e10741e5425784ae19a431f82530c7919a613582590de1095e136825704d219a261ac047005601c24ccc31306422662614c2bd004e03f45ff82ce8ed71dac6144c33824a025409c4c31899a128a617c7010d16016430a428d85460a32616c40500e60ed40db856f0a2314c4288476b8ed6099c12886f28ed71bec12a876a985700e416a4c298cda191c127867e984f005c0384c25896a129a611c04703210d861d283a706c130861f783eb0995307e0dd828a840305b41004c1d83da1ca260dc49305192f5e2668bd6856f133c15b436585960d922b2c3e3007e0ff402f854b8af213a62b284e88a27152c289428f85460a3a60cc2a309260a3a60bc127027d30560b0809b01ad078615381e098270a840b182b288570774213c42b084e0f2a4cbc37f072d261e4c3899706222632608c3d3059d303e0d482410325265e18b8987932e0c744c3474793760474477465b971e196c607874304d61d1a607c25104b21d5232dcb8f0cca196c129865c981b00d40824c0b91ca23e40cd8932981328540cf8a9a980f0a8c224844d051530160b580770371151e2b2854698070f7c01c817298030f7423644fd8aca13f25ffc54909ff14c427f4b9587e22e525fec4cf094d074e20c829f03da02840e94bfb8156035a5fcc4cf05712fde0b282b88957026c04a84ab0096006a5fac2c707520e9c1764bf3823a03f228ec077036d036e2cc851c81ab036c0a480d497e300d40b945e583ce07c42f24bef81ea0da25f6c021003a2622158c29905612fae163804d016e0bb25f4c01b173608241204be780fe0c225f2c129024a0c22246c48f091a0f2a5f1c409085d2f8603f830a97bb2f845a38bdd16792f865f08315062626725f0cb590642264a15dc2a105752f7e24884a697bb0c6c1898988866f0ea405b833697b701fc1864bd9892a0d541cf4949946e0c844a44bd7883a132a5eac45701ea08425e9c0ab17a305940694143888e11c20a0c141028a050a5e7c221179b037c07f4bcb87ce010416d44e38b36138a5e4c02f02092f1e066809e8afb164c2be4bc5890204641204bc388aa12741094bc181c203fa5dfc48102320e2227dc57f09f52ef60a4814703c2130c1214bbb88460782086c491073d041e0868013020d2ee61648bb8887b2ec4082443b887612d421e4bb9882202241854bb789360a2a5d8c0e701ca057a280cbb10a010cde216833683bf0a9c0ef4b77875210b419d44ab826a04dc04a815f01ca2dda254c4a9096212aa5bbc09f003604d409b8b76976b0ea419b45818a0e15462b285508a97167c2c044d789ae152a002c00500020f940bc4bb38a962ec62cc857097530b145d445098b3214222aec5710b162eba26ec4dd0ab915ce1f182d889b7136c2b94baf87fa0ec422e454d89b615325d6c96117570bbc4ae45038b36140a5d4c3db06e20b520edc2a703b52e9e281859b0a152e962cc850097470f7c59f451f8a3e14362c9850c97430f941fe4b9f87be262a5cec113022e006a5cdc1150222006a5ccc3a5015a02a400d8357073e0e74206830a85730a8415c4b97892204a41cf4b9580a606425c9c16305710abe14c82ae972303a4108406580ca01ac00d4475897212d40de81de88df11d41dd846e971f2e345c78265049a19a25c7cb8d0ed6092c33f4b8d84be092412e866c971703a45c4c44d04212e1e0a3814f027d2e165c28b0306422bd25c2c31b062a2bea5c1c32116252e060a48151027d2dfe119827696fb12e425881c1051d2dee25c84b1024e0a322f1c1f50bc52de60258b77809e057a5bac1eb03ea17b25b9c03305a9) (ReplayFast.packedGroup 6 0x33b441484c102a600dc1b6839f19d622dc44c889d090620a40d4886702421a5a67ac3d107fa33ce2bb8ce58ad6117245bc15309820e7c262882902b20e2c45b88b306fe1e8415282a119c922de01f84c5032a20a40ac838b054a0a8467988b706fe33943d04cf387c60f4424183fd0ae2135c14d8cf187221a5a675c15309820e7c2628159071633aa677c03f00be138426b83e319c20a6c1bf88b699db06ac6604ceb8f7a1f143e587c3090633a61bf87a099cf219c1bf886a99cb09dc411461b8c360e442e04ce3832a300a670c3d10906159266fc11d00bd3376221880c99a313040a9836b073d20a615282a7104b0fc402981929047208c24484871179208e436848310e120661838309077e00540c94815802a027a408c32b17712036241846090130a8c15287ed81ea115c10a47cd8afa1052290c44301be1f34100852101b613f42c580fd04d611823e6c25304a203f461d846084eb132425c88190fda209440a880d101209d441184390f9a10cc04d86bc8f9b202440c87ed102a203441284c909720a9c1508823087233423d8c75303d21c4a13ac2751022202441284c909720a941508823087210cc3a2875304a2198a13ac7cd1012209413a84c902b612e40a581af0f62034c4118439017a10cc2fb480d85460a94114821d1052203466cc44d041d206615282a31922203440c8cd899b70a043a74cd99052130426484b9054e0a8440484a3102a087c3ab871503d610e43b24819904a00dc18e881899af00640844cd5854a0a8413b4cd188661d4c38981e90bed333e24185f8999b0f8c01f829a99971114664c0e306951d0e1b786e981d6042213accd1054a0a9c15086e919862034601881919ae334415282a1105209d43f68cd5004e33243a184430402148406d84fd0b1603f4230826b199533266618221101909d641482a3054a0a846488275199e2032374cccd0e861ba4664870c99af208c1e98c031031334615282a104e6334266ac2a3054a037406f820d1019334666882a11022335412782550cb9335631d82510dd9334e15282a104e509d641482a50542208c2fc8275090a2042668c2a50542330c4068ccd1052333e10d8cca999b330c40682a5054231343f68219199709cc4084cc983c62022663c02d198b0f740b94cc385460a94107820d0776004c0b94cc1854a0a9c023818a997f0d7c1c6445188aa1142643c01b16fa321a65ec46708d2109a65dc1df03c206fc0c083ca864f02941934cb98966130c21c4cb7867a10ea65ac133093a0e7a659c0a70152006a658cbcf056132be23f8244846311dc0878230995b069448e4cab872a32a61c887a4994f2e741c54ca582320e32091c123027103be07980ef02bd18be1c7862e99470d3c1c24ca18546049c0af4c9f824e0a3a299c42d016e0ce2296c52d0a65327603780d8993711342384c99869e0e2264bc03d02f5322e2168c8a992b084c5e18457073d324e088823c992303a41064c8f82320e2a0c3c1e102fe061c13c4c8d96fa0782645c0b703c1322600b810489e304b40af40c189e20302642c271057612cc25a8c84990f06f40ef4c8382fa07740ed84c3190532160be81e11907055c121456d816e15b263fc4db0a81319e26084a698b70a8c633476b8056167c00d47678b3e01c23b1c15101b11afe07481088bf31afc3b585f88ebf0ee41e284708eb3070463f4755973609e2332c0a3017d17e662d87550bf21afc3ac866503ea10ec3b147598cca1d9c3ac875f0252043455c831d09520dac54c4c5398aa06ec15c81450292314a607c4bd181d32060a482b898ff081400d41258246049403246658cca1afc3b5c16101361daa63ec123024a006a63dc1750361316e62d86be98f305945fc4c77825204fa63ac127183131ce0918101027931c625984bb094d31be266843898db0c5454e46658cca1d9c635c4cd094e12f421c4c6988f2132a193c41b064d319e24b828d08a311442654c6582c6318e26882b8982f058c60b46658d7e0d0c1d487670eb219943af4c61896a078262fc40f0391317624d828e98b72f143b3476b8ed604fa27ac0a1083213d262cc4cd188d315e0df83ca98ab06ec25884b5051e05446074c53981e12f41474c51989e12cc6234c4f82fa090c0ab8bba80d701ac04c80d498872e6c1214c2d8132024c00d4c25973608f2157c1e901420aba60fc02f013d0abe1578bcf017d0a4624b812b04160a42608c0ab181f06ec0ef4bf3815630525f4c047031d2f5e09483a08ebb04cc24e83a08ccb2e5c1a7875d072219925e7c4f30a712ef605581de8b1300b40b9456f8ade10da2aac53b0b1113c62aa84f0975f108c0ef456d885a077a26fc54709bd1446288856c97332a0453a832112ad1dae094875e8bcb058c15d459f808601140af44f5817e10d427a85888b3b0054038459b87b2310a1a0c3410875166621181dc8b2703d422b8212895700bc255458f814e2e622c2c16b1859160e607818e8aff0a945f4457387a22eba215c2a7085515761e8855c8acf007c5f9455780423042247c48f17ad14f61538c1e84af095c3b5451d83e6179216dc4070a390ab60a58bbc853f0afc2b9429d804e2f3a0dcc16b037106de0b581b685370afc16d4231853a08c20bdc16902f505e60b4817883ab0a7c0ea422f853a08ba141c29b0505080e0b682028533)) (q (ReplayFast.packedGroup 6 0xb6a2a9c4eb0aa50dbe1c783950cc10d8e1b783628fa708cc10747a78b1611720aec4bf096e129c0ae473988660a040e8871e82bb1ff43f284c7096e10e43e984c702ba12dc0a683a50f4e10cc3f481cb0572077c39c878c8fa70e941d487d310a20c5c5f388488ffb1ff445f8ca5811a0732615c01902151ffe1d383a907ca0f8c3ff48ad80320412451c0e9020922461ef8c2a91030f9401e819f02f1209e1d383a9007e00f43ffc89b186e209a3fec8810ffd1fbe1d383a907ca0f8c3f78c370ff9220666e889106321f944568483194a228c45083a7074a0bbc674889290370e9c1d483e507c6206c61b8880912333743f2831f1122120c1d383a50f4333c43d0489f986e0be2415c3a7075220ac61b889e99bb1ffc01b831919b91ffe18c87fe99bb0c7c4424cd1850230125e0c44d117703a410948a7835e162216cc04107ce0b62447c441111e2f023f2c3a5075233443f28be7114e0c5c45d4cd1864622ea3cac3950f2933260248bf499870dac1b04ca586da0d8a61dc0e101f52ffe1d383a507520c241838019078a0da239cc1eb0e7122fe1d283a9117b0224208830e916f113410948b3874a0ea4184830700220ee416a489d874e0e9443b4899848a09da44ac0fd111f30ec231456f97fe03ea29bc2b10ade14da1b1c3a7074a0d8a43ec0e918190d86225836086c703ac1b1429d859e152427f829c90ef0b2c5f7487384560802290c3fb0a420172438c49d02660a3a435c93713820c544df419d87a612240ce83fc90cf06940da4863872a186a406c3d11019216e020817889df13ec27744f78ab213da425c229178120de1df818e90131044186480787c600fc16c4805846606423fcc49309451f9e1f28c968f970f8c1fe44d98a061362359c2330421169e2408ca48b2f0bb402482fc8ad3070409782888a770c4c3f3452f8016080a290c1ed02f1137e29d859688ef080c22fc0db0a5d07f615286b281ff216c006816905460a9415387fb0a4211dc106820f1986006421f83c5039203fc0fe8807107a0af4202887d10a607440bb8871035e1f2c26f88bc82ef0a9c150822310c503fe3fd852108ee0a94151820f078a0a9c1068019039220143fc843f01ba216c40484c10972128c0bb8835106e03fc4194177844e10140068169054a0a9c15087150eae1d242d3817704a615a42c5845e8ff3003426084b9054e1fc425187f90fe60894425480585460a94106820f078a0a9c00c81c908ee14843fd800d0982132425c88050fe2128c3f9880308720744219873c900b0a8c152820d041e0f141538019039210fc06e8cc308ee148442d8809001a130425c8805106a128c43988671089212e0e88714900b003426084b9054e128c402884b10ee20dc433c1d104521c52402c2bd001a05a407f8865106606bc20287b910f2137e2ab83e509bd03fe01382290a4a03fc2c844778a4222fc3fd888b100a1f9c435886f044e003415182a5054e0a8410783c508ee20ec43d8867109d21ae15e800d05460a941078cc3078a06540d784770f8e22e4427883b007a155c1f281d10a7e2e940bc486783a2218e155871090b7216c1ec83d51115216e15182a503fa0f5c66c88be9053004c00c809e904710fc1074801854a0a8413988408a4b110423141fd83fa14923fdc2a3054a32420fbc1d103ed11de15182a708ed118624284608f8b01743e1c54b07f51ef624483fc8f6f1edc010801d0fad1ede3dd80250f5913561f183fa86cb07b40fa864e84eb112c1b2400d801a135413a456385460a942fb860303fe17fa26acced0ac5038e07184d48f5f07d40f687228d2700fc02f4671890a17e22b3c0bd00b9158e41482f88abf0f14236455d801e005c084452585460a944478cd910b111de03e81c887030a8c153834d882202240e441b588660fea006c3df001903fe27e80fe821f06a45f8400d84ea20a40ac82a3054a131415382a1185633b41c5810f03160634669803b002a005c1df83c107c2072410a825710622154433886d0f6e06d44358ce7088a00320dac36d06d61fdc43880df04420e0461d8566801b0afc14d85530a9e137400687f706da3324435400d82d60a8c153801f01be04740068671036a194a087c275185633b4262882902b20e2c0ca88b7021e0d343d787c508ee1f2c1b58cd10f860dfc34783950f41148615182a519b111de1f183d109060ff42b885770ab215ac1c087b510121f0c1bf80e108820d2a1c0c3d1044233721a6cc2b116e065401f834d0702200c40383e307a2120c1fe857109ae0a6c1bf880110121fd42218cf4870300fc0ca82a50542007c08e805f09ce13ec2b1838104ee047415282a1104621b44cb8b8f1166159c40480df10bd0e060ca801f007e047402f84e709f60a941508ce119de202443180df01fa08745c781a915e10d360ca836b19a20d3400f803f023a017c27084d70ab20e04459837f01c20a6c1d8834a87030f8c14d838f0d2d0d36262882902b20e2c15282a1100620041bf87a1091209dc3fb423189ba153a087c19504ea20a444c87bd0ff6043c4148cd1023a0a941508697091209dc433410f84ea20a43fd811d003e2264262815907160a94150889d07a2120c349866d0cfe11dc087834d068a20241c0885b0abe0884292852104610d363fd889d0906225407084410aba15641a648b79856) (q (ReplayFast.packedGroup 6 0x2bc40b78205196535ce0b0809b01a535c600c82129adf164c1ba4ce7828e339a6b6c0a9022a01526b4cd690d3535861db8d609ad70054007818317360152578c89903612b1e10e8aca93ab2bc44ea8221158d35a633f81eb0cad27ee4fd8a03062627ca69fc4bd096a34fa6b3c8170afd329e69a8ca68d8f0a4c3634d49828e35226a7c44d1a9d359639a81eb0f0d358e0e6828d039135861dc842e9abf11a440546c585261b12361c6bd05261b0a6a0c3c31a81355e26484bd098e12d46ab4d5d88120c2a6adc44d1801356603d807902bd355e61081929aab0bb417d4687871e1a1a6a9c38f0ca51d8e0a287629aa30dd41bd844b08d9353e64283789a030b2c6804d4784ca1bb265fc1471a8d1c36056806f197d096612c870c8d230e3c34845978b2e0bda6a6c5310a71352e1e083c5085d117e0a38388852f117c14b4d4982ae03626a3c15701ad35161a883889a870e141b582f89a830f1c2174d3f88ce128269ec593177d34ee16e8d28882f10a420b4d37823234dc2d34c8f964e323c58c4d3986aa207269bc457048934d616582c7070934ce17780d8990b0b2c22b83ca855b09c4642817d055934c622583889a5f0bb402882449a5b0bb417c4d2b889611c2694c3510709349e1e58d2586a22efa05cc0b902bd348e12e85f898972fa46254d218b260de268fc3df07ba2d4268ec1190489346e1ca85ae8e0b0e443824d198aa6017268bccef10b5337666e84d49a2b03c40af4d13977234465c2897912e20c4c4b94ba783a2216c5d382da9a1f0464121485b87ce216a686cb5f134a0c545a648bf917e22025f5c0f506e91e8e61b8beb03b5180634d85f187221e8a032c12b00c916d630085f10b6609342da45f184b209942f846018c0217e412585c09a171c1c13286ee9a131dbc2fc874504b2198a3b7c76f04ca0934335476f8ede092c34d4d07961210cc5834a27809e064246fca27121e066c46f4a27834a06645134d0186a6006a34ec7ab072a1a723cecd010f3934161ca87069a07014c0c74ced815e33b2280c3e5110214041fd4d01872a1a2267fc61f19fb0e542df4cfb872a17e267cc433168d33de5018433140133d6179838a99e3011c022824499df141c2a88bca99db01f40ed4ceb934e2504110896a99d30f941fd4ce782ae034a66ec54b00b933260b282ba885b10b41a14cbf867e0362605c1a518150cb61968bb8997702ac0ed497f92fe32ec12f825d0d3532ee2fc826b0cc525fe3c7875304ca19f24bec97f062625f2647c315130931261148cce985f05140a880d296c72d445b1831513512fbe0e88661174e22025e3c021007a220445f805c972f058409c4b13865a2f8252ec44301be080a458c16101a5148601e853f0a9215045d284eb09b6148210ac3bb076e08cc40280170429163e0a8858e830f109c65d40b38166061a27ac1ed09e915fe1e4857e908f11e4423446187a2118222ec3d508b91496114852490cf0f3c433489d87a631220cec3e50339212e011884a912f134415d4817822a205a3f3c19f0fcd223e23c8cbe8aaf0af42ab42db82d60b6a43ac3a5172d21ce52e81d1146921a60a2815101ad01ce0398405036d21761ec82ce908f0f245ce801b05ca0e2a415c481191d208603e807903bd207e1a7881d82520e7a187c409061d206e026815e902f060c121481387ca05e2407c3a9015a057a2d0c5a10795109618e83171625105e21283ca8653028c20b8328901712d425e84a089e30e9427846d7874e0e9436b47ff91420c5c45847ef86fe332a3dfc44b06d11ece226846c8d2f0f740d481728ce3047431844bf8452223a1fac2270ce10d86014807d178d03761f083e507c60d844348cc902ba0f941f1836110d2037440e8363105608a443a43638356331a1b0c3e307560f841b08195034a0fd40ae8c03003e047440d82cf0a9213ac1b18bf5108d0d8e0ae80f9003e300c1d383a5001e00ec00b817300b60eec1ee80bb06d20de4617436181ba0f8c1f2836106c612fc0ae821d102d12fe1f283e306c20d8c25f881307520e9c61b8057035219ce60182f8897f037410c815c86c30f8c1f283a506c2204c09084890d2d0d8644e83e307ca057407c811d097e20ac241868b0c8e0de40d4836105de207a25fc14d02ba0f941f1889d1042038408e80dd07c2131c25f84b702aa1ecc1ee87bf006205cc3ff81cb0352202c15c8439051e10cc33e82930ce51efe00f80f9029a055409c862501f606a427c881d09c633723d9c3e507c60e9c1d48ce886c70e9c1d4880e86c320740d6c1a9180503761f283e301ba333c41540dd912e0f8c1f283ab07620f841d383a5035a20841658bef06c60d841b5844b0fde206c1b4802701ba005c1678c2917ea14fc08e881d0f7e217406d8872835b225c1f28ce707b606b40ae803902e606a408e81af0f6506b667383db112e0f8c1f283e1035a21a40ae803902e606a4070801f032a207407e8cdd1847138c27c41ad912e0f8c1f282f1103a06b4601487390e6308a674c875186e205a673c81b02ba0eac1d880e1004e30a4167853f0ab20e441a54897912e0572407c85d186e203a44bc3e307ca204c08f8489074a1a5a410c3a70752208461b889699bb2fd401d805e90d30e9c1d487bf186e1eca409c3a7075221a461b8812984706b461148bf974a1382330c16b03a2) (ReplayFast.packedGroup 6 0x5f433681ff05262e341418299095a14d4291822e90ff04b41ab839c90b70f6c16a40c1947a29941408a728147028c060832890b311ec13e8242908b134415a47d78fae18b241ac49317f91f5e5e2868c8f772d141908b6887af0f5c1e983d916e11ede5df8b948e3320ac6818d0e89b319a421c417989b205e22b3c56701fe216442287d71b66222c15184c909720a941538889087210cc38f871903fe1c4a2b3c845001a36d43eb8835111621146d980730a1e13a4046800d10b61eec3db803d0acd216e3eb8835111621146d980730a16140c006885b110e21fa3ebc88b05460a9c1a6888303960c6c3eb4db583362222443c2f3110d36ce00681d1106936c612585e099bb02f466e4daf875203341a14dad86fe33326d5c12d01ed36a626884389b4f00bc35f4da5828e0aea6cfc161013604fa64ec165193911ae225836b08d504c60988d9e96f300a45bc4da382ca0aca6d0c49507960c041d044df8292225a24ec133093a0a32245c4df0915367e096801a915b00444564305869e34a46518387097611f40a78b9d07960c141d14499870e0e140ab84c30671125624a8499079530ae0088c2a9b3b00cc03f809e9b3700c40b94be9839e2092005c00b011d2de603f801a9013133c15a47bf803a0172193c3d508290296052832685b716241db8be882d705ac16d472f82ca1c32392c08910111be65bc81928dc311f41c5445388a2083a227c453089e132a057c0af03bd177e2248447099511ce1ee84728a5b2f6c24d8411051d0a0e12481ff053214b4141406383ea0ac2030c06300020182289c5130dca17640f486f88b771cbc2dd45d587da132a2e8c1af180514c639285de8a27144c0fa81eb0ba1144e37081ed0ba910d600d8b7d008e078220dc37b0f7e0dd20eac419086a144c0ea432788360c9c29881d4996332c405f4d99881a0c1a6cbcd3d1751365653a831d1501364e25e84b1087114c6298851499bb00fc21983cf034a33721f5c1d907d52abe54d8965062a2aba292c3d50a49351623c8d449a6f120469b4d2988f234a242ec02110b934e624a8d389a1f12046874d0387e2340a589c4091625223e089888e9b232c244ba832115ed363e06682f69883121c2448ac28e0b102418343eb808e0faa288c14f073d11961ec802718821192203c0ab01a50b6e203851105b5190e3828647071e190a382c3950e0915562aa82b09b1b23bc53f819f142115562aa843497c707445e343eb87d6063a5e3c19f178d0cce1998be28b37009c2cd486388ae218a6c5c781072a19e23ccc79907221a2a343c3950d0d362607a83789b0f06ec64f445981d6116239ec913017a25ea2ffc73d03ea17fa30dc61b0b99261e4c3831906460c7c5a04d8583d21a9a6c1c04102f535fe2d68ae9872a188a30dc5c50b910e3616e838c8bc3186c2f047af95ce2bbc1898ae88e5f1ebc397877e8e7b17fc0f4873c8e5f07a439745bb8b76181a5bac07b051d179e5838483161516ee30981eb0bcd014e25a8053187a16ea399c3950c6d16f63ab824d0ed916ee5ba839516e618da029c05316ea12f425a8395094e19640f4868080a72dd402984bd072a0e3c2dd85b90b5a207c2de45ef8bde183a30dc73303ea186a5bac053097a35fc2e08b7517fa1a7a6bfc4bd096a361c6bf8c3d094e360a6bfcd891afe1b7425a82b9028e202c26183911b0a34d41c48171089619a26c2c5a90f3234fc6c24d7f9b0e2dcc6bf87aa9b13361c36681e90d61361e02984bd096a129c3114d8588d219a26c1c73f1b0307a43c94d7f83da1ac26bec26506c9345e4148bc88b8b07ac2e24c1d85ba20aa431c0f506cd1ec63d888630c1a09942db486384ba097c2e047b18bf217d413585b28e671ccc3b4478583da1aa22ffc79103da1caa2fec1d11a2d17862fe85e10bfd1cce0f687168c3707a438c45e183d617822efc61b0bbd1c963d881f503da1c4230dc5f703d617d22f7c5ef03d6188230cc8630c360e3c2dd46098f1e0e541b245e98c3218242f446198c3207b40f487848c331c940fa87328c1318240f5861896eb19fc0f486568f1f35f45ba878f03d21cea5bacb75183935f66be861e86cb35fc1b285b703d616c26bfc67d0b7e07a432a4d7d96ea183269dc4c31a76105a39ac39507221cd26bac0eb06e535a62c98bc106e9359617080549ac30aec6abc1470485205600788149a83112c6004d21961627741148aea80a701bc0294cc98382022a032c12f00c92bc60d781ab04851a4645b8d2080d72efc13b4053896a2fdc02980d51a9201ac1a084c30be234d41c5838905ba0b946b08c2d06a60b5417e4053896a0d04261833f1a821a4466485f115e2339c1c5816f00a606c2578c4c9098e130c04c8093018e033c5ce8ca702be0e2417280f318591a4619f84b502de06a45fb8af08c031a443004af1868235046a584c30be209dc4158bbf02320fa41728af117c6355c2c980f51aea30b400d8c2f0115194e1c786948be3194c2f88691872a1a422f8c6530be235a2329cd65072a0e3c33d81eb0ca535966b483911ac935ee1f482ec9aef2cb42198b2a9ae30c544fa4d578eb235c46bb492b925610cc49646c38d861b2a205c0a900a9014e0298d5707d20b1c2178be3186e102c5df8ba901ea164c6168cb3003604bc045486787c6219a6bcc0f5071135de20581c89aeb)))) (q (q (ReplayFast.packedGroup 6 0x13446234701829e051c09e46f7816e2dda227cb7b18790e6645b859301e204321b3c4cb0732113c1b346ef825e3322376c8b906421f8a357c321062a22a231cc6ed0dde07ac36f40b99ab202e22d7c63903da16ba33ec727057117d668286448b6f17d433e40f381e607cc0f885b68cfb1d4c37b85f68beb19f42fa81f30dd919f60f881f50ba5188631081ef0f21181e0f88606832f065c32246418d020e443c445cd8c820e5438043f9991635741fc455f8772157a2dfc5cd03d21aba2ddc0f5177d14d60a484b503bd0ff61898afe87f32ee40ee43af87f21fe4128824b0ea50b1e03f8bd6832f16fc0f7867c81e716bc31f81f50c89035e67c8b44800b035c0028da3058e0014179843b01e619f41d781e30caa2fcc31940f3858e001403780d705e610ec1fe80f3032e3412079c06f05e610ec5ca80f317521802079c06f05e6340c5ca82f1047603cc6c843fd80de342c1338261106d0b1e002806f01ae0bcc68382c70eaa17e46d183fd04c2097437d43fd8cfe07c432342c7800a01bc663400581ae00b417980490a6a06ac00287690b76341c32d8d07003210ec1638d0f07fa310c07483ed19ee0bb408f8c8b06c916ee29a82f308761da40d58005058e180417185bb098611e440981dd02e2315a409c76905e610ec30445bb82260e241a985bb058e05c428c835e8ff3198c124867c8bd30d941c885e88ed30bcc06b853503561da421d86010a6a06ac06b82f3000a1da421d81130f3a0d4c1c487bb89660ad23b4cd0702e2202415982b5028e052425984b5048607842da876903da1d54237846d1a8a1dfe1ca8d528ed317e42da81ed0cae1c6e125871a8a6b00b429a47559a0e1bfe244848716d51bde0f786ee81af012401681af01ae01c2309c6130dee1bfa3a2cc8b17711bde0f7877e8dcb07cc0fa86f681af035c17987450dc903ce02483f117ea02ac153802d058e032c6ac815f003603cc28581cb0ad91d165fd8bf7039612d45de46e78d4a0e5431246e5835e09f206bc1af01ae1622335c35306f1035e0d7802d0092035c03846618dce07b42ed40d7835e09f40b282a100920edc5fa81af1a06001400c802d058e035c5fb84b30eaa09e40e68245018a345206bc1af0b120ee41db800500320bcc02481cb0cc232fc4348bf717f6059406b80ad096612c41768d791ac5198600280130a6b01240384525899e1fe21fec019002630921fcc7450cd609743b443af80de1912002c3af05e614940028489090628941d98a38800b0ebc1fe843307f20f4c0cb83e5000a0fea292c3af07fa10cc0cb83f907a61004002c5790a8e15c45d283fd058e0124016801b075e0fe41e9819705e60c8416783130a4a25244c98005011207444a84525858e0124016801b16f201f45198a5703a200121fec2c7009200b400d83af07f20f4c0cb82f3146e0f9429a86e507fa15c42bc85090a8e149433046e58912120c68383b316d914d61d782f3146e0f941fc83d3032e0fec2bc85470a6a19861e9899d004a0b3a29ac3af032e0bcc51b83e507f20f4c1fd85710a120b1c024802d003614965bc807d16b2198452f43f985e20fe41798b46836f07442028813000e06da1fcc3af032e10cc1e78bcf07ca0fec2b8850905e60bc402482c7005a006c1fc8b7900fa2cf43308a5287f310cc1e783e507f615c428489890a6a294c0448bdc876706bc66343af80920b1c016801b07660bcc1638049005a006c17883f905e60ebc1638049005a006c0cb88730a4a01bc305c639072a1b9a292c02d00e210ec0d78d070a4a0d9440486588a4b047c67b8c0d012a07321fcc08900fa2f721d9cb7d037a076a1d7c2c7009200b400d82f30876065c17883b3075e1eec4cd43af80fa33b41d743b385e606bc583843b07650f366d88364876734246878600875f21cc372419785e610ec0ca8589079a0f7460881970346066c51b8a39144a10cc5c68483135a009c16785410a86136c2be83f9075e0c9a0cbc2f3146a0bcc4578197160e06542c483dd16d62da460883bb079a0edc016804900e2182c5008027059e15142a1856b0afa2cac292822916ca118c1d9844304fa0c9c56d8c7917ee079c07a821318aa1c52305c2c70c16039c07280e904f209f43db8165101e0bb2608c2f105e62f3c0cd8b44979f0bc41798a2c971b00b41798049058e01c430580e904f21edc300460b981a32cc60a4519878a14622f5c2c705c6349a28ec51d0c1617aa393c14903c1182e0f281e30c1517ae2f581ef0e4d222e05680a706150d7e16382e302260e241af83ca88bf12cc22f4889812a30aa3ebc42300a519e60e78d028a5f1f5c33c41b9850214bc0dc4887956e120c55d48838156078241bc5f9072a19723dbc4811a3914660df842a8a171edc61b41f98a1614640fc47a7861a1b1c41b46cf803a3372363c7250ada0c2233ac36d11210a6e1bf83e30906110433a8009053633942a7417983a205e233ac44107aa0dfc241834b0ab21e9a336c4d7100d030e5e780c28bbb19b42ee81f50df919b60f881f30c1d17061b881068a6b074403944ad8d821b1c367428383a22202117c535050612b434d869f18f219fc60886750156077c0f081f10c8e06cc1174535895a1a6c34f85c103ea19fc5e286348a470e9c63444ad98b21a7a117c22f0bf10a6610d85f885072dcc34f422f82ea) (ReplayFast.packedGroup 6 0x1976089884688fb11f45bd426d84da09a432e4bff8546057a3e1c3cf033e0f943e14b83877e0bb23e2c19f0f8925f6172801a8c7f25f418d8b828c7718ec31f825f0c8d2fee54788f1033e284a5fac3d1097d2fce37081928f871f0c0304bdd87a60f3c54e4bd7902622c24aac955064629ba5e7c11f024223425e5c47b04811c6e23d82448c9b058c44b425984b21934132871a8c9b193432b488f88260f2a423c353070d0d7e423835f111d2ed603f833a8b7716ec5d44bb389762eca326c24d0c992ece209847a82b70fcc1e5414b8296056c0694bb19b2e30da5d0c5df18011be63f086f8973b033c063815e973733ec31d46f583ae0912128c2510de92e3600282f688032f542004b7d81ee006a291c52308fa0f2a2dec5bd0f252dee17183f28efb1df41c8852e96f30be417e833d186d25ce4bc831712e524fe6b889fe927b24f44a18313127d11fe1ca861488f711fc23d83ca96ef04c41d0440d881a132a5b5c483023a08ba4bdc977090625ea5b2c0f70e89295e0908a5696c712e4264843880cb01941474b4385660ad40a48c6095b706bc17e4aad985e2e5a552c981017a246252bc11f11ad28e60c88949146b1c140af4a3382a2052409e475d81d21d72105c20b079519f6267867c90bb0cec1a145458906151442e4a258bbe0f2a3e2c03d07ca1f12500c7e1032526b6074801a88d70f6c23548c1955a2a8450b823114d509662fc82590c95071e10281c7003522d6043815e916704c41cf48ab8386104a450c4950735226e0968dab17b2055c0c34893996a0d32446c6c7070d221615f82c315491d762288210890b12541d044618b261d7443b43ab825e04ac00d41a3890a11840d1858d09b60eaa347c38f072a1a3a027c32b186d012e027804b02bd212601f81a7109121461e88ba09093046c00f805e904f32bc08883688a4306941f285208fff00ac21e4085810a057a3fec16318891fae1858309081a0e7a06ec15f129210f2028c0dd00a11d9e06e87668bab03742ea445381ba114a05cc0dd01710d9e06e83668bbf03742ef46f981ba1be2228c0dd08a11fa606e8ca081df0374077476b81ba1daa3f2c0dd18b5167e06e859e891f037424747e181ba3082255c0dd095510f606e843c8fbf03745d844cb81ba132a0afc0dd02bd1f6e06e813508790a6e1e8829a8fb3047436bc3d90dad05e60708077858205a403b81788f970f0423845538aa605523e4c4390be11f061838d108f2b074421980728e63003c64446d7844230fa342c11f185108c61bf81550462332a263c02b020912de0078190875308cc13c43a780be057661180fa82ab0dfc5e5414d874a141a06ec14d01ba0c4418b87e5096e05543ff888d1b5e0bbc3e4889b104e21440d2815d11820f4424186d70f950e96274898e82bb1f241d383a51986057445a811d06fe1a3a0a6c3a50752053418340dd81ba1a1445540dd8fca037445584331091037606e87c105ea228206ec7e5098e1ffc06e82ef112503763f288ab079e0372263c1a5109112de26384b70871037601f87e501ba0fec36bc57909d2263c0ae4685863a0c5c442415582aa1fa418c88aa82ab0c8c18b87de829b0efc1d283a917fe2f9c1848685002a22cc5fa814d02aa0c8c3ed87eb0fc20f5414d87e482ab1fa43fe80f906ed0536342814d02aa0dc409d8731116a1b5c44d473182aa053409d83230fb61f8436bc37f0dad1a16342888d06461f62342c31d063e1fa2341c42705911676008859c8ca319442b9c3950e6115ae681882a88c7118c342838f0d05118e1c887948373110c1ea840508c6162c28480db037110062008113070d15162a285410ad6136c2b9499986462a7240dcba50fce08ac13b47998252106a343c6870f310146028881a816b02d400d4993813a02543634401870a20ac23c821083f3000400480fc80e707e40394215835208540b943ff99de0f9a1d5c40107560ffa4c7c01f19bd17561f485d485930b246464519859214624afc2c916f125461648da0892b0b2424a430585920c1226cc2c909b104c61648130886b0b2421a4949859231f245cc2c918851d66164875880cb0b24032412585920492457c2c91a7522a61648d6a882f0b2420b4873859232f2434c2c9190d204e1648cb2830f0b240c344278592109a3b5c2c90ed51e8e1648c2c8cd30b24334442b859210aa255c2c909551236164848c8e0b0b245cd458f8592163a363c2c91739006e164801a87970b241e540af97721b1c38280ae86df0dbc2fc46e587761b923aac49109410b6e0d582da8e8b0b245be46e58782353a309c47b1acd15fe23d857e8c0f02d46b245d78ada1e8a2d5c0ad176916a60b18c768b4b12d4640453784d20fdc29b45a3847e08f42598da48b430a240a28755051515be3a28cba8a3f01fc60f451d804e15bc16745138a3a144a212c95f152e0c8455841978c261b9430385d681e703cc0cb43c99826368c04f43c796c626645a1831b131d0f0e2128b2706222c621decbb30f950b2e0b0809b080d0986130826d0bf10b2616583bd1a6a0b2425d839b0b560b2c1de8d35059212ec1cd83950b450ef628f83c9077a0f1c1e185a1072a16a228fc38f07221692101c2810406147c60247f9824e0a221f3c3e71b051f8e0e481cc8f1309e460947698986077215bc163056d1d5625882b88e4f)) (q (ReplayFast.packedGroup 6 0xbe45ca8d03006a356c5d88d8704b70dec36a424d84b6173432184df0499173665c843b067a0be412d8d930b9a190c17282e30dc21b5c5f8803507721c1c606801b103e02543e047078032039463b46e196c632e4266848f087219fc40546d786f60f742af8173002200c449f467f88ce11a41e5425b91be211412d467b813a025445c4647862e2bd231ecafb064625c230acae7063a2bba308c1c30795177e0e2801a8417082c57b45ab869e0e0c204425586362bfa128c90b023a2772127c255049e09422cecbcf0e8d127e1888ab0881f103c24f459585ca0152130c26116f1162662e83ca89bf343c5dd84df04ad142e23d823e89ff277c57c8b110dae2b22130c2f917522e52126c64317361c641308647049a18f2130c26504c106365df8b95070a0e1c1f78a2683171c640c58d03031a045c37044f181da084a21ac37f07fd0e4e30885b907261852098c13118290fae00c8c2b02bd0e8e16e8c690bd5065e33d838f0cfd03760a78ca0819b223434340c982620e8a033c495073d011660180448093130c5d9404580ce09e40228da3009101c61db85948093011406480cd171a18ec0648045019a019c13c8a7a808b019c13c80c90052167402280479826027a022c04901ba03240148045086a10b42894045819200a402480dd00e2010c0238045177632e40cb40dd819200a40388047008610ec28980cb8396076a024c63b019200a4038806704f229fc539881514ea03240148071008e28440248a7710820fac4dd8027113a14fc2a484d709fe055453e8bd514ca08745e640678192019c0028d8f00ce0324014859d155e01c4382858904fa0372033c2a5019200a42ef80cd00ce032c06280930e0e2fdc3d18705096612d407784f104c61e9c2d5850b05ed1c1e13e863b14f5177e2ef80c9005201c42ce8705155e16262c488148c8b26f4549822114cd16260218163187a1fa42598cf104260eec2c445df819200a403880470b3a1c14557827d10b208f445c82130976205406481cb193d15be00d80ed81da31b2263c47d09190fae0148135026e1d9a0cbccf519650376064802900e2011c022859d0486330c63e40d18fbe0422064c5df032e0fac15084c700ce03740a780d1019231543ff40dd81a2032401580dc898f0fac0cb802b0b3a2abc61a8071098e01140218163182630f43f4827909661f8465e43eb8bbe0bd4622886b04ce1c1c4358c45032e00142ef8067067e16241dc83eb0ade19742638c89060e328c25d881e87d7177c38380d10192065c0158cc105b61f7c43483eb0399065e2ef82f50c8a09e40cb886b188a27c46d182668c8b27c45c446398c8a18e22b7c5f10ade3222646cbb9130d065e4f88c8d188a21ac0cb88090b9a1e740f9861693e3331c1bd493f86163442383cc4510d61c1c622886b0b3a001401684350986329a49ec93d127e0c6c19089f0991b21ac13c8c45000a20ac383c6190e0e190a5c4c5df05e62e22622c5df05ea1bea615c245025e22da204c409060d2ffe109828503992e26415868693332e24226895b81e203b45ff820e8de7164c1b9426184c2092c37946fb8df626644ad46fb863a0c7c4b3442598561092322c6fb03e2079c38845af8b5e19122efcc03171a3232206cd4b0bbd1026204840c84130824122471382c2311237dc75303c61c4a31dc25b0c7630a46a386fa999303a46c4496192c22aac18d8ab88cdf1f54190886e84cf1e746c581f10b99093e133824f0cdd31f62618434893b0fe424e4c2b98560c4c18d895a84a3094412a4c4981120732299c53317712286450834c893b1c9424e834c9143127445e435586aa228221ac59d155e10d42894c418382006a330c61f0cc11cee6208a7f09062a0a30fc61f03ce07cc2f6461f8e76079430f470783e61802330c6610e0d30b621381e0984f11ec45c4aaf8026309a435c3410b3a10ec17982f5067a07345dc8cb91b2633242688c47187a31f46318845005a0ecc0a38071194e1cc41e38c770c3221ac0f2873f071e1cda435c86b155e31246164cc988760cf40e68bb905ea0bcc644c27d1a22095c12d8c88998732e445c4ca1828e04e20dcc21f037114661dc85188dcb0f1437247e1806a3282329c06d00d2006a280c1750fc10b061ca865282d70b040b543fd833e1402105c3fd161104ae095820a997f21c443b4cb38c8618640f781e5196530862268c20997b33c41314cbb8e0a0902659c64f072a1ca2650c8bb077605ca646c96115320c8455c4c899056190a3c0c2650f01321e12f825d0d153206584831d15ed31f66638c308417082c1474c778c861734653838905ca3402636c0f102bd31a660a8412909f213c19087d098c311342394aed95da29cc0d2890291bf237c6c6425584aa1a02128c2510c91082e0e1820b0519316e363838898af072c603847298ab058409f4c3f8cd2223a465c6db10fe1b5218ac31511960c4c467431586420c544944c2d987e30b2621c37501de106a61fc42506262a12616c425185731b44b34c2984d6348a612c0d10192057a291c5230995308e26684a69843112c07b4c15810e0c2204bc091012e006a5bdcd5f16f530460ba818d0fc300343f04b7b9a7e19a2423c7b71a06169a136c3d10f89098e15287050036057c078824484ab1bf412a876c84b70984136825b04c619fa136c26d0bf1) (q (ReplayFast.packedGroup 6 0x26c36a4581872a1b72228c2eb039606a42c0827685d7319c6508451095200e44f780d519ce30bc19f8377101e0bac0b280d30b1e1b6a175c1a907be00e425681cd17720baa407c9bd11e2047431b44cb951a2a445438a8f05362a4a228cca10072319c4f78ce7185e11440b28c790572034c40784b1015207345dc846196ee1b6a228cca118ce06a444142eb8386328c5ea84610eb23214175882a881f114420784ca9107073406a833f177203546738377068209dc5d98461048a130c44185f099670e242f84ca3851a12ec44c4ca186f6319a49ec315023a24f203bc03d00ed323e19f8d2c991b0f940bd4c6781aa22445e8c1cd067e3232180c301009127161e3863f045224f2468cd77151523263db8caf05d90c5618a88c8819706a40654709938a1c244684b6f93420c8c5b74b4f950a0c4454442638816098a043c08706151f2e1db87ca89df13bc07d4b3784422cda473c8e711f10f5e1eb8bd1169e0f545a64bd1879e0f445a84b79926a08a446d4a0f941e27d258dcac11266066451d4adf8972319a507c22916a1262e4098bd08cdb19b42ab463f8c7e323a18fc31f13160c744d2431f86460c7c5a647658e2a1d940f58756917f1e8c6734827917e01820adc4bd02b5177e54f8a3f14d206e454e40f782ae03dc0584373941e287450f81b914190b1e21d8b1b04fa364c1b982c717aa164c57a833d035e2b7c17c87190bbe1182163cb1b04ee09f419e837b1b2632e41b981af15be06a401a87b7048a209c5c382c70e092c6e57a837b09a230f46064acd899a202c21c4ac396362b3411089e48bbf0b941718d2502e205bc61f85df0bd5247e0cf8ac290ef34e44a8482785f221dc5bc88271a5d239e47388f111f606e447648c9924a247c18d88c8991300641a98c5a880320ac200439d8fd60e7263ec8c3033e251a636c1e90e69033644e86e9019931a644882f8988f00bc0844c458a02064a3b6ca6514e608744dd424b84961db2095c0190256072249fc4b3127d30d61f882f896fb25245be452187a61482615cbd90db518be3178634982b300c17e4bd78e76089c2fc4b7596ea027a5e7c10109551ad635a85f8979b1c540f48756976b22743748c5a8c43081431047db82a61f6a290c0210a4106de0cd81b68dc32054370471997721c62383cbb90e0d23660948d9e8e27026c389435f87760d7a3edc1450fb5227e44f81b08a6b0ad429a82b281eb03d422b81de827f252409f47458206040400d425984b234240f685b48e53047c09088d88423084410780f11831077e3a2842703bd12ae0ba800d0955064602581908c97192c2fc466d8cda14fa37fc4b30e51179e37f85e693ab01a40c181150c0d175662d86c70ba9089e1138bb48c2318444ea4bc394e62a0c10f8a64844f089c4e482231525089e112822713792ede6be878e8c97193c135864a8d6b1ad41358628976b29cc5418229137510a62308376866b0b7c2148334935717ec3b281f50ead208641081df1466027a3c2c1f50f091c260cf89aa825f31745db814502a204bc11b805504c51886378801a8bbb1774310870897670bbc41540b585de02d41a14acf82fe2b3a434c17f10d12176177885c886b10d455a4b9b90d2064a19cc0b106712e26036865316cb06f457745d5896617524afc7350c3207b4300477f835e0112370c82912bd01be03780448bff29dc25645ef8cc616cc0f6864a86d30dcc57a83688b4317fc2f7429188560a4457744978b420a3c24b82108b4b04dc37041db83b616940ee47358e6a1dfc32b4b2385821b72552caa515152bfe1ac876895eb35d41bd435988560d64577c74503b52b3e0ec886893a327444f48b2f04422b3a573c6890b7207d429745218a42155a56fc37b06e603ac6064aaf8bfe173a413c3c110ee209a4f7cc2f13de2e5a53ec095013a006a53bc02f1792228c0738288944f2f2468b80e501ce2e7222cc035021e1162508c0350d7d274650889d104522b7a508c21d043e28124f8c87d181a0394122471b8abe1c6c13b476983b605440ab8b6484131da4104433185fa0cc417c49ef8202040c5eb49cd9a060be222cc1dd0856076c26184bd0e8a03a422c49cb8e8a077a2c0c5810d0d25e644e81090e0a03a412242098856076c0ab82090e8925be2c98bc106e519de34082930ced02d619d80b1816202d24adccbf0b2524fe25a83f28bab1ca41c4442f8baa10ba2c0c7b70b022efa44ec01119ad21ae6488b9108aa327a431c7050489131e25e84c6900b005c4024859978620723c1c78305261dd23bbc2930eed148e2598522903f2efc34345238976130c291458190c621c42c943e78b020f9a394c4bb09861314291471192b60842327c7110e52099432747e5890e12244d34301860211ea345ca73120602f44b746118c22089c10d89cc8c2327bc10c8ad2810b1f9430885888103020404245898fca162232fc68b0a5e097c32f47ff977207323f4cbdb0c8d103e143840e8f832c54591831316591e9e03c8bb48ecf23940e888ea893b022424e463d8c7a1d1e18f831d12f11c6664f88711b311c1e60c887118291b5e10f82291395191e36b831d0c8d1b86080813500a2006a36bcafb06222c0a2e6c357103909360d8824c89bf1a54130c38f0d3d093612682fd05f20cf46818b95084630e45bc85bb10d2311c2668d9304c2) (ReplayFast.packedGroup 6 0x2f3c6398aee84af025409b813502a600bc37480d113de09ea0dcca3d150206e4532404b989a010c0e58d9b0776012c5c88d17070212a43c4827304ae17745e180c10e9d012e2a2804b1a2e072c0178095187a1c1425984b1048a327c3f0404b8a8a054c0178d17026a04dc5e78c3d178a012c37484b111661e6a2a2cc0304fa18ec2a28153005e345c09a8137012a2f3c06886e904f5151631d827d1806011462680430396237c2f184c303ba12944778a8314fe151453a45e38cf627c20c8cbc3042e08942cf40439a2e025409b81350c0a178c0a9802f197232ec02180451806366c12683b70321010e2f1802f0c0a345c04a8cb9197604dc09a88450396054c32d804309562f3c07587df112209ea021c43b02a616640d880430ed6039419e80b88c0b32e42f1802f1a2e02546328605179e28d2302cc65197200bc13b827d035225e22f1cd9301d2072c0a9802f181a1afc09a809510d612ac2d28c9f0426325469b868e8b9307a439b44a5894a03a40a9802f181a1afc04a85a5080217a227ac6cb0f0a1722252c4a51a2d1306606827701ca0122252c513094a06a413b87b70bd1129612185a084f7191c640832f0fd507f611681fc82a702340a980ff16c6178c26084b9054e0a840e584a504f6168425c84c1094a0a8c1538853107e20b44218281037218143bc84f50e4109ee0e5808d02a603fc5b185e3054a0a8405d865b0972130425282a304f6214c41f882d1086087c66d427b8ace003413d885f10aa20bc5f18cd3035e1ed213dc567098212e4252827b001a20cc43c886517c6334c0d787b884f70a9c150827b107a087c3b2427b801a0a8c15381d105021c82127c2810e1d054e0a9802f049e00340ba8159054a1314150804504f6095c46f809318ed093e0a98b630bc6130425c82a5054e0a8428984a5049e20020a9ccd50e3a054c0ac84c50d0e0bc41c5415382b213040a984c506da0e241cf868e8e3b31ec00645e3899212e421c85e30766072c03782a51716003415182a70e3a1c7c42a886d10de20c439c88408e3f0a94150865a8e3b0a9415382a110ca0f3442145e3801a05d46268cd50361158e00682a3054a0a9c15085e10a62178c0e8883b105e20e421981ff0ee607a42b145e3854a0a8415385e1001a0ec40ff87b510c2217c1e7843307f90ec615182a705421c7c2f1871c875b0ec41d681a70f7915be43182450132339a129c5f90e92094c3ab40d9815603621c0c12710d60a22044c381011215ba43bc29b160908ee076823b116a006a3edc3ab18310956584825512e91e460b181030e8a04fe04a813e8a7b303c29e45238a460e122cfcae30b3e2b2c5388ae508661f6c56982ab0f22364c61884890f251e462cf8acb0fb62b4c53882ab09521e423edc84505660ad40a384b3048234222cfc77f12022b942cf8ae3079e21dc56c81ad0fb521de18e8ae48fb72884538843307fa072c0e88a468b3f2b94191896c80871cc4021800f0fb604dc2cf47e9835e0baa201c4050806296a3c0c405080629623a8c1a904f919b656088f90cda2aa2327c8750619090e25482430f42193c04e80950ea231c46538c5b12fa0d741a9875f0fd11d46638864f012a026c25482430f421a1c2348adf0c8e320436b832b0d1e025404e87a1092204a45ef85cd10ee006c61c893e818707d406180628daf0d0c247830a8c9f090c3d0863c856f1b5c56389e284870adc121865a8c430be419582fc84870adc3d08751095211a4638863b102e090c0c2848d094e188404e8095179e32ec5f5801a8c97192c327825f04ba195a310cc710f4205045c38103048218844b742438cf62e1c1214751856e197e32f8751190e1e023a8c5f904d61d423d0c4a907b629744f7836b10ea290c3808c7107121a3e34787a094bb0504521c037095128d64318276944b329c644897c93df027416a48a38f960f7451248838952129c3e583dd091921fe13b88a904f9211e175827c900b0eec1db88050d65042669e87b6812300d40b282a1108e1f7c08480910879211e01a80a7015202ac40989ad01d609e4423864281b3011406c47dd818e1f6c5ce4091808a024413c46af854211bc17540918202040c0b282a11026034c3ed8091146914ee357853b0fb9203e5a383171679176e1a085db0682346a1e6c3cd0a611f0e1108a5c81ef054407b471186262acc53581b9148516266058b1a88a30d3c36d43018e8a1a1a175c301185e0bac0d4845118aa041a228c9ef181a21f42c48c7918e211422c4c1cd13de11f624e887f0db511464f8827680930124122430188a20bac049809b0ec62f2407581a902e2072c1808c790e5e0e7436d430185f600bc45187311a9209dc4f888c918e20c0436d445185d6026c513440b904a0bea1f4c2e508150cce1f48332885308cc388440b8d8e102a175c2eb08a210a40b282b9096212cc63c8031013611f43b180d910260bec644888307430e8436d447d8126026c0b282b9096631e41bd82ef194e2c8a214c80f0ec6114417581a9013605c40e584a9085212b43e18a8a885321c42968289051e12c425e858908fa10a23e1c80f1aee06a405d87c2910702a40568b8311151f0e48c8b2d145227a4595811d0f85203e40782eb00620bbc0638093013612a4067845103520ddc07787a308161b1c591480f86f61146175845118f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2343df81cd09c2038c5d28b8b0456325a071cad7169a249401e87bf09c22e9444081cf003a038c03a8b410c42228224fc9f5035e24940d48a31153a06542b38b4d16a21fa4021898d01f702f402dc03d09061efc005c54b093d001e005805b000e0024277808e8017139c27284fb09da002c07d43d9817a267214ec3d9053912962ed85d8893f067c428429785020a5a23bc2c706850a5e14b87c28273058c09c429588ee0a5222fc72b0dfa0794307444596b62db418d899e8697177c5424347895205042e7423183560112001c891000625ac222845f13420b345cf899b05de0bd44c888cd0fde08c42ac894b0b160d1c4d38377094a1172001c00313220bbc4cd400388be22441668b9f04c2266c17a88cd00060d1e01b8941003e127a001c9a106fe0bd44668891134e0ddc0748c03032a000c090887d12ee21640d68725129625942fe8952800711041bf803f068e017c001834b0ab615342b08155132e252c252c487021e25da1a3c4e10ab20d1a22fc89106da0dac4a089a707aa266c17782f5119a007c08e845f06da25041b589a7094a08a44c144a588020dba22fc9a7128225ac675845e8943004c359449f86d62dbc17a80e106fe233408e849e888b110c22289a706d62682130c31704c1117e06f8443112908360a7814702ae03b411a8c190419080e11480df0886080a201cd29070a2efc44683870cba12cc25d807b00fa051c0ef86f884c30984191899484c3098418e8b3e84c32d5c448826113fa0dc41b68b5d059a22940218ba305ea0bbc4938b5306fe100c0908b010fd22fc2201c03309421e84201426196ae224401982cd08be2e8c17a82ef124e04743d0826109431a64182869488bf2d5c17a8927023a007c1778b531122117c5b0836b16ba03841bf849f81f613dc1a4445f88b62c94254845984521b02201c4a90c6d0d7e1e2835e81b3036462542c38ff61d72071c2c301c50ffe0098c88861f0f0418743eb8f661c6a1f3c35711350ed615283ea86ab00bc2d240f181e22ffa187c3bb06a90ba60a98a2685b30f9c16c420782de05c40e18759040e11ec1744125824a30ba174c17115e20f2c17488a8857f364c26684a108ce136213dc0ab1859086e05581868373282c0dc821a84af2f644a841b984ae06e446e426b834e1224090856484af272450481a504ae251450583cf0866281417789f909aa15d42be81cb136e101420a42579412282c36789f905de2812125c7cd0ae9086e18e89f6837327240228195035626c45058a0907ca0f3c21983fb0ae214245d281b7136e072c4a28321140a0bd44fb417b979a17ea0b6c6770ccd038e0b680e282d330dc11f415b8566117c15a4135904a2fca097c31d093d03960d78c128197076c060c1a9182502e65338a93043629ca021c153005e012c0b8803b008602e41b68d17026a02542d28c3d179e223449f80670d1d02e6017804302a6345c09a8137012a31cc2d2876b05f102c61388c13115a21f413887bb1975010e025803b02e2072c0a98107188e157409a8137182627bc07287df035206bc0ed80b08077012c0b88153018206bc01d8043020e311c2ae8135026e27bc07287df01630cc405c40438076012c06081a902e2072c12b84588077012c06081a902e2010c0e5802f00761294065856d08b2082421581dd19da09ec0a88b8b17b20c3c260403b809603040d781a9032a00ec47c8ac1143a02c41b8836d158a2afc24183d1088233cc42840b1953a155c40d853e807706e402580c1035206540e58153005e00ec50d80b1045609ac04a85a5154e0ffc097831d153504be1b6837f157902c613b80c0807706e402580c104ee06bc0d48171032a072c0a9802f045609ac09b809518e61d142d288a9016200ec097816907ca05ec15f850311ea0c740ad824a825f1c141da812f10c60dcc638871a876b0f1469c830d062e285a15fc153039609ac04a802f0b4a08ac1e7816907ca1f9c28385030a8e155c125812f087e115c442815b076a1014520426b93e231c42ff424b8396054c0178135012a1c1443180490966130c63887eb17420db42ef415b857e0b5c0e5802f079e21f404a812f087e0f1422b8d39089a0ed418687810536100a097c235046e22ec097815b193d06e602580c1035e23c40d48277151e284c11587e70a0e151c2ab8a8515160dc41b682ef0995030668b85dd0372092c0e582430bc62f043ab874f0182199c13585f88bc7178c0dc81cb0c09177602581b90bc6025409b813502a617741218c570f0518163fc860518ad178e0dc80370496151654882af863a2a120dcc1b9049602342a28a731526178c533821b095217ec3ab82af0e29178e0258171039600bc6d385e301d2012c0178c910426184c04a88ac8a8b00bc2a286bf0a8a12a4302c0e9009600bc3028c91042612b404a86128c0b012c0b881cb005e178e43e8135012a21ac5e78c5d184d15160e585450ff229da2a2c04b02a6151425484ad026a04dc04a85dd979e31cc3b581b08a8b092c0c884a90eb50e0611285f88373072c0dc827b1a2d095e0ee8b7308dd06e602581cb190615b41258171005e1afc08386e9111204d412189ef0fd62d3c32d846f03722a0a125c04b0396010c2528c830ada05c40178d17026a02541c08243135609ec37489ef04ae1fac1e182ab049619da13dc137005e) (ReplayFast.packedGroup 6 0x2340a981cb01fe200c41c885f03a2038a07dc00d011e1fc44178831043a07f2047c00d03a20a8c153808f0fee2154071c21d049d023e00682a5054e0a8415581770e2e08b43fa406b8802256a011c0550046119c448402380aa112c2248447089a0f1460183df114e06b4011889106e2017404780930ade09dc3978be100d5023e448837107be229c0d68039185e339c610898b07d5017604d8125172d008e01180550896112422681ad039a017424e839a80ef1f5c6d4405d80ea008c0a086da804701542258449089a0f14601819507be229c0d680390396010c3b4802301c6014c6d48077103a0254186805d011d01de6ce806b87361b6a011c1cb008601542258023180606541ef88a7035a038c03584ad1b3a24745158b35166627b45288179164d01ae1ef81ad0e020faa02ac3df08da081c601819507be229c0d6803900d622441b5837100aa10ac28c81bd03961754071892d07b2186202ac06b11220dc41b5843b040e03ec5fe87a10046300c0ca83df114e06b45b980e300aa05740e58d9d08260f2c1f08a0316ce28dc5ac8a5f003e038403b415d887624b455c816b133901ae44880fb07be229c0d6836b06e201ac0ae8519084e0f2c63882ef07e505761ef82bf17fa0572035cbfd00d50576601819502b9081e07d83df035a09ec5fe8c03032a0f7c45381ad112200dc1b58277177e0d040aec5f101c503ee44884bd035a12ec1ef80fb091a0fcc6018195114e0dac1b882ef011f280c4968b67011e28da0a6c03d042903ee1ef846c80bb217407b834280ab247449586c2804701740118a430cea32d402a8c170db501560118a430cea32d436d805d029a008c33a81c107be229c0d68039024e2e045c380fb0876364c14689ad05de015207dccb5029a008c52181c307be134c07d84bb098611ec161828d024e1b6a07dc023029a290c2698cb50382017444886db0e8a049c5c38b810376070c15183df114e06b4601887f194609dc143840f040e10ba011c15d029a06ec0e0805d180606541ef88a7035a00e40118493106a31c42548c2304e603ec62d85f111f109ce1b58d2a81f7050462d80fb01c609cc0b5c0bd0c3503ee2f889c6804701740ae83df114e06b4601802301f611ac0a0827f138e05ac4a1427f82820654139827f017a038a13fc11d0b5909ce4a6808f1345085600f811d074d03ee07d89c7128602f41a340fb8282065410a8985152228ac59a80fb1671085622c89a9158a05ae05e85ce804701740a0815d07be229c48e88db004624c42358b790d81008e1ef88a700ba233c011891d126603840b58bf5126905ae1ef88a711f2053448e81bb04fe356c23688ff087e087414a8d850b8d05760d683df114e300c0ca814d00ba224415187e906e20dac0718ce7068206ec0ae883518e232ca0aec3df114e300c02e889105461fa41b58cb5185e367c36d414d80ba073203ac37108dd002e01e898f0906002a02ec3df114e06b401c81cb0522017453b8075140e06b451d8ac10396298c0e883df114e24cc08e862680eb06b41ef88a700ba072c6018039029a01d4138809f105201ec24b414d835a0f7c453805d039621c401c82910546300c0ca80bb0fd222441b580e302ba05340b54179803e00f41f2817882d7236c4da89af17de27fa0a6c16b029a1d9c356414d803e0474030882709ce074427d814c82d719c4472415d97ce14b40a2870c829b30ec53040e391f2271c50e8abf011f007c01e811d131e03840ae4075852209fc0ca8d9d011e01d447c89c7148a2874558803d180a0e94287408f9b262dd203acaaf102a1f6a02ec03907be072c14887f9024e327c04d8c5d097612c425e84551b26010c1e58b9307e60bbc501892d157204741b24007969a2c6402e800701c601d40a68c9f09621c4c0478031153a33145c98d93141e16da047c7f914aa1ff40228273124a08ac119808f1461053602e814d15ae0a0c5a88593169611041eb82e900ea001c52a8b4d093e263454e8031012a085451883e50336074436f816b07f22d0224fcb1900ba038c174814d15ae164c1418b51169611044fa8b4d109613f42c8880c829b0ba403a800714aa017458c82810dd62a7424f81cd013617ca03ac14d05d201d224fc1e503de07cc387874b0e4e1d32174c0e313ea017458c821d141e2b5c141ccc5002622da03ac075124a01745a686a1034a2a720a6c05d008a038c4fa800700ba2c645a68925029a18a4312821d141e067c56b8cc5180e1284518414d81c627d408e892481c701745f88d1f01c6333c5a640e380ba2fc468f80071632087c56b804b0399023e13f87e70a0e14142a8850d180a2d0438c8b47064a0cac4038b3a8097012c04d887c800f017458c8b4d0396263403a8925000e2fc468f8a9d034a02f42ed808f043e2b5c402805b1461023e2e980910c720b2c3504007839627d44c68075124a007408e8a9d017a001a03ac04500bb053452a8283035e2494071801f035228c401e81950396263402e84e509da023c03a8b410c422ee20a6c1af124a038c5a681a9146200f454e819502990a0e0718b4d035228c40d78925007a2a740ca80bd131a072c52a814d829a0a0a071c1af124a2a744fa80e3017602f4021898c81c727d401a849f0e862d2c0d781a914620654071898d0086026c1748ada81c724945a683e5007a)) (q (ReplayFast.packedGroup 6 0x2dcc1d182a680cb019402240ab801a02ac06380c505f902ae0548c79039a02ac13b827d02de1d62055c1cd001a1134055834d130d02ae13d80ab085100360068c79089a072c078889106d609dc0868bbf0d1d00362268211001a08dc1198c03114e05bc0e683cd012634cc131437580de0bf216cc6350c56097c31442758a02063a0e3c87f07e6071c1e541e190b6004c13a4197832e0e441ca87868093164c40f403b848612a401d83dd0352043c6cd81408077012401d40d997020364519404996e607740f081cb170100ee5e283d709521e84638804905b22dcc637851302de0dd41ee8277007611c21bac44d14690b6604a8c49130d00ee2548bc50f420f5c638886305b2073463a803b1add0b663d081cb130e050420887430c9d012602482430f4212a45e283750282027404a81cb0d2e31d463882d9073228d216cc3dd1b3606541d98309064a09dc11582d906560fbe55c831d15310b6616c831d0cd90b6650a82d915290dd6254804907ae00d40218743039a21d439240498f420f5c0248043084901260a08095013a090c3d084a9178a0f740e5869718ea09dc38280490b260dd464d43e5937e270418989c6852b15b405741d783ae0a521ebc09b00de2e0445843cd818a01540d840d981b2010a1d8c99b086626721d7c23318210e9e07584ab183d0e961ee8c9a860b0c1416a438b806a1d0a194c3d3059d0b2e018809e836b0f3c02581b4824f0984686412584c22da2089c127027903be3c1875a80c7018c6a68328805700ac07740b382261e8a015c02b008a02ac6b983410da2049405980ab005601146b9862d020e0aa40f8827d0b39049601586e3015601146b986a2805703bc05582cb02c2026c092802b172d0b2e31683950da503be35588d90e5902ce05985730a5d00ae068802b005e034a059c2cb00de368c0b280ab01a631e4357827901661e8c077881e86e70e543cf42cb8e4601bc16586c8841b201c01f8d1883130624657400d801a08321b3c00d0805034600680d08477003411d4081801a02021aac00d11450d1e00687e8864f00343ee4311801a148a175c00d0dad0ba600682ea859300341aa42c3801a16aa15fc00d09e103b600680ec857b003420442b9801a1032153c00d18850a960068c24854700345d042a1801a2e7214ac00d147101460068050852300342294289801a0d9a077c00d01dd0a1e006848e84ff00342c14273801a10f20afc00d02bd093e64c834f0a21092e04d8da3008a02445564217801a02040e44215843a087c0dc420b802200640fe42078022081a0acc1a902e205bc0ac420780322d920fec869059102ce0b280b3096a0ae20e8c0e90959066e05c85f8833307341a684248097065402281d1009606540cd81a50332300c517419b809606540fe819b1806238a0fec1951806248a0e8c04b063a1622025c195040e300c604804b063a2b02025c207032a300c604819f143a07f40ca81d10e123134103819f0396012c1b98bfa83a3081c0ca8c031812155c2a1857d033e08540e8820b128e072c50e8bfb141a08a4202846507ee0c9a105c207032a300c604819f041508561038195180630240cf83dd1b3631f4105c3211439081e0ca8c0311e60c7447c41fd864231f20e8c8fb123e287a0dbc1a9100a05ca0c1c825177e30da058ca9901ae2c54626803507ba074457b81b70556113445d8b8b0162052c438843b0f15052e3ac81830295074656d8c4c836f2b5457b82ab042e10ec01a8753016234220b5c31d06222d620aec9eb137a05ac4f289ed086627a40db88d7034a074449d86cf02b907464f683cf02d6279417781cb13ce26cc26a8405049506de0b582f513c9064667481798ae205de2848ba5036d05ae18e89ec82bb0bbc4f3415983760a420a5c1c30382309a074c1bb0512054429e40ad82fe2bba02ac0e900620364409815702a2308404d80ad018e029c1a0814b112201541b5858f0fd6098418b86d908662aaa0a9cbf91801052e56d8cc481d3003406280c705d6305206cc00d0062204c07480c5018e029c0a4814b02a60bac0b983b701b2211c5fb8279096615ba0a9c14b018e313401b8ada829702ac018881301d202a406280ad018e029c0a482b3029606c40b9863b18060ee4445820a8297052c65d840a8297003425984bb07de28045d48d548173064405c40ff956e29ec55d83f5138503ee0f680a1017d038e211842c811f0f7c162400d811e300c0478cd5001a05d40ac84c503620bc41c580e3099212e415382a10f91038e38f8cd51081023e00682a3054a023c66a884101c603fc3e8883f02a6072c11687f3105a086442182810e81038e0478567011a213a047ccd501c6052c046815301fe072c26484b9054a0a9c15084390bc214c407d808f0fe2088c41840fb801a2194116885681c7052c046815301fe072c0718341013603ec15282a110ca21ec21983ae82970a9c151814b069a14ec2b3414b854a0a8432d815d0176052c071800d033620c43ea879510dd05760a58b630542159c15282a7079a19ba0a5c56702961f3c190883a8297052c0d78cd28297132425c80e3087200340e883e50ace0f4c15e82a3054a0a9c150814b0a620ec42f081ff02ba1eb43e387b5104616120aec4c90972038c21c8567001a2f1c05e80ff0ac5038e2b386ed109a21e400682a3054e) (q (ReplayFast.packedGroup 6 0x320c0de80ec854f1bfc2ea83ff06a21a0a001c00313490a962438380845b08b430840e381c6014a150c7d718dd09a613483f70a6e0ac4257848a827b1b9c01d82a08253058c09485a904de04f2150c649072a0552117c22f0cad0a7e449872484df026c021425d89120552129c2291371087e10a86448373094c0dc815d043e274a129c25315a208a42cf4253843a2cda124c2530b7a092412f8770822f126c45540ad822e1652007c00f015908b614282b6845711e41af41e186d6078210cc2b9079508065de8820836f01bc64741a3801e0fa2017c02f064d06764d28003063d0556352803b0e15053603786e0829718d412e86cc823f055c37a410b9826041a07fc7330db903e618a81a5024d036e2e8889101b60dc41b682f505e22c745978b2d16520a6c59540db85ea036c0ae82f50876234434d811f15d5038624c88af06a60ce206dcaeb09122caa000c3ef1806000444883ee8003036c07f88f70002270c07c8abb07de0dac55a80e1032a053450c40db87de06b407f8001138629ec15080da81ff0fbc17881ab01fb03e455d83ef06d62ad4551837f0002270c0708a1902aa153c26e834881f3116c00089c301f2300c07e88f7021606a455b800b143103f600085d101fd03e600089c31532009c17e802d156e120c194814b0a8229b426d80f9036e28640258850800300041ef803505aa00041ef8bf1032a068c0ce8a19157203f455d836d156a110422e858d09b6214455b41a381fa221a0cec00107be03f455d810f021729ec24381a30bf1000600082fc81fb03f401b8a9881fb000416682fc80032adc3bf8a7b021631340ca81ab143203f454c819d0ae22e941008001191a08ac1168b8b14d908063bf8a7b021631340d58a19156e03f454c81f9853e067207ec10b189a06ac50c81950efe29ec099837105e229b407e8aa3045a10d2085c77f14f6042c55d81a3844a2a2a085cab7199e2aea057c0af103103f6075844b021503e61fa8a7a81b723dc08d8a6d0432037c0ca8ab701f2122413785270a52036c2bb83ad040103e60fc8a19034600e41ef8ab711ee046c00f8a6d0432037c115889101fa13e42718849154620940fc8a19003e29b406f811b043203f427c84e310922a8c1f8856101f212241cb837d186e175c19b8acf07ce1c920d1cab714da086406f81a3153107e655b8a6d045a08640ca811f091209bc293852b174a13f40fc8c8c854303e407f8d5b0076202454582230d6909463948250853f31fc194428f9582120c5624285844a088c0dc427b9b462d0c12c41eb80920be2015c02b0d1207ac297402b80562b9a131c7a3080d09362e586c903ea1b4211bc261140d08d625687ae8443015c17c42118cb609dc31e8be70c8d083e32d8277032501060208553131d081613a804a838f0e6c40e8d9c8223044445f41c380de0ba46014183986e0e0c0c14137832e18040fa861881a300bc09b8bcf01a1068e1e98684833310cc1304193832624e419189e08327064c4eb831d13c1064e0c989db062e27820c9c9dd13be0bbc03f89d903320c244f0832505ea23540c988068333277417789d913be0bd446a803f13c20664192829f0327135c0c9419980fe277401981991b3a04a43d082ef13be2f843f583b9058a0c141b581b9090632a434f419993ba0bbc4ef803306820cfc4dd8be113c20ee421983050c01064e2b888671375062e6428bca8227058c089416b877a36b20a5c4430442166a09fcc03008a2732044c24702d632e46c9818b102e05c40b789490112327c0a5828c8113091c0b58cb90316205c0b78089048232ec0a3813e8113062c0b582470682193421d8cb9189e1ec4325808905de365c01d8d5b0b26065c12381e909961cec691816c8113091c0c5816b1972365c218864d08760cf4627816f102e00ec44f81ab03262bc411f867b0032051c0ab8d5b033207341098089078e10fc093863f044a068a052c0a508c5064e123816f035622e432d416997520bb41f681688317091c326865a82d7319431d415f96f631ba09aca9d062e2a5a099c3710749002e0cf800a821700d4239803b021502ce6738117016502ae3b087770f1902765f287ea809301241a08d930062027c03d807f18d60e8203ec1a91a050126177807d18ca025404e81cb04ee09f465c803b1b2606a44318d5b193e0b1c024407d867a0bbc179824d186a30dc09a801100f201f403f80951b2602ac5d78ba9177e062c22b8132826b0d04165833d05de0bcc1268c39186a30dc53e8993013a16ec65c8d93071204d45ca835f06ba02bc0e5813382e230fa076c519184d03261ec8ab8818b05ac40740ab868220540c9842310522e6a032c7850b89004e2fc838f0d7100361ee844d001a05140a380130926084c3e9801904f6317c0328013089a124c107859318f200ec1a080aa802700340a28c7900760d040098277114e03540e5828f0b2602ae5df8601032e0dbc46886c5072a18ba009c0ab0026129c63c84b5096600340a28147054a05240628c7902de09f2062c277040a2dfc2268c41038e070c17383ca802702ac0068145028e0a8422685930426083c3e98013002e09ec1a680c9130e0bbc2d3868e815700340a2814700cb0a840e6400d889a00ec00680ab133203b415f8429046e08d4249815f076a0a140998065185e2f24018826308e2) (ReplayFast.packedGroup 6 0x1d7c1aa405583520ea2028c07f019900f60b7817102fa03b2006c02f00de015400682bf000900360378055005e0144448806100ba000404d86e7007a0ddc495800c80c301bc017805500a2246404d8061000a22441b584a9038624bc360822512150186017806f057d017601780d7059a017202ac02f00de015417e405d80de00bc17e4055980600f402e8061001b00bc02883db007a01bc6a480910352015464e83eb18e2003444c4091805e014404d806f068209443194061980600f402e802f00020b3406b806f068202ec1a382510d360184272851b0cc607ec12f8d20807b00bc16680d700a2026c01b83470952368c01e81cb0bfd0176601805d068e00bc0008d7719ee179c68382230bf10176028802f0002026442d836b07b6024c04d8d7700ba33dc08e84330c52008c1118b0880bb00bc03782fb0ec604943f582df05ba095c347405180de0354017c02f00ba2f42017c051005e11bc063809b019e0b9c02e83dd1aa10146063809b019e0b9c017805d04b500be017809104fa31c40d48091005e09dc254800d00de01441224091812200bc31d80a7012200bc31d84a900ba02a42348d9b0c7902a6017834104cd029e02e8d948123024425483dd015202cc0538d3108e1029e054806f012205bc25483dd03620cfc2338d43144a086c08780a701261c1c37740a980de0cfc02e889e812312a4223809107ba086a048c06f03620cfc0c1805d00de0be2028c115022100be6d18c7902ca0174037802f05d21abc03882f9180206a40b78091036e005400b80a901a601442af833f00e201740db80150616005c6008731061e106a048cd450456024c673402f84f2024463c846f005e190c08c8d4518010246017824b012201741bd86a2821f2ec4412402f80ba01bc1a0819500960cfc6d18279046608e408780c7005e35cc04c8195039605cc66283b917c204c4003813b029632b459a414b8296236c47589351252080c47f414b834a00845b88237053a2b8209dc8e707ca2b143ec8a6e826309840988b4f0e220d2a098c1a508661af40a58313122e085447e410f8096065402e806f17a6273202dc19f00b50176671813d02620174177806f05d204ec0d8889100720f7c32e810f102635cc03a413b80ba12a2098c05d09520432059c06f0165043665584de80bb017401b83db05de0cfc037889105a60dac09d8c03035a008c086813102a311b418786da82630d0463c800d08ce09dc10d882b0be20c5c460410d80de021c63c8277105635b4098810c810f157c0388307010e019a09dc1611ae6026c0a8813a80bb01bc17783db112200e41b58c030362043c01b805d068205dc06380cf03960acc0c885f1030e2ef40bf826308ce2c4c46541918b3a18ba0bbc05d00de30bc0bb810d821a1a3a0bbcc2b08d9043e1c3836719cd01d622886d4807b00f4575810f01b62464090869f090e01d4597410f807a2bac21d88d1101225fa01ecb2d16560f3c06d891907be043c00088d11452038401e8ce9149e15e40e584e913022a943df415f99a22b7207ec4951165038621983cf0321035e6718004816300d44d640058876000406b80b1168a00145a283cf168d001600281cf01fa2bdc0008b15055603843a982ad1a11001617b8001000a17d40d2892081fb06bc0d4892107fa28b2066c26f183d02c600080d7168e03340ca8b4506ea02c415480fd035e06a44908a2d02be294c0e58989017a33fa0afc1f702ee145a07ec37500022bdc07e815f124202f44c48043162a0ae407085ee82bf2bdc1ba800105b60ad4159832704b103f657b83750bee038458a40b1962a033400083750a622d145a383cf01ae038457b81af0352248451680b113e6007c07e81cb14a605dc202857b082903f64908b45168e0f3c06b8989017a1f12058c9210002035c5a28375008602c44c48bed169202f413640e1844a088c5a480b113e5033617b80011a06012c06b85f4817310ec06683df114e057c44880b9007208c4022806f05e2179c07e81a30f1e2c2c57e8b0716120d6443b40cd82be0f7c45385e71012304c36e40b982be0f7c45380390876036c07080b9019a0a7c1428d070f39033607082f10072033205cc73b0bf2089c35f80b881c300041ef88a702be036c21d81cb00720bc40e882a51a0e09545dc80e10c010a96142829f8bce17e20e8c3df114e0bc40af80db03960db414f8255054a11120afc89107be0dc416c815f0396036c0a083210f66157c0e882ec8643057c0e58371028210ec16c836306d60f7c2338c7116e60bc403783f3053e0f2c4b0851900c9057e16c836307be0c840af8467085601bc304800086430d8c1b5837107be00e43d9855f0ed20bb61ef82d906d60bc4037843b06220bb216cc3df114e0dac609880902b62c8a164c0350dd10996524894f064229320d1c65b1906179c3c7414b958608542cf8229139d025e35a82d904ca052a028c2c9012e068c3cc805085971ecc2af82ca853f14cc14f43278966355a184c46d095a1124146430595d2170a176c5e900010b9e01a82728597142c32d42bf863a24b215cc921023627ca062c343018907ae0f582fc826b0f746cd412f825e04d215bc92b017a0ec2032c4f500ca16fa13dc48d099e128a072c045035e06ac072880905660ad40a384b315e209ec67a8b2284f72c2c13d800081db)))) (q (q (ReplayFast.packedGroup 6 0x1d40d840af81de05e408c8cb70362045c6c98825015e0be41ef812d0b3a0614235813e830b021c1bb412d86da0e7c0968c0c82f3045c0448a8102ef0c8c4ab407580ea0be2048ccb701de06c408b8cb91b26134404885e5057636a428081471aba005400c827f181a356c2ce813f8e7618d208cc11711221bea08bc13f01de10ec17c80770fae04ac0bb81b1104a06140b88d9702322efc0c58179022d05de077813f00ee04ac0bb82f90876261c195819701db362c32881e901d9065e115843a82ef01dc13b8bbf0fae31bc6a0413f88760bbc03b813f02cf20ac095413f912201dc65b80ef1972364c13b865b036202a4057824f025502a6054897306322c0a077c0ef017504ae0cb8c6d02fd02ee6d48057035e01b404b80ba81eb1cec34f40ef997210ec25a8421083a0bcc0d781ab02e20bd403686690fae03bc07a8cf50622051c1ad8897042103d620f841d035e00b40b8843b00da1f5c0348d930d0e07341968845025604fc5bd8c41095903be65c89f1047e3584372865f1731038e65b80f50ffe038c07a81e281c710ec0718167009203bc0e58195035206d20b3ccb70ffe049a077ccb71772059c03b82a101c62f9c5f0805110e2157c16380ee82cf03d44b28323158103d621d80e3009206bc0f240e3996e038c1308bb9194a32dc07182611772079c0b7817103de19341218245121e29fc4bb8a4b00862f840c980510abe007c588817702ce08a45868ac901ea05ea122c08903df32dc0718261177205bc0e6816180fe027a071c43b161e2b041508161134a038c03b8051011210e40db84ac82c32b040f38933161e02f4560807702c1079e21d806d032a0bd417981e7029a0c7a0f3c12706c208c40da41e599720be465b8d93006606540e581a9112206d40b98be700fe2f9438c8c650b9a325451a41b584c22b045aa8a6316be2e9c51d417985e60bbc68180758656013c5df85bb0902026c0f5807505860a243eb86fa80eb0cac04d804f177e133431e808900e90236046800d02f22e3453a4179801a023405d81cb15f62be41798af307c6292453a8231144605e40da40bb8c7a0236049800d9222003418b8908801b079c482890b011a231448783df058a02ec486836b1226120c0f781cb00722c4c0b9807f0f4223bc1e482010e7e360400640bb811a231448581e7120a072c177890703de00e41a2837f062e2424589817300fe1e8444688ef0792080405d85c90c81023604681e483df010c0f241e7863a24420f2c3231189078e130800306322d7a0ebc16f03f9028e16b80a2836f05bc378809e83370a1c33f4191813627ea00bc0b315d9003e00b800e80a7014c037418383ae063a0bbc3d5097d059e1148296827f2a24548831b12b1034e39d819a819f1f944bd40c580a200bc21980bd130901be06780d318ca04fc03780c50122300c6ad82c70d4504fe06780c501a636a420e8c63028e05142688c6504f232e46c98245049609d2037c0cf018a034c6d4841d18c605142688c6504f2364c025806f0466092a067c183019e06dc0f381e502ed034e13e80c5819e03140f2813c818b034c09f815503222114062413f827e176c0db413f827e012a069c0cf0552078c2ed8166819f033c305804b01a6182c6c981ef09a2319463188451b5201bc0a283af083a092e00a814b1ac507be30581ef0d5200ec12540d381a6182c0f98655072a060a069c0d3030503861ca80e0819f033c069c39501a5083612b85f51806072c468805108662c644c28025008a00bc05e863f10222ee459083250419095e01781a500a107de67d81f681db095c07641b7872a06da12fc09b0001096e04d80e305ba1e9a12cc56d01350036006830484af003423f4137801a04da071c00d01c5071e00681c6849b00341264255801a0e9a125c00d08bd08de00684a48457003423b4065801a0192021c00d008505ee006817a844b00341754223801a182210dc00d04b10816006885c816b003405a4203801a2eda0fdc00d0b4107de00685ee83a300346bf41c3801a257a0dbc00d0b5d068e006851e833f00341c94191801a187a0c1c00d0cc105fe006861882ef003467e40f3801a03ca0b9c00d1b39059e006851282cb00342984161801a1ec20a5c00d102904ee00683648263003430b4115801a16d2088c00d1051027e006809e821f00340b340ed801a16e2070c00d0b65036e006860281af00342e140d5801a172a069c00d0b61033e00685ec819b003431140c7801a16b2062c00d0c1902ee006861c8173003406240b380a2069c01740a9864625ca053c28114d1026606d815d14262a3c5398a85004e07e2049c2f50171011e1868986805f24740178323118d00be48e802f062e245a017c093120600c40288919005e01fc4788047013e10cc044897e8127024c0e588e88127024c4708099123a014407088f0812706b4049409b805e0d0a04cc1951806024e48a831d123902466c98bfc80df364c102405180a20c8c59a40518122260c049805102ba026403780db123604746ce87a10d1a0ddc34c834f02190266048898301262cac028815d00de036c48d811d1b3a1e841778b1f0066216c380836b070e2cc41bf86948127098459a406f80de2c5a048c02f165501be18e8b3480db090c0868045197201b421d808905ea0bcc65380950c7901861148b1080bb) (q (ReplayFast.packedGroup 6 0xf040ef809305f60b8c0e1400f891a223a003c00f00d6008c0248171039600c40218007005e00f403b801102ca080c30a402f802205740d481af04e20824017811d0275001e0078023000e185403b8248800f003c0358023009206a40d78051000e00ba03bc00f004600c41e4807f0785001e00384330105001e00385211455003e008806b0092007c0e5803101fe025400780cb187a12cc03b408380221a7203bca250385003e07f809500d6012400f81cb006201dc039856d001e006c4a480ab06ae0e7203bc0ff0046007c0e587f90086356c1bd406b8012008c157802300f6010c01989bf043a08a45348d5b153d008e011800105de008c00f81cb008601dc1bb806b007e01ee2fc83950ccd01de024817105de007c011806d012600c4021836b1ab630042af80f7089234a40e38bdb067612d403b809502a101de018804301ee027c3808c3d16fa275443f865b0eda0dba036c01104bd008e00880930092007c0e58031008601b403b856d0136008c0b88d5b01d22bfc0d4817d04a2196c0b68aea80ef01b400f836b0086300422481c700ee1c0436d4077802201b400f8c011a8a070a03ac01102b6070a039c01103f501b6008801f00860ddc03681c300e600440fb40738022012400f835300da014c04981cb0062010c03982ef0136096c03586c7003608b40d6860680e70044024817100da072c018804313a207ec035859305c60b9408981b707560212036c0490396003c0118093059a05c4021806d05f601d40d4817d00e6196c107808d16d62c1a03ac1cb0ada007c018851903ba33b41538d7a80e706a40be865b161501b6008825880bf004404d405b8b3a03d2024c135003e010c601837a807f191410f82530b3d00a6382823c803f00a400f8039807611ba00fc03900520f74018809f007e007c23884490022129c5fe847500c9007e6308569003e12b201fc03102c222441e14039806200fc0b080290092318404780390012072c3fc831d0eea029c51f4049807e00c401d8160807f023c097403991221512019c31d001100a625483730d1900960f680d48047076c0d4853480430044133401f88de007626788828013002447c8231143a002447c8093003e010c4b38a9d004a1dfc0108a808013007c00e8037001100761478009003e010c4b38ac1003a2a040d68023143a2b1402d80290191007600f804312ce007456081a7006604cc562812119c200e2019c01f14de00dc14c8ac4803f007c019800911f1007e00f89c7006623e401181ad15822b140058a1c803f00cc47c8009003e00e655482ef0001007e56089c7006623e4540811b003e09ac0d3869319c22f742708ac509ae33346d6837d03c22afa019c093153a271c01380450efe2a040d58a1d004307e456040098012010c37d4009938e047454e802100720b3c0198549155213ac560800900be065402581a7172a2a041198a6f01be1472004ca9d023a002428e403997ba2b02019c2d7044100a602b8c0303620bbc04140118022300c0248039002210940378727006601240148039015100a60088029007e069c12e403f8052012401c8011086200fc13080031582068405e8236807f00e409340298072012401f80290629012665b8bb9039a00e601c803f8022011201cc02903d500ce008827c80530044601401980fe09540d1809d065e0342008c011003200a4019806d006205c416a81ea8067006463586d48053006400881af112207aa00cc011008600cc01c8019002231ac0d781ab02e2194c422809900da2f5c3d9807b061100660088033005200640d7806d013d00e601980110fae10e403b8c6b035e024c03681b7029a025c11a40338022072c01981a90b3210ec024803f00ee059c13b4033807200fc008843b0fae00cc0e58201009201dc635807308d601ac116817a80e710ec008804900ee32e41c2812a807f004401c8c6b1b2600fc2ce8cb705a2072c4228bd708d61ecc043828b02da2a4418b8a88807f004401c803318d6364c01f814b02e6118201fc43b002200e40198c6b19723194380804905a2072c0d48277012a0fac431806b06ed00e60f58011802200fc0ac8727197206a42cc8bbb04ee047c2c9881f002200fc0d48bbb0e4e31640b8815707d600e4163403f80221c9c628865b007e003403a80390022073c0ca84311a2232dc5dc82650e8e2bec4b880bd00e501d601c8011196e01d45dc859903522e640088cb700ea2ee42cc817d0e4e196a03ac039084900fe0088423017500e60088039011231642118cb90416329c086401181c603bc08b801100ea00fc47c808901072aa40ca81a91122008c50e8ac507a2120c005816b138e0db455f403f810601d408b843b01c600fc1f18bab01c60f8c044831b15410226177843a807f065407183cf08620fec2bc84e90ae2135c21d807505de045c0778323118625746d6803f12c6263c33a893680eb01d4041ccb70ffd01d608b84248023004408b80750e76020c0448acd0db9020e5408957063629e203ac0ef00ea0be44488011022e364c01b836b0b3a0e6c3188089015101d621d8011022e0bbc212401181de06c465c8d93087632dc0488075007613341128501057a004400a8083188a043c11d816918d213340cd875480eb02bc65b843b05fe03bc0d8811700ea2ecc0ba80a50e6901d6057843b01de) (ReplayFast.packedGroup 6 0x9f456d805180f600b2008c011001d00a6028802880f301e4014405b80b600a202bc057005101be0e7806e8143075c0144065839e019204fc2a7005101f60e7807c813b073c62f409b82b200a204cc1cf042d025e1038028809b073c0264047839e011a021c1cf0085025628c80288127322c0144053839e014a01bc1cf006d02461568028811f0604014408d837e00a2045c1bd005102260ec8028810f073c0e4408582fa00a2041c02f032501ee310805e80eb1df40cf81f500d501ce00c8c1480d3012c09e403d98a600a200fc67d0051002600380a1007a00ec00781b3003e07b40e980090a2a13cc19180be807b18dc0948698805f04740064029805e00a439f402f805e00ec1ca8626805f00ec3584029872a1962009c029072a18ac01d8680800f031c01d80d6800317e4070807b007600bc0038837000200f42fc86a700d2028420c832303aa15540ba8013048e343c32d40698832028407d8cb109e612242c3843680c700640d840018002001e003803b02521d82003c6c100921aea000c02f106e07d40318001000e017c05b803b0952015c35b4007906e00bc0fa86c10cce0e540034063906e00bc0fa85f900f600bc254845b04d204f202dc67f0506062202bc46908ce061a028c1bb001d00be2fc8395005d01262488bfc801b0064006402d80061092014c79300761b3200cc019076600a400280930c7900a602d8051000a00641ee83b3012600b41b180290cb620245a18d410abe012400082f306220b02014cd0f047a142c014814f02ae0efc1e281c500ae022a02dc00500320f741d98093005a11346638d5b00d211c440481cd0cb61d646b44051803200b40288cc480af0f2c181805f0b2d014602881ab00320f741d9809700760b2a028c06900320ecc016880907ba350403880fd0f5100961fb81b88033014402b801904621dfc5a18c130ca22f5c012806a80a3015c00c877f17ae0144121806b026207d46c5405784620064508802d0efe0114164889d02e2042c06980ed0a32175434340198126003c00c804500d2015c05881c10de5015e007801904621dfc069805701d6324c02d8b4300e9016e11880050126196c0268c8b1a25015e02282310efe30345c48243182601ca00cc00f00ae024c1bc800504621dfc11680d30bf2033c00c866b19260d5c0218b431916196c45e8b8480331dfc069822d008a08c40498b89007a202400c805a80af003c049802d199201140348c410d21006639d80730b460124241839509fd003e00281cc800f021c04180090076003c0008063021a001c3c982b10a7213cc13b83230cca03ec06189570f2e1cfc02b82dd19161bdc00c859c800f00ec0868001000e17e401d879f021a018c3b88001010e1dec0ff808514ca09e404489b904de2552044c11d035e23b2042c7ed19b2100464882ef06f1001e227800700bd018e041803b010e02240318793055a055402c83910f4a003c60e808480c7003c0868c1d1056018c3cb4089810600ec04380090e7e028404680890f260c8c658408d82aa0e443d2856b009502260b182710565021e01d82471852304c3c940858f2e028c415408380760332031c2d700c501fe01a8bb480f31c9414a40118022083203bc011026d01ae008879c80cb004410c405b80220392028c011049900ae008802a809b004411140498022086a023c0110405010e00881c280830044079403d8022059201cc0110c0100de008813a806700443b740318022036a017c0110cc5007e0088632801f00443d5400b8086007c3bf800f0016041a00fc01f00e20e2c00780350e620f7407e88ad0b82007c2af8046803f31341ee8035001e007c233802f030e22b443e810504e6039c60d8031091a2ff40874031877e1f8a017c01f08ce0dc401a86970efe003c0a48157009a054c43e82770662232200fc107001f00441ee803902061a5c1b8826f0076003c00f80b905c21e445c383ea803f003c01c81030d2e004401d8c010abe34e41868015040e1e4419984d30545003e01c877f00170dc417c40038012001400183230015000e0d68003006e19d400f400b80020bbc4ae819d079e024c4618891004e05dc1b581a7091205ac4b140038646024c002800f0006230c49b800b128d003e19188910126012c007836b000a230c49b894712c601045d6400f800a003a013c023000a2244049801f06da016c404803b012d008e004800502ed007e004800f003e258c4b2829b1759007e1918008801f0c8c4b4400785ba1002002c0070062003c66281cb0076052c3ed8111004600140a581110086366c1db83bb031e084c025803f0d41003e01881cb003e001c002817100760584088802700020044021803100760584088802f02961f6c04f80790136003c10287a70d220b74009821d006629a2017c009062e2702013c011169e000405a806d001f34fc20b400580220014003803b0222008c0298031013e026c3d382dd03850016003803b0222008c03780310396058400f8005001d008e003801f039600c44e588731015003e01d8171001e077c69f81fc801f0044029800f08ce09ec0324005800e00c40e5803b02961f6c088816100860edc1e083e1066a077c03781950426008c3e08011000a04940c8802707a60b3c29f85410a12136c1fd819914be057c5ac4023802200c41db803b0222))) (q (ReplayFast.packedGroup 5 0xe40bf81f30059000600380031826006400180130006001c404800d02e205bc000800f05660ad4038855f1ab630040a28147096212d45e5828d184202845cd8015010d0006003800d0002005c004801b050a295a00dc007002e00240018082802f00040018227000e00140488017050a04540628032802f001c0008003044e0014404819303a21a2c114873c801b000c0038809001a0acc15a8071028e12cc6ad8241096e3312006c0010006089c09e8017003600340c981a500c1006e14280b28007000c00281408007000c003801b003a01bc02981a902e2008423784cf00b9008601084cf0946131c343402180d607b4098401d8002006c0018007003a09c40b880210ebe050c23787cb08e2133c5fc80650896051c1c68686804300a436a401d803604f4022804b0cf219ca00dc003000e007400380030036000400780210352024c002801900d6074402f82b68043006409e82790096095c11980890042133c02e82150372167c0d2822911a5008623786dd004a01aa00dc007000600841388001003206a40b8816f012e008c5fc8029028a051c0a484711842006c05686868047000c36a4021800e000c00e8003000211bc381804b00aa00fa001c007000200140018c3d00761ff40b181390966003c06e8c33004202641e2855f01e200fc037816f144a010a010c0070006003c0948725000a058c0918c3d096a0064050813d180603e437d4003800a0064003800300420124007802300121c9449e4029899e14944058291007d008e003802117f2051c007804900060014000803d011a007c13c805b00f2271200fc1a9003d008600c800305f2008403e804b027a05c46a84021804606a40b8816f0041008e00c800305f209e4011855f07ba17ac5914023803204f4025800104f208cc01f81b904ae1b7410a84830b3d000e0038c03035a008c00f800705a2000c02184c717f9007e5fc814900ae202c00f4023800e008c2c08008804706b416982d10043025c04a809f1645004604e800e800f001c0088021008e0002010c019000a000c02882fc8023001c1238013000218ec0428b8e800f008c0268007006a008c008802102e21ba444e800f011a175403a401180ee00640068023000200a400880770026003c044808b000e00d4011817100f60282009c06300d1001e03b80230326001c0178036800f008c03b8007010600aa008c13d0026010400881f100b20a4c0184007801e01dc0118001000a00a40468019001a020c0038041045e1a2c05e8063011e19dc33f80ce80ef008c026802304fa1d4413b809b021201da03dc04d00ee02341a985d48047008c00180050032) (q (ReplayFast.packedGroup 3 0xc02002c003000e30f425a800104de058c01a800f000a040405080c10f2203645c38607015a010c0364005827a09e46018bf1009608e41db8c390102060a001c0190002001c001800500c6202401a817110fa30343988107115a039c004800b05f20fc45f48169175215fc3108c01090a0da2005c00700023034075810706e2009c0ad80428013000c002800700c6023c0008c0d01d6039c0b8880900ce1b6a002c001020e300c6068c4d15e9000e00080070016000c08388ad000a133c00f85250022128a002c00f000606a40008035020a21f423e81068007000401a813d020a012c075818d000a06b403982f9009e) (ReplayFast.packedGroup 0 0x32001c0018c130002000c0038005187a12cc03f889d0aba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20324 : (runProg 6 (evenMask 217) (s20324,get4 s20324 0) p20324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h46 h48 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116 h118 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u48 (R u46 (R u38 Z2350 38) 46) 48)
  have u42 := (R u48 (R u46 (R u38 Z2359 38) 46) 48)
  have u62 := (R u48 (R u46 (R u38 Z2362 38) 46) 48)
  have u14 := (R u48 (R u46 (R u38 Z2363 38) 46) 48)
  have u40 := (R u48 (R u46 (R u44 Z2465 44) 46) 48)
  have u64 := (R u48 (R u46 (R u44 Z2466 44) 46) 48)
  have u16 := (R u48 (R u46 (R u44 Z2467 44) 46) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s20324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6146,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1259,(R (R Z7155 u40 40) u116 116),Z1259,Z1259⟩,(R Z2673 u36 36),(R Z4836 u124 124)⟩,⟨⟨(R u65 Z232 65),Z6536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1452,(R (R Z7510 u88 88) u118 118),Z1452,Z1452⟩,(R u127 Z3063 127),(R (R Z5011 u62 62) u76 76)⟩,⟨⟨Z492,Z6817,Z492,Z492⟩,⟨Z1911,(R Z7664 u116 116),Z1911,Z1911⟩,Z3498,(R (R Z5296 u42 42) u124 124)⟩,⟨⟨Z950,(R (R Z6985 u40 40) u94 94),Z950,Z950⟩,(R Z2215 u47 47),Z3826,(R (R Z5736 u42 42) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6272,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1298,Z7331,Z1298,Z1298⟩,(R u127 Z2840 127),(R Z4902 u62 62)⟩,⟨⟨(R u15 Z308 15),(R Z6604 u40 40),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7531 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z3224 u110 110) u118 118),(R (R Z5059 u14 14) u90 90)⟩,⟨⟨(R u44 Z585 44),(R Z6841 u40 40),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u38 Z1943 38),(R (R Z7703 u94 94) u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3560,(R Z5453 u62 62)⟩,⟨⟨Z987,(R Z7024 u116 116),Z987,Z987⟩,(R Z2345 u110 110),(R Z4100 u76 76),(R (R Z5855 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6354 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1390,(R Z7402 u88 88),Z1390,Z1390⟩,(R u49 Z2920 49),(R (R Z4930 u42 42) u76 76)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z6712 u118 118),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3256 127),(R (R (R Z5114 u14 14) u62 62) u90 90)⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z6898 u116 116),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u100 Z2075 100),(R Z7746 u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3633,(R Z5509 u90 90)⟩,⟨⟨(R u86 Z1057 86),(R Z7087 u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u113 Z2531 113),(R (R Z4749 u76 76) u124 124),Z6000⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z6442 u118 118),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1408,(R Z7477 u118 118),Z1408,Z1408⟩,(R Z2989 u42 42),(R (R Z4973 u76 76) u90 90)⟩,⟨⟨(R u1 Z415 1),(R Z6768 u94 94),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1798 100),(R (R Z7630 u116 116) u118 118),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z3351,Z5211⟩,⟨⟨(R u79 Z786 79),(R (R Z6952 u40 40) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2130,(R Z7816 u116 116),Z2130,Z2130⟩,Z3726,(R (R (R Z5580 u45 45) u62 62) u90 90)⟩,⟨⟨(R Z1180 u88 88),(R Z7116 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2594,Z4800,Z6080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6238 u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1277,(R Z7171 u116 116),Z1277,Z1277⟩,(R u113 Z2738 113),Z4853⟩,⟨⟨(R u65 Z239 65),(R Z6558 u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1494 u94 94),(R (R Z7514 u88 88) u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u44 Z3091 44),(R (R Z5039 u42 42) u76 76)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6821,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1919 u102 102),(R (R Z7671 u40 40) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3517,(R Z5311 u62 62)⟩,⟨⟨Z961,(R Z6994 u40 40),Z961,Z961⟩,(R Z2238 u108 108),Z3832,(R Z5742 u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6290,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,(R (R Z7346 u40 40) u94 94),Z1307,Z1307⟩,(R u127 Z2849 127),(R (R (R Z4907 u14 14) u76 76) u90 90)⟩,⟨⟨(R u79 Z331 79),(R Z6622 u118 118),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1606,(R (R Z7537 u88 88) u118 118),Z1606,Z1606⟩,(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z5091 u14 14)⟩,⟨⟨(R u79 Z648 79),(R Z6861 u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7712 u40 40) u94 94),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z3585,(R Z5462 u124 124)⟩,⟨⟨(R u82 Z998 82),(R Z7036 u118 118),(R u82 Z998 82),(R u82 Z998 82)⟩,(R u127 (R u79 Z2447 79) 127),(R Z4688 u124 124),(R (R (R Z5868 u45 45) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6372 u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1395,Z7424,Z1395,Z1395⟩,(R u113 Z2943 113),(R (R Z4936 u62 62) u76 76)⟩,⟨⟨Z386,Z6721,Z386,Z386⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7575 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3261 127),(R (R Z5141 u14 14) u42 42)⟩,⟨⟨(R u79 Z744 79),(R Z6925 u40 40),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z7753 u40 40),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3641,(R (R Z5520 u62 62) u90 90)⟩,⟨⟨(R Z1075 u81 81),(R Z7094 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u113 Z2537 113),(R Z4757 u14 14),(R Z6024 u118 118)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6460,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1412,(R Z7491 u88 88),Z1412,Z1412⟩,Z3008,(R Z4980 u76 76)⟩,⟨⟨(R u65 Z440 65),(R Z6782 u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1810,(R Z7635 u94 94),Z1810,Z1810⟩,Z3357,(R Z5222 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6958 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,(R (R (R Z7830 u40 40) u116 116) u118 118),Z2135,Z2135⟩,Z3765,Z5605⟩,⟨⟨Z1190,(R (R Z7121 u40 40) u94 94),Z1190,Z1190⟩,(R u113 Z2632 113),Z4807,(R Z6096 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6246,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7308 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2745 113),(R Z4883 u42 42)⟩,⟨⟨Z275,Z6568,Z275,Z275⟩,⟨Z1499,(R (R (R Z7520 u88 88) u94 94) u118 118),Z1499,Z1499⟩,(R u127 Z3153 127),(R Z5044 u76 76)⟩,⟨⟨(R u79 Z550 79),(R Z6827 u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z7686 u116 116),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,Z3525,(R Z5420 u90 90)⟩,⟨⟨(R Z967 u81 81),(R Z7006 u116 116),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u48 (R u44 Z2249 44) 48),Z3848,(R Z5751 u62 62)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6302,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1366,(R Z7360 u118 118),Z1366,Z1366⟩,Z2859,(R (R (R Z4916 u14 14) u45 45) u76 76)⟩,⟨⟨(R u79 Z341 79),(R (R Z6648 u40 40) u118 118),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7544 u88 88) u118 118),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u127 Z3248 127),(R (R Z5100 u14 14) u124 124)⟩,⟨⟨(R u79 Z659 79),(R Z6872 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2010,(R (R Z7720 u94 94) u116 116),Z2010,Z2010⟩,Z3613,(R (R Z5492 u42 42) u124 124)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z7067,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,(R u49 Z2515 49),(R Z4736 u76 76),Z5966⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6396 u88 88) u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1400,(R (R Z7442 u94 94) u118 118),Z1400,Z1400⟩,(R u113 Z2953 113),(R (R Z4959 u42 42) u76 76)⟩,⟨⟨Z397,(R Z6734 u88 88),Z397,Z397⟩,⟨(R u100 Z1752 100),(R (R Z7585 u94 94) u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u127 Z3299 127),(R (R Z5175 u14 14) u42 42)⟩,⟨⟨(R u79 Z748 79),(R Z6939 u40 40),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2112,(R Z7768 u118 118),Z2112,Z2112⟩,Z3649,(R (R Z5535 u42 42) u90 90)⟩,⟨⟨Z1130,(R Z7100 u40 40),Z1130,Z1130⟩,(R u49 Z2543 49),Z4769,(R Z6046 u88 88)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6490,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1425,(R Z7500 u88 88),Z1425,Z1425⟩,(R (R Z3015 u90 90) u124 124),(R Z4996 u76 76)⟩,⟨⟨(R u65 Z449 65),(R (R Z6795 u88 88) u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u100 Z1848 100),(R Z7642 u94 94),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3392,Z5236⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z6972,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2182,(R (R Z7852 u116 116) u118 118),Z2182,Z2182⟩,Z3793,(R (R Z5652 u62 62) u124 124)⟩,⟨⟨Z1200,Z7129,Z1200,Z1200⟩,(R u113 Z2636 113),(R Z4813 u90 90),Z6110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6254,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1291,(R (R Z7313 u40 40) u88 88),Z1291,Z1291⟩,(R u63 Z2815 63),Z4891⟩,⟨⟨(R u86 Z285 86),(R Z6590 u116 116),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7524 u40 40) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3164 127),(R (R (R Z5050 u45 45) u62 62) u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R Z6832 u40 40) u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R (R Z7695 u94 94) u118 118),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,Z3546,Z5440⟩,⟨⟨Z976,Z7015,Z976,Z976⟩,Z2338,Z3866,(R (R Z5841 u42 42) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6338 u116 116),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1375,(R Z7382 u40 40),Z1375,Z1375⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z4922 u76 76)⟩,⟨⟨Z349,(R (R Z6702 u116 116) u118 118),Z349,Z349⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z7550 u40 40) u88 88) u118 118),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u127 Z3252 127),(R (R Z5109 u14 14) u90 90)⟩,⟨⟨(R Z718 u94 94),Z6889,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2028,(R (R Z7732 u94 94) u118 118),Z2028,Z2028⟩,Z3618,(R (R Z5502 u45 45) u62 62)⟩,⟨⟨(R Z1048 u22 22),(R Z7082 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2526 113),(R (R Z4744 u42 42) u76 76),(R Z5986 u94 94)⟩⟩,⟨⟨⟨Z158,Z6410,Z158,Z158⟩,⟨Z1404,Z7462,Z1404,Z1404⟩,Z2961,(R (R Z4965 u62 62) u76 76)⟩,⟨⟨(R Z404 u88 88),(R Z6741 u40 40),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1788 u36 36),Z7596,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3319,(R (R Z5184 u14 14) u45 45)⟩,⟨⟨(R u79 Z752 79),(R (R Z6948 u88 88) u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2119,(R (R Z7801 u40 40) u118 118),Z2119,Z2119⟩,Z3697,(R (R (R Z5570 u42 42) u90 90) u124 124)⟩,⟨⟨Z1168,Z7109,Z1168,Z1168⟩,(R u49 Z2549 49),Z4781,Z6064⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6522 u94 94) u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z7504 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u127 Z3056 127),(R (R Z5005 u42 42) u76 76)⟩,⟨⟨Z459,(R (R Z6804 u88 88) u118 118),Z459,Z459⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7649 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z3413,Z5265⟩,⟨⟨Z940,(R Z6980 u118 118),Z940,Z940⟩,(R Z2186 u108 108),Z3799,(R Z5706 u62 62)⟩,⟨⟨(R Z1205 u22 22),Z7144,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R Z2668 u36 36),(R (R Z4824 u90 90) u124 124),(R Z6126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6158 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1260,(R (R Z7156 u40 40) u118 118),Z1260,Z1260⟩,(R u49 Z2706 49),Z4846⟩,⟨⟨(R u65 Z233 65),Z6538,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1469,(R Z7511 u88 88),Z1469,Z1469⟩,(R u44 Z3085 44),(R Z5030 u76 76)⟩,⟨⟨Z503,(R Z6818 u94 94),Z503,Z503⟩,⟨Z1913,(R Z7665 u118 118),Z1913,Z1913⟩,Z3500,(R (R Z5297 u42 42) u62 62)⟩,⟨⟨Z951,(R (R Z6989 u94 94) u116 116),Z951,Z951⟩,Z2229,Z3829,(R (R Z5737 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6282 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1300,Z7333,Z1300,Z1300⟩,(R u127 Z2841 127),(R (R Z4903 u62 62) u124 124)⟩,⟨⟨(R u15 Z309 15),Z6608,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7532 u40 40) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z3225 u94 94) u118 118),(R (R Z5066 u14 14) u42 42)⟩,⟨⟨(R u79 Z645 79),(R Z6845 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R (R Z7705 u40 40) u94 94),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,Z3575,(R Z5457 u42 42)⟩,⟨⟨Z988,(R Z7025 u118 118),Z988,Z988⟩,Z2347,(R (R Z4104 u45 45) u76 76),(R Z5860 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6358 u88 88) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,(R Z7403 u88 88),Z1392,Z1392⟩,(R u49 Z2921 49),(R Z4931 u76 76)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z6717 u88 88),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7565 u88 88) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3257 127),(R Z5135 u14 14)⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z6899 u118 118),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R (R Z2080 u102 102) u112 112),Z7747,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3635,(R Z5510 u90 90)⟩,⟨⟨(R u86 Z1058 86),(R (R Z7088 u40 40) u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u113 Z2532 113),(R (R Z4750 u62 62) u76 76),Z6006⟩⟩,⟨⟨⟨(R Z167 u36 36),Z6446,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1409,(R (R Z7486 u116 116) u118 118),Z1409,Z1409⟩,(R (R Z2990 u42 42) u62 62),(R (R Z4976 u76 76) u90 90)⟩,⟨⟨(R u1 Z426 1),Z6769,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u100 Z1799 100),(R Z7631 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3352,(R Z5215 u42 42)⟩,⟨⟨(R u79 Z787 79),(R Z6953 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2131,(R Z7817 u118 118),Z2131,Z2131⟩,Z3729,(R (R Z5584 u90 90) u124 124)⟩,⟨⟨Z1187,Z7117,Z1187,Z1187⟩,(R u49 Z2597 49),Z4801,(R Z6090 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6240 u88 88),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1280,(R Z7172 u118 118),Z1280,Z1280⟩,(R u113 Z2739 113),Z4856⟩,⟨⟨Z244,(R Z6562 u118 118),Z244,Z244⟩,⟨(R Z1495 u94 94),(R (R (R Z7515 u40 40) u88 88) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z3093 u64 64),(R (R (R Z5040 u42 42) u76 76) u124 124)⟩,⟨⟨(R Z510 u90 90),(R Z6822 u40 40),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1920 u102 102),(R Z7672 u40 40),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3519,(R (R Z5312 u62 62) u124 124)⟩,⟨⟨(R Z964 u81 81),(R Z6998 u116 116),(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z2240 u108 108),Z3842,(R Z5744 u45 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6292,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,(R (R Z7351 u94 94) u118 118),Z1341,Z1341⟩,(R u127 Z2850 127),(R (R Z4910 u14 14) u76 76)⟩,⟨⟨(R u79 Z334 79),(R Z6624 u118 118),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1617,(R (R Z7539 u40 40) u88 88),Z1617,Z1617⟩,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R Z5095 u14 14) u42 42)⟩,⟨⟨(R u79 Z656 79),(R (R Z6866 u40 40) u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2004,(R (R (R Z7715 u40 40) u94 94) u116 116),Z2004,Z2004⟩,Z3586,(R Z5463 u62 62)⟩,⟨⟨(R u82 Z999 82),(R Z7054 u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,(R u49 Z2509 49),(R (R Z4704 u45 45) u124 124),(R (R Z5872 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6378 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1397,(R Z7431 u116 116),Z1397,Z1397⟩,(R u113 Z2946 113),(R (R Z4952 u76 76) u90 90)⟩,⟨⟨Z390,Z6723,Z390,Z390⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7577,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3263 127),(R Z5145 u14 14)⟩,⟨⟨(R u79 Z745 79),(R Z6929 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2107 u42 42),(R Z7757 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3642,(R Z5521 u90 90)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z7095,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,(R u113 (R Z2540 u81 81) 113),(R (R Z4761 u14 14) u42 42),Z6026⟩⟩,⟨⟨⟨Z179,Z6470,Z179,Z179⟩,⟨Z1413,(R Z7493 u88 88),Z1413,Z1413⟩,(R Z3012 u124 124),(R Z4988 u76 76)⟩,⟨⟨(R u65 Z441 65),(R Z6791 u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1811,(R (R Z7636 u40 40) u94 94),Z1811,Z1811⟩,Z3359,(R Z5223 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6968 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2170,(R (R Z7831 u40 40) u116 116),Z2170,Z2170⟩,Z3767,(R Z5606 u124 124)⟩,⟨⟨Z1191,(R (R Z7125 u94 94) u116 116),Z1191,Z1191⟩,(R u113 Z2633 113),Z4810,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7309 u88 88) u94 94),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R Z2750 u118 118),(R Z4886 u42 42)⟩,⟨⟨(R u86 Z276 86),Z6572,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1501,(R (R Z7521 u88 88) u94 94),Z1501,Z1501⟩,(R u127 Z3154 127),(R (R Z5045 u76 76) u124 124)⟩,⟨⟨(R u79 Z551 79),Z6828,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 Z1930 38),(R Z7689 u94 94),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3536,(R Z5428 u90 90)⟩,⟨⟨(R Z969 u81 81),(R Z7009 u40 40),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u44 Z2252 44),Z3854,(R (R Z5752 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6306 u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,(R Z7370 u40 40),Z1369,Z1369⟩,Z2872,(R (R Z4918 u14 14) u76 76)⟩,⟨⟨(R u79 Z343 79),(R Z6662 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z7545 u88 88),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u127 Z3249 127),(R (R Z5102 u14 14) u90 90)⟩,⟨⟨(R u79 Z660 79),(R (R Z6881 u116 116) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2015,(R (R Z7721 u94 94) u118 118),Z2015,Z2015⟩,Z3615,Z5496⟩,⟨⟨Z1023,(R Z7071 u94 94),Z1023,Z1023⟩,(R u49 Z2518 49),(R (R Z4737 u76 76) u90 90),Z5968⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6398 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1401,(R Z7446 u40 40),Z1401,Z1401⟩,(R u113 Z2955 113),(R Z4960 u76 76)⟩,⟨⟨(R Z400 u88 88),Z6735,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u100 Z1753 100),(R Z7587 u94 94),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z3316 u112 112) u124 124),(R (R (R Z5176 u14 14) u42 42) u124 124)⟩,⟨⟨(R u79 Z749 79),(R Z6943 u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2113,(R Z7773 u116 116),Z2113,Z2113⟩,Z3651,(R Z5539 u90 90)⟩,⟨⟨Z1153,(R Z7104 u116 116),Z1153,Z1153⟩,(R u49 Z2544 49),(R Z4770 u90 90),(R Z6048 u88 88)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6494 u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z7501 u88 88) u94 94),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R Z3016 u90 90),(R Z4999 u76 76)⟩,⟨⟨(R u65 Z450 65),(R Z6796 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1851 100),Z7643,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3397,(R Z5245 u124 124)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6974,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,(R (R Z2183 u108 108) u110 110),Z3794,Z5660⟩,⟨⟨Z1201,(R Z7130 u40 40),Z1201,Z1201⟩,(R Z2645 u116 116),(R Z4814 u90 90),(R Z6114 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z6256,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1292,(R (R Z7317 u88 88) u116 116),Z1292,Z1292⟩,(R u63 Z2826 63),(R Z4892 u124 124)⟩,⟨⟨(R u86 Z287 86),(R Z6596 u118 118),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7528 u88 88) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3165 127),(R (R Z5054 u76 76) u124 124)⟩,⟨⟨Z579,(R (R Z6836 u94 94) u116 116),Z579,Z579⟩,⟨(R u38 Z1934 38),(R Z7696 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3547,(R Z5441 u124 124)⟩,⟨⟨Z977,(R (R Z7019 u40 40) u116 116),Z977,Z977⟩,(R Z2342 u110 110),Z3868,(R (R (R Z5846 u42 42) u45 45) u62 62)⟩⟩,⟨⟨⟨Z88,(R Z6342 u118 118),Z88,Z88⟩,⟨Z1381,(R (R Z7395 u116 116) u118 118),Z1381,Z1381⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨Z353,(R (R Z6704 u116 116) u118 118),Z353,Z353⟩,⟨(R Z1657 u88 88),(R (R Z7551 u40 40) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z3253 127),(R (R (R Z5110 u14 14) u45 45) u90 90)⟩,⟨⟨(R Z719 u110 110),(R Z6890 u94 94),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2029,(R Z7739 u118 118),Z2029,Z2029⟩,Z3619,(R Z5506 u124 124)⟩,⟨⟨(R u86 Z1051 86),(R Z7083 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u113 Z2527 113),(R Z4745 u76 76),Z5990⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6414,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1405,Z7467,Z1405,Z1405⟩,Z2965,(R (R Z4966 u76 76) u90 90)⟩,⟨⟨(R Z405 u88 88),(R Z6746 u118 118),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1789 u36 36),(R (R Z7615 u40 40) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3320,(R (R (R Z5186 u14 14) u45 45) u62 62)⟩,⟨⟨(R u79 Z754 79),(R Z6949 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2121,(R Z7802 u40 40),Z2121,Z2121⟩,Z3699,(R (R (R Z5571 u42 42) u62 62) u90 90)⟩,⟨⟨(R Z1176 u88 88),Z7110,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2575 113),(R Z4782 u124 124),Z6068⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6526 u94 94) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z7505 u40 40) u88 88),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R u127 Z3057 127),(R Z5006 u76 76)⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z6805 u88 88),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7650 u118 118),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,Z3417,(R Z5266 u124 124)⟩,⟨⟨Z941,Z6981,Z941,Z941⟩,(R (R Z2188 u108 108) u110 110),Z3810,(R (R Z5707 u62 62) u124 124)⟩,⟨⟨(R Z1208 u22 22),(R Z7145 u40 40),(R Z1208 u22 22),(R Z1208 u22 22)⟩,(R Z2670 u36 36),(R (R Z4825 u62 62) u90 90),Z6134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6162 u118 118),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1273,(R Z7157 u40 40),Z1273,Z1273⟩,(R u49 Z2707 49),(R Z4848 u62 62)⟩,⟨⟨(R u65 Z237 65),Z6540,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,(R (R Z7512 u88 88) u94 94),Z1490,Z1490⟩,Z3086,(R (R Z5034 u76 76) u124 124)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6819,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1917,(R Z7667 u40 40),Z1917,Z1917⟩,Z3501,(R Z5301 u124 124)⟩,⟨⟨Z952,(R (R Z6990 u94 94) u118 118),Z952,Z952⟩,(R Z2236 u108 108),Z3830,Z5740⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6286 u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1301,(R Z7336 u40 40),Z1301,Z1301⟩,(R u127 Z2846 127),(R (R Z4904 u14 14) u76 76)⟩,⟨⟨(R u15 Z320 15),(R Z6618 u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7533 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z3226 u94 94) u110 110),(R (R Z5071 u14 14) u124 124)⟩,⟨⟨(R u79 Z646 79),(R Z6846 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1977,(R (R Z7709 u94 94) u116 116),Z1977,Z1977⟩,Z3579,Z5458⟩,⟨⟨Z989,(R (R Z7034 u116 116) u118 118),Z989,Z989⟩,(R u127 (R u79 Z2443 79) 127),(R (R Z4116 u76 76) u124 124),(R (R Z5862 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6362 u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,(R (R Z7409 u88 88) u118 118),Z1393,Z1393⟩,(R u49 Z2932 49),(R Z4934 u76 76)⟩,⟨⟨Z380,Z6719,Z380,Z380⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7566 u88 88) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3259 127),(R (R Z5136 u14 14) u124 124)⟩,⟨⟨(R u79 Z742 79),Z6900,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,(R (R Z7751 u40 40) u116 116),Z2083,Z2083⟩,Z3637,(R Z5518 u90 90)⟩,⟨⟨(R u86 Z1059 86),(R (R Z7092 u88 88) u116 116),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u113 Z2534 113),(R Z4753 u14 14),(R Z6018 u116 116)⟩⟩,⟨⟨⟨Z173,(R Z6450 u94 94),Z173,Z173⟩,⟨Z1410,(R Z7489 u88 88),Z1410,Z1410⟩,(R (R Z2991 u42 42) u62 62),(R (R (R Z4977 u76 76) u90 90) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z6777 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u100 Z1800 100),(R Z7632 u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3353,Z5219⟩,⟨⟨(R u79 Z792 79),(R (R Z6956 u88 88) u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2133,(R (R Z7820 u40 40) u116 116),Z2133,Z2133⟩,Z3756,(R (R Z5585 u62 62) u90 90)⟩,⟨⟨Z1188,(R Z7118 u94 94),Z1188,Z1188⟩,(R u49 Z2598 49),Z4802,(R Z6092 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6242,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7293 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2743 113),(R Z4857 u124 124)⟩,⟨⟨Z247,(R Z6564 u118 118),Z247,Z247⟩,⟨(R Z1496 u94 94),(R (R Z7516 u88 88) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z3151 127),(R (R (R Z5041 u42 42) u62 62) u76 76)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6823,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1922 u102 102),(R Z7675 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3521,(R Z5418 u90 90)⟩,⟨⟨(R Z965 u81 81),(R Z6999 u118 118),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2241,Z3843,(R (R Z5746 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z6294 u88 88),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1343,(R Z7355 u40 40),Z1343,Z1343⟩,(R u127 Z2852 127),(R (R (R Z4914 u14 14) u42 42) u76 76)⟩,⟨⟨(R u79 Z335 79),Z6628,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7540 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u63 Z3237 63),(R (R Z5097 u14 14) u45 45)⟩,⟨⟨(R u79 Z657 79),(R (R Z6867 u40 40) u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2006,(R (R (R Z7716 u40 40) u94 94) u118 118),Z2006,Z2006⟩,Z3591,(R (R Z5489 u42 42) u45 45)⟩,⟨⟨Z1004,(R Z7061 u40 40),Z1004,Z1004⟩,(R u49 Z2511 49),(R (R Z4733 u14 14) u76 76),Z5954⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6390 u88 88) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1398,(R Z7432 u118 118),Z1398,Z1398⟩,(R u113 Z2947 113),(R Z4953 u76 76)⟩,⟨⟨Z392,(R Z6728 u116 116),Z392,Z392⟩,⟨Z1712,(R Z7578 u94 94),Z1712,Z1712⟩,(R u127 Z3292 127),(R (R Z5146 u14 14) u124 124)⟩,⟨⟨(R u79 Z746 79),(R Z6930 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2108 u42 42) u45 45),(R (R Z7766 u116 116) u118 118),(R (R Z2108 u42 42) u45 45),(R (R Z2108 u42 42) u45 45)⟩,Z3644,(R Z5529 u90 90)⟩,⟨⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R Z7096 u94 94),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,Z2541,(R Z4765 u14 14),Z6038⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z6482 u116 116),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1414,(R (R Z7494 u40 40) u88 88),Z1414,Z1414⟩,(R (R Z3013 u90 90) u124 124),(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z6793 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1817,(R (R Z7640 u94 94) u116 116),Z1817,Z1817⟩,Z3375,(R Z5224 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6970,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2171,(R (R Z7832 u40 40) u118 118),Z2171,Z2171⟩,Z3773,(R Z5607 u62 62)⟩,⟨⟨Z1192,(R (R Z7126 u94 94) u118 118),Z1192,Z1192⟩,(R u113 Z2634 113),(R Z4811 u124 124),Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6250 u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1287 u81 81),(R Z7310 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R (R Z2775 u22 22) u62 62),(R (R Z4887 u42 42) u124 124)⟩,⟨⟨(R u86 Z281 86),Z6578,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z7522 u88 88),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,(R u127 Z3162 127),(R (R Z5046 u62 62) u76 76)⟩,⟨⟨(R u79 Z555 79),(R Z6829 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1931 38),(R (R Z7690 u40 40) u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3542,(R (R Z5430 u62 62) u90 90)⟩,⟨⟨Z970,(R Z7013 u116 116),Z970,Z970⟩,(R u48 (R u44 Z2261 44) 48),Z3861,(R Z5826 u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6310,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1370,(R (R Z7380 u40 40) u116 116),Z1370,Z1370⟩,(R (R Z2883 u40 40) u64 64),(R (R (R Z4919 u14 14) u76 76) u124 124)⟩,⟨⟨(R u79 Z344 79),(R Z6668 u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z7546 u40 40) u88 88),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u127 Z3250 127),(R (R Z5104 u14 14) u90 90)⟩,⟨⟨Z702,(R Z6883 u118 118),Z702,Z702⟩,⟨Z2024,(R (R (R Z7730 u94 94) u116 116) u118 118),Z2024,Z2024⟩,Z3616,(R Z5497 u124 124)⟩,⟨⟨Z1037,(R Z7080 u118 118),Z1037,Z1037⟩,(R u49 Z2524 49),(R Z4738 u76 76),Z5978⟩⟩,⟨⟨⟨Z139,Z6402,Z139,Z139⟩,⟨Z1402,(R Z7451 u118 118),Z1402,Z1402⟩,(R u113 Z2956 113),(R Z4963 u76 76)⟩,⟨⟨(R Z402 u88 88),Z6736,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1763 u102 102),(R Z7590 u40 40),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3317,(R (R (R Z5177 u14 14) u42 42) u62 62)⟩,⟨⟨(R u79 Z750 79),(R Z6946 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2115,(R (R Z7794 u116 116) u118 118),Z2115,Z2115⟩,Z3680,(R (R Z5540 u90 90) u124 124)⟩,⟨⟨Z1154,(R Z7107 u94 94),Z1154,Z1154⟩,(R u49 Z2546 49),Z4773,Z6054⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6500 u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z7502 u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R (R Z3017 u90 90) u124 124),(R (R Z5000 u76 76) u124 124)⟩,⟨⟨(R u65 Z452 65),(R Z6797 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 Z1857 100),Z7644,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3399,(R Z5246 u62 62)⟩,⟨⟨Z917,(R Z6975 u40 40),Z917,Z917⟩,(R (R Z2184 u108 108) u110 110),Z3795,(R (R Z5692 u42 42) u62 62)⟩,⟨⟨Z1202,(R Z7135 u118 118),Z1202,Z1202⟩,Z2656,(R Z4815 u90 90),Z6118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6260,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1294,(R (R Z7318 u88 88) u118 118),Z1294,Z1294⟩,(R u127 Z2834 127),(R Z4893 u62 62)⟩,⟨⟨(R u86 Z290 86),Z6598,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7529 u88 88) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3166 127),(R (R Z5055 u62 62) u76 76)⟩,⟨⟨(R u44 Z580 44),(R (R Z6837 u94 94) u118 118),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u46 (R u38 Z1941 38) 46),(R (R Z7698 u40 40) u94 94),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,Z3553,Z5443⟩,⟨⟨Z979,(R (R Z7020 u40 40) u118 118),Z979,Z979⟩,(R Z2343 u110 110),Z3875,(R (R Z5850 u42 42) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6346,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1388,(R Z7399 u88 88),Z1388,Z1388⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z4924 u76 76)⟩,⟨⟨Z365,(R Z6706 u116 116),Z365,Z365⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7554 u88 88) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3254 127),(R (R Z5112 u14 14) u90 90)⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z6891,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u100 Z2062 100),(R Z7741 u40 40),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3620,(R Z5507 u62 62)⟩,⟨⟨(R u86 Z1052 86),(R (R Z7084 u88 88) u94 94),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u113 Z2528 113),(R (R Z4746 u45 45) u76 76),Z5994⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6416,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1406,(R (R Z7471 u40 40) u116 116),Z1406,Z1406⟩,(R (R Z2986 u42 42) u62 62),(R (R Z4968 u76 76) u90 90)⟩,⟨⟨Z406,Z6747,Z406,Z406⟩,⟨(R u100 Z1796 100),(R (R Z7616 u40 40) u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z3324,(R (R (R Z5192 u14 14) u62 62) u124 124)⟩,⟨⟨(R u79 Z755 79),(R Z6950 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2122,(R Z7805 u116 116),Z2122,Z2122⟩,Z3703,(R (R Z5575 u90 90) u124 124)⟩,⟨⟨(R Z1177 u88 88),(R Z7111 u40 40),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 (R u82 Z2576 82) 113),(R Z4783 u62 62),Z6070⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6530 u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z7506 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u127 Z3061 127),(R Z5009 u76 76)⟩,⟨⟨(R Z483 u42 42),Z6810,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z7653 u40 40),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z3418,(R Z5267 u62 62)⟩,⟨⟨Z948,(R Z6982 u94 94),Z948,Z948⟩,Z2189,Z3813,(R Z5732 u42 42)⟩,⟨⟨Z1235,(R Z7149 u116 116),Z1235,Z1235⟩,(R Z2671 u36 36),Z4827,Z6136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6166,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1274,(R (R Z7170 u116 116) u118 118),Z1274,Z1274⟩,(R u49 Z2719 49),(R Z4852 u42 42)⟩,⟨⟨(R u65 Z238 65),(R Z6542 u40 40),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1491,(R (R Z7513 u88 88) u94 94),Z1491,Z1491⟩,(R u44 Z3087 44),(R (R Z5036 u42 42) u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6820,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1918 u102 102),(R (R Z7670 u40 40) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3505,(R Z5310 u124 124)⟩,⟨⟨Z960,Z6993,Z960,Z960⟩,(R Z2237 u108 108),Z3831,(R Z5741 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6288 u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,(R Z7340 u116 116),Z1304,Z1304⟩,(R u127 Z2847 127),(R (R Z4906 u14 14) u76 76)⟩,⟨⟨(R u79 Z328 79),(R Z6620 u116 116),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7536 u88 88) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R Z5088 u14 14) u90 90)⟩,⟨⟨(R u79 Z647 79),(R Z6860 u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7710 u94 94) u118 118),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3581,Z5461⟩,⟨⟨Z990,(R Z7035 u116 116),Z990,Z990⟩,(R u127 (R u79 Z2446 79) 127),(R (R Z4419 u62 62) u90 90),(R (R Z5867 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6368 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,Z7422,Z1394,Z1394⟩,(R u113 Z2940 113),(R (R Z4935 u76 76) u124 124)⟩,⟨⟨Z383,(R Z6720 u94 94),Z383,Z383⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7567 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3260 127),(R (R Z5137 u14 14) u62 62)⟩,⟨⟨(R u79 Z743 79),(R Z6918 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2104 u42 42) u45 45),(R (R Z7752 u40 40) u118 118),(R (R Z2104 u42 42) u45 45),(R (R Z2104 u42 42) u45 45)⟩,Z3639,(R (R Z5519 u90 90) u124 124)⟩,⟨⟨Z1069,(R (R Z7093 u88 88) u118 118),Z1069,Z1069⟩,(R u113 Z2535 113),(R (R Z4754 u14 14) u90 90),(R Z6022 u118 118)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z6458,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1411,(R (R Z7490 u88 88) u94 94),Z1411,Z1411⟩,Z2997,(R (R (R Z4978 u62 62) u76 76) u90 90)⟩,⟨⟨(R u65 Z437 65),(R Z6779 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u100 Z1801 100),(R Z7633 u94 94),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z3355,(R Z5220 u124 124)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z6957 u88 88) u118 118),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2134,(R (R Z7821 u40 40) u118 118),Z2134,Z2134⟩,Z3763,(R (R (R Z5586 u62 62) u90 90) u124 124)⟩,⟨⟨Z1189,(R Z7119 u94 94),Z1189,Z1189⟩,(R u49 Z2610 49),(R Z4806 u42 42),(R Z6094 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6244,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7307 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2744 113),(R Z4858 u62 62)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z6566,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1497 u94 94),(R (R (R Z7519 u88 88) u94 94) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z3152 127),(R (R Z5042 u45 45) u76 76)⟩,⟨⟨(R u15 Z531 15),(R Z6826 u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1923,(R (R Z7685 u116 116) u118 118),Z1923,Z1923⟩,Z3524,(R Z5419 u90 90)⟩,⟨⟨(R Z966 u81 81),Z7000,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u48 (R u44 Z2248 44) 48),Z3847,(R Z5750 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6298,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1363,(R Z7359 u116 116),Z1363,Z1363⟩,Z2855,(R (R Z4915 u14 14) u76 76)⟩,⟨⟨(R u79 Z340 79),(R (R Z6642 u40 40) u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7543 u88 88) u116 116),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u63 Z3241 63),(R Z5099 u14 14)⟩,⟨⟨(R u79 Z658 79),(R Z6868 u40 40),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2007,(R (R Z7717 u40 40) u94 94),Z2007,Z2007⟩,Z3598,(R Z5491 u42 42)⟩,⟨⟨(R u82 Z1010 82),(R Z7066 u118 118),(R u82 Z1010 82),(R u82 Z1010 82)⟩,(R u49 Z2514 49),(R Z4734 u76 76),Z5958⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6394 u88 88) u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1399,(R (R Z7437 u40 40) u94 94),Z1399,Z1399⟩,(R u113 Z2952 113),(R Z4955 u76 76)⟩,⟨⟨Z394,(R Z6729 u118 118),Z394,Z394⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z7581 u40 40) u94 94),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u127 Z3294 127),(R (R Z5147 u14 14) u62 62)⟩,⟨⟨(R u79 Z747 79),Z6934,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2110,(R Z7767 u116 116),Z2110,Z2110⟩,Z3647,(R (R Z5531 u62 62) u90 90)⟩,⟨⟨Z1129,Z7097,Z1129,Z1129⟩,(R u49 Z2542 49),(R (R Z4767 u14 14) u62 62),Z6042⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z6486 u118 118),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1418,(R (R Z7499 u88 88) u118 118),Z1418,Z1418⟩,(R (R Z3014 u90 90) u124 124),(R (R Z4990 u62 62) u76 76)⟩,⟨⟨(R u65 Z447 65),(R Z6794 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u100 Z1845 100),(R (R Z7641 u94 94) u118 118),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3376,(R Z5232 u90 90)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z6971 u94 94),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2172,(R (R Z7840 u116 116) u118 118),Z2172,Z2172⟩,Z3774,(R Z5650 u124 124)⟩,⟨⟨Z1199,(R Z7127 u94 94),Z1199,Z1199⟩,(R u113 Z2635 113),(R Z4812 u62 62),Z6108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6252 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1289,(R Z7312 u88 88),Z1289,Z1289⟩,(R u63 Z2814 63),(R (R Z4888 u42 42) u62 62)⟩,⟨⟨Z284,Z6580,Z284,Z284⟩,⟨(R (R (R Z1525 u14 14) u22 22) u62 62),(R Z7523 u88 88),(R (R (R Z1525 u14 14) u22 22) u62 62),(R (R (R Z1525 u14 14) u22 22) u62 62)⟩,(R u127 Z3163 127),(R (R (R Z5049 u45 45) u76 76) u124 124)⟩,⟨⟨(R u79 Z556 79),(R Z6831 u94 94),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R (R Z7694 u94 94) u116 116),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,Z3545,Z5432⟩,⟨⟨Z975,(R Z7014 u118 118),Z975,Z975⟩,(R u44 (R (R Z2266 u36 36) u42 42) 44),Z3864,(R (R Z5837 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1371,(R (R Z7381 u40 40) u118 118),Z1371,Z1371⟩,(R (R Z2884 u40 40) u64 64),(R (R (R Z4920 u14 14) u62 62) u76 76)⟩,⟨⟨(R u79 Z346 79),Z6670,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z7549 u40 40) u88 88) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z3251 127),(R (R (R Z5108 u14 14) u42 42) u90 90)⟩,⟨⟨Z708,(R Z6887 u88 88),Z708,Z708⟩,⟨Z2027,(R (R Z7731 u94 94) u116 116),Z2027,Z2027⟩,Z3617,(R Z5498 u62 62)⟩,⟨⟨(R Z1046 u22 22),Z7081,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2525 113),(R Z4740 u76 76),Z5982⟩⟩,⟨⟨⟨Z141,(R Z6406 u94 94),Z141,Z141⟩,⟨Z1403,(R Z7461 u40 40),Z1403,Z1403⟩,(R u113 Z2958 113),(R (R Z4964 u76 76) u124 124)⟩,⟨⟨(R Z403 u88 88),(R Z6737 u94 94),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1765,(R Z7595 u118 118),Z1765,Z1765⟩,Z3318,(R (R Z5178 u14 14) u45 45)⟩,⟨⟨(R u79 Z751 79),(R Z6947 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2116,(R (R Z7800 u40 40) u116 116),Z2116,Z2116⟩,Z3686,(R (R Z5541 u62 62) u90 90)⟩,⟨⟨Z1167,Z7108,Z1167,Z1167⟩,(R u49 Z2547 49),(R Z4777 u42 42),Z6062⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6510 u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z7503 u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u63 Z3037 63),(R (R Z5001 u62 62) u76 76)⟩,⟨⟨Z455,(R (R Z6799 u40 40) u88 88),Z455,Z455⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z7645 u40 40),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z3412,(R Z5261 u42 42)⟩,⟨⟨Z935,(R Z6979 u116 116),Z935,Z935⟩,(R (R Z2185 u108 108) u110 110),Z3797,(R (R Z5701 u45 45) u62 62)⟩,⟨⟨(R Z1204 u22 22),Z7136,(R Z1204 u22 22),(R Z1204 u22 22)⟩,Z2665,(R Z4823 u90 90),Z6122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6268 u40 40),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1295,(R Z7319 u88 88),Z1295,Z1295⟩,(R u127 Z2837 127),(R Z4901 u124 124)⟩,⟨⟨(R Z295 u102 102),Z6600,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7530 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3175,(R (R (R Z5056 u62 62) u76 76) u124 124)⟩,⟨⟨(R u44 Z581 44),Z6840,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R (R Z7702 u94 94) u116 116),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,Z3557,Z5451⟩,⟨⟨Z980,(R Z7021 u40 40),Z980,Z980⟩,(R Z2344 u110 110),Z3881,(R (R (R Z5852 u42 42) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6350 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1389,(R Z7401 u88 88),Z1389,Z1389⟩,Z2912,(R Z4926 u76 76)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z6710 u118 118),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7555 u88 88) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3255 127),(R (R (R Z5113 u14 14) u90 90) u124 124)⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z6893,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u100 Z2063 100),(R Z7745 u116 116),(R u100 Z2063 100),(R u100 Z2063 100)⟩,Z3632,(R (R Z5508 u62 62) u124 124)⟩,⟨⟨(R u86 Z1053 86),(R Z7085 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u113 Z2530 113),(R Z4748 u76 76),Z5996⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z6438 u116 116),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1407,(R (R Z7472 u40 40) u118 118),Z1407,Z1407⟩,(R Z2987 u62 62),(R (R (R Z4972 u42 42) u76 76) u90 90)⟩,⟨⟨(R u1 Z414 1),Z6767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1797 100),(R Z7617 u40 40),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3327,(R Z5208 u90 90)⟩,⟨⟨(R u79 Z757 79),(R Z6951 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2125,(R (R Z7815 u116 116) u118 118),Z2125,Z2125⟩,Z3724,(R (R (R Z5579 u45 45) u90 90) u124 124)⟩,⟨⟨(R Z1179 u88 88),(R Z7115 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 (R u82 Z2577 82) 113),(R Z4799 u90 90),Z6072⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1447,(R (R Z7509 u88 88) u116 116),Z1447,Z1447⟩,(R u127 Z3062 127),(R (R Z5010 u76 76) u124 124)⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z6816 u118 118),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1871,(R Z7660 u40 40),Z1871,Z1871⟩,Z3420,(R Z5295 u42 42)⟩,⟨⟨Z949,(R Z6984 u94 94),Z949,Z949⟩,(R u44 Z2191 44),Z3823,(R Z5735 u42 42)⟩,⟨⟨Z1236,(R Z7150 u118 118),Z1236,Z1236⟩,(R Z2672 u36 36),Z4835,Z6140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20324 ok20324)
