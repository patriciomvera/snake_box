import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 9002956967253887303740) (lf 57349)) (node (lf 270353) (lf 963865983540854830) (lf 270353) (lf 270353)) (node (lf 7315529741) (lf 120959097602096) (lf 7315529741) (lf 7315529741)) (node (lf 16040943791) (lf 990868890010025996) (lf 16040943791) (lf 16040943791))) (node (node (lf 1006739467) (lf 981891933365026870) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350187) (lf 9150593980134220103758) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308438262509879316) (lf 12818448452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130793) (lf 8560181044298291658772) (lf 16712130793) (lf 16712130793))) (node (node (lf 87970662170764) (lf 116557896908816) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669491) (lf 105012488142856) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 6936606350433440595976) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 8560181056392919564330) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 116558702215196) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253529661472) (lf 1098983322371915796) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1089999768121016514) (lf 891787497708224520) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3309867) (lf 891810587452407858) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3482023) (lf 115454224498756) (lf 1089541)) (node (lf 15302197380) (lf 117659958689846) (lf 15302197380) (lf 15302197380)) (node (lf 1071978770998051014) (lf 1004418177570586674) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 9003056020057410568204) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 1008923977362178134) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189349415) (lf 138552827412566) (lf 26941189349415) (lf 26941189349415)) (node (lf 12617996332616565440534) (lf 1004413780866187334) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 765703203366191142) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 11274616856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584825526706189451290) (lf 122607895674892) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 121510733455517) (lf 9002677715489687502856) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056889) (lf 127555697705008) (lf 1056889) (lf 1056889))) (node (node (lf 103914654638229) (lf 954855485617012776) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217785703672605851654) (lf 122606687125542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 74774039101448) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 103366441926716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1044943972181082182) (lf 2617319431)) (node (lf 26940786663433) (lf 13825065032) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 111063493705802) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 81368424251412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 774704907278172292) (lf 9663873040) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055115281) (lf 1004379691844468744) (lf 26941055115281) (lf 26941055115281)) (node (lf 15034138836) (lf 111057922941002) (lf 15034138836) (lf 15034138836)) (node (lf 68726792364093) (lf 91264834371622) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 116558702747780) (lf 963883575726948376) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 1044940126306500620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 101164196954120) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 7248314416) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 6715398563727063498796) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 122606955397162) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 747674511205515276) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227975) (lf 990902981044699210) (lf 3227975) (lf 3227975)))) (node (node (node (lf 22541666230281) (lf 107212853280796) (lf 120953527566416) (lf 22541666230281)) (node (lf 32438747504683) (lf 16643981384) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056162730178) (lf 1004411581171810364) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 1098979474081218580) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175854093) (lf 94567664025616) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376620322962) (lf 122607895642120) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733373595) (lf 1044956072647655516) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 93465736511530) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1261021641035644936) (lf 7822194192156302082076) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8389107741) (lf 122607895740436) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 101164197117960) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 120953527566384) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 8265096202707324796972) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1098983323848310826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 846777894411141132) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 103359462277180) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 9003056046445689634876) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 9298113871936450363438) (lf 15100813469) (lf 15100813469)) (node (lf 7315628045) (lf 12818677808) (lf 7315628045) (lf 7315628045)) (node (lf 1076488969238724782) (lf 909804095912099852) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5033287691) (lf 113262784528456) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723179) (lf 117661971955796) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295916693) (lf 122609640030276) (lf 14295916693) (lf 14295916693)) (node (lf 141303956283577) (lf 1044916484390387732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 9150548910053085855760) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1099000913752653832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 630578721870413832) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 101167015542832) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 9298140883638609985564) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 105014500917286) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 990866690986770440) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 1098976173398458418) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 134148203872324) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 138550679928886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1044940128856637490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 747678906567671828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 80999653353768227677749252) (lf 1117012567442522202) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 138553095848026) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650899) (lf 1004423676470984774) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 909818389160394790) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946361877) (lf 11543085080) (lf 1946361877) (lf 1946361877)) (node (lf 103916399648939) (lf 122604942295052) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 7453232278088559411208) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018081) (lf 891816085010481200) (lf 17249018081) (lf 17249018081))) (node (node (lf 121508719763613) (lf 113260972589096) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393151111) (lf 945847187588923430) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 1044909887589253128) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 12348686404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 9003056051943247773766) (lf 10134560903)) (node (lf 12416524455) (lf 14227767368) (lf 12416524455) (lf 12416524455)) (node (lf 102157552558725185994768402) (lf 115461540216914) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298276040563618513108) (lf 1044916484390125588) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301739535) (lf 85771570872336) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 860278797419986952) (lf 1466419) (lf 1466419)) (node (lf 16644833492) (lf 120952655151184) (lf 16644833492) (lf 16644833492)) (node (lf 114852675792889672121417788) (lf 1098969576328691750) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 981901273039798296) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 76973062479884) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 74772159791112) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 1044943972181000240) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 819749695013699628) (lf 221199) (lf 221199)) (node (lf 57729796874249) (lf 1004406082405629994) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757233557544) (lf 765688907835981836) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424585) (lf 127555697705040) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605864921497911300) (lf 981891931620196380) (lf 9003002015344788996178) (lf 79791760605864921497911300)) (node (lf 96218878664843) (lf 8043735292514105196622) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 990896933999181884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 8560136008302017871892) (lf 16577781975) (lf 16577781975))) (node (node (lf 44533509398541) (lf 819734301850910736) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236821) (lf 74773166587912) (lf 7852236821) (lf 7852236821)) (node (lf 8191345281055680184474) (lf 1098999268176199772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 1044936280029069354) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 837755297430192156) (lf 3959660571) (lf 3959660571)) (node (lf 139100905906333) (lf 122605479165972) (lf 139100905906333) (lf 139100905906333)) (node (lf 876611) (lf 990893082218823688) (lf 876611) (lf 876611)) (node (lf 3359007) (lf 134148204101680) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 119858310889516) (lf 1826967) (lf 1826967)) (node (lf 5436432397) (lf 12819300400) (lf 5436432397) (lf 5436432397)) (node (lf 16846250155) (lf 101164465651724) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 103361341325372) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 108858899480644) (lf 1597573)) (node (lf 352291) (lf 136351119769646) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 105015709941810) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 9002920912068589207564) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 1597512) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 127550328922180) (lf 16443482325) (lf 16443482325)) (node (lf 17249018089) (lf 8560235087493820203028) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297257) (lf 860278797688422412) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 828743704423596040) (lf 8389369941) (lf 8389369941)) (node (lf 1958111) (lf 990889780730806320) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 6420241649148895789096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1004400584578973734) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 891787498379329544) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 1044932977333436466) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 1098993765584617540) (lf 10000343173)) (node (lf 100616656707719) (lf 9298113878533520130106) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412361) (lf 105015978426428) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867093) (lf 747678909252026388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 16644595832) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 105012488036360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650839) (lf 1099000917913403462) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 1098969576328527910) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 12214255640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001394393259) (lf 909804096918732812) (lf 138001394393259) (lf 138001394393259)) (node (lf 9298167940976811344028) (lf 9002758780282980319240) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3195139) (lf 103361341259824) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730829) (lf 9298113868637915480104) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035941177349128326) (lf 1044926379995160614) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 828743704692031500) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 12348915780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 954870333050617872) (lf 1098989367538090058) (lf 13355835527)) (node (lf 128105521160359) (lf 1008923970718318664) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 127555697705055) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 801722102901522452) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745239183) (lf 92368640737296) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 765686709819359240) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 14966161488) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067049149) (lf 8560280133385698639910) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 14630469656) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1004393986301149204) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1098953083654111240) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 115454224498736) (lf 3326229) (lf 3326229))) (node (node (lf 10551960966120767406094) (lf 927836086473392172) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7181295691) (lf 1004411579963850794) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425576) (lf 846753699786522636) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440975) (lf 1098993770148298834) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92918464454789) (lf 13087604776) (lf 1099005860212736104) (lf 92918464454789)) (node (lf 102816082649227) (lf 8043744299713359953998) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 122608163848252) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122665) (lf 909808493555908628) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 82209907429036952849072140) (lf 102264245534736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 169332575797268) (lf 1004413776705437704) (lf 169332575797268) (lf 169332575797268)) (node (lf 1810525) (lf 127558314983528) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 8117414162626811232298) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 963856087936204828) (lf 10537361555) (lf 10537361555)) (node (lf 138551150084252) (lf 81370236452884) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990885) (lf 846751501300236296) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 101167015788594) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (node (lf 7315628107) (lf 12818350128) (lf 7315628107) (lf 7315628107)) (node (lf 7315742765) (lf 1098979473544347660) (lf 7315742765) (lf 7315742765)) (node (lf 3490135) (lf 909830484191166524) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 990902974870536260) (lf 1204363)) (node (lf 15369314437) (lf 963870381587365942) (lf 15369314437) (lf 15369314437)) (node (lf 131405532717255) (lf 97862910771250) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 76973062357004) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 981901280086278228) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 8265123247394833252438) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269653364884) (lf 14966161476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615731) (lf 1044916484659019796) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161207443) (lf 85766739034136) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 105012756086796) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890978005) (lf 666607517010395144) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067577) (lf 108863999754288) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 783718698971414568) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834058006599) (lf 846767995786592294) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 909801896888844296) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 909830491170488380) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1220741) (lf 3391869) (lf 127550597431364) (lf 1220741)) (node (lf 1035923583082487942) (lf 138550948364346) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416017) (lf 14966784068) (lf 5436416017) (lf 5436416017)) (node (lf 112434676557187077582389332) (lf 765693305077186580) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6346382602072256233604) (lf 702640708586242064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365777) (lf 115461539487826) (lf 26941189365777) (lf 26941189365777)) (node (lf 16711868629) (lf 1004423676739420234) (lf 16711868629) (lf 16711868629)) (node (lf 70926889558125) (lf 846767994779959334) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 954848892909928580) (lf 117653516124184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 945832893937762316) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 7305676339897124077576) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 5369266224) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939724) (lf 119858042454056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 122606687453222) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 8117234002149041668108) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293509) (lf 945864785747656774) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 113262784528408) (lf 1098989367538319434) (lf 7305658333200028598407)) (node (lf 15637749897) (lf 1008926169741606984) (lf 15637749897) (lf 15637749897)) (node (lf 120410819158163) (lf 134155385372788) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 101165002522644) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 774698305577123856) (lf 11745222791) (lf 11745222791)) (node (lf 102266796662930) (lf 860285394489851912) (lf 102266796662930) (lf 102266796662930)) (node (lf 104576584825608357357895706) (lf 115455969452114) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 101166478655530) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18143619751945) (lf 16912449560) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094009373) (lf 81370236190740) (lf 4094009373) (lf 4094009373)) (node (lf 15101304993) (lf 801715505831755784) (lf 15101304993) (lf 15101304993)) (node (lf 3473689) (lf 134148203872304) (lf 3473689) (lf 3473689))) (node (node (lf 1564833) (lf 1135001672419442732) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 1044940128319766570) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355080077480) (lf 990868890009862156) (lf 136355080077480) (lf 136355080077480)) (node (lf 3211601) (lf 1099005864776204392) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92368171745412) (lf 13087653934) (lf 92368171745412) (lf 92368171745412)) (node (lf 1053937981860438154) (lf 9298122896727891165262) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327672045637) (lf 122608834625604) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756607080) (lf 1044916484390289428) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 88520417976457) (lf 8265069165716397735952) (lf 88520417976457) (lf 88520417976457)) (node (lf 1396180759362289686) (lf 1004418174752014344) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6241869909) (lf 134155384815724) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 93463857627178) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 7896134290838605381660) (lf 12550627475) (lf 12550627475)) (node (lf 4094042145) (lf 1044916484390510612) (lf 4094042145) (lf 4094042145)) (node (lf 1892547) (lf 8117414143935113560072) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 846774591044419634) (lf 3326247) (lf 3326247))) (node (node (lf 6509830173) (lf 8043618181331607306286) (lf 6509830173) (lf 6509830173)) (node (lf 7315529797) (lf 122609103093808) (lf 7315529797) (lf 7315529797)) (node (lf 1957999) (lf 846753703007846412) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 990895278289190972) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 8560280145480326545468) (lf 155653)) (node (lf 6509830161) (lf 11677532206) (lf 6509830161) (lf 6509830161)) (node (lf 7315628101) (lf 122610311200816) (lf 7315628101) (lf 7315628101)) (node (lf 16040911055) (lf 1044912086343778316) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 1008913531129298998) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 9298167932724164952142) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262509764628) (lf 6375997508) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130745) (lf 909808493958610964) (lf 16712130745) (lf 16712130745))) (node (node (lf 87970662170760) (lf 9298113855443775946768) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107859607) (lf 74774039224328) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 630578719186059272) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 1044928579018293290) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 9298113862040845713436) (lf 1286173) (lf 1286173)) (node (lf 175930450772000) (lf 1099000914557960212) (lf 175930450772000) (lf 175930450772000)) (node (lf 1876069) (lf 909801896486141960) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 97861904138290) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3178869) (lf 120952453726276) (lf 872488965)) (node (lf 15302230148) (lf 119858981978166) (lf 15302230148) (lf 15302230148)) (node (lf 999912930287337614) (lf 990896933328093234) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 1098955282677858316) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 14362894422) (lf 1946296333) (lf 1946296333)) (node (lf 96218744414351) (lf 123159932829786) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 108858027147334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 801731996492890150) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 1134999473395925016) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281258) (lf 1004406080392364044) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053766813) (lf 6272640657369000624136) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056865) (lf 12348915760) (lf 1056865) (lf 1056865))) (node (node (lf 121506840682645) (lf 981877083783888936) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 1004411579695415334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1098953083654373384) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1098981675520393276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 108858899562566) (lf 4764803079)) (node (lf 57727649128487) (lf 963886874261880904) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 122609103994954) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 81369229557780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 774704907479523460) (lf 7822122127965194256400) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288702993) (lf 860268901815189512) (lf 3288702993) (lf 3288702993)) (node (lf 136354475983060) (lf 122609103372362) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792889672658419804) (lf 945847186716393510) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 981897974504865816) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1044912086343999500) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 846751500763267080) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 134148203774000) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 6862972516317008347180) (lf 270351) (lf 270351)) (node (lf 57729796874309) (lf 860285396771553322) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004648) (lf 9002758782482003574796) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260743) (lf 111063023321162) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852274697) (lf 927848736091652124) (lf 127550597431376) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 16912449608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 1004413780195098684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 846758098370002964) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854089) (lf 9150359758868735950864) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094058517) (lf 860290892048072712) (lf 4094058517) (lf 4094058517)) (node (lf 138003407855819) (lf 1044956066809110620) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054572732) (lf 846777896424407082) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1261025489527685128) (lf 94568469331996) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103916399599773) (lf 860290892853379092) (lf 103916399599773) (lf 103916399599773)) (node (lf 843843) (lf 891813890416492552) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 1098999263142838320) (lf 3440925) (lf 3440925))) (node (node (lf 1826971) (lf 116559775957036) (lf 1826971) (lf 1826971)) (node (lf 5436432453) (lf 1099000916034355242) (lf 5436432453) (lf 5436432453)) (node (lf 16040943819) (lf 101164465553420) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 945859281344299068) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1098981670956924988) (lf 1106053)) (node (lf 15100813457) (lf 117659421818926) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 14966161456) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 7748542315054057996300) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 117660831105096) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 8265123246295321624660) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 120952655151172) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114409) (lf 81371108868116) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570207763) (lf 9298122862643030704144) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 860268902083624972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 9002641686692668473352) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 846774590507466800) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 123155772080156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 122606686961702) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1044909887320522760) (lf 7852630117) (lf 7852630117)) (node (lf 3326257) (lf 8560181060790966075442) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 990907372917112900) (lf 4630618117)) (node (lf 100617059377319) (lf 12482838586) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465225) (lf 105015306715186) (lf 5436465225) (lf 5436465225)) (node (lf 66528306159701) (lf 747678907372978196) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720907) (lf 15033172003) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 136354475212896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134423) (lf 1044943972181205062) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 91264834207782) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 1135001672419213336) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 891789698409218060) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053717661) (lf 7748380183268449107976) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304157634784) (lf 103359462211632) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 103914386137229) (lf 8043735271623384268840) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486173319) (lf 1004418176765280294) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 115461069619268) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 990902974870585418) (lf 11208302727)) (node (lf 11342766217) (lf 1117009263874179144) (lf 11342766217) (lf 11342766217)) (node (lf 102158438002440724053245970) (lf 120959098355804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 81371108605972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 6346436645261274316816) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 747672311309844488) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 127556167467088) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 1044926379995037734) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 14227767320) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 122604942622732) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 990866690986606600) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 111056043720752) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 100067101294636) (lf 778267) (lf 778267)) (node (lf 12101424440460528091144) (lf 105014769516586) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835915945) (lf 765688909715030028) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457353) (lf 12348915792) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760605869319544422404) (lf 13087506460) (lf 9003056058540317540434) (lf 79791760605869319544422404)) (node (lf 129204361732267) (lf 8265096221399022469198) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 1004423675799896124) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 846758101054357524) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398537) (lf 100065222246416) (lf 44533509398537) (lf 44533509398537)) (node (lf 169332575797298) (lf 122604673859592) (lf 169332575797298) (lf 169332575797298)) (node (lf 9224371956933029675162) (lf 1099000919389798492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 101166479147050) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 102265050841116) (lf 6107144219) (lf 6107144219)) (node (lf 103916332482716) (lf 1004411578487455764) (lf 103916332482716) (lf 103916332482716)) (node (lf 106994141370981130044981282) (lf 1044936277747367944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 846777896961278002) (lf 3440927) (lf 3440927))) (node (node (lf 1564815) (lf 123156845821996) (lf 1564815) (lf 1564815)) (node (lf 6241738821) (lf 14966784048) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 990893082487259148) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 1098981670956597308) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1098987168514752580) (lf 1138823)) (node (lf 417827) (lf 138550143057966) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465414) (lf 122607895986226) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 945832893065330700) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 954876383787122766) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 9298167936022699835476) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832803989) (lf 127558314950724) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 9002956945263654748180) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (node (lf 12416630952) (lf 1004393985764278284) (lf 12416630952) (lf 12416630952)) (node (lf 6241820701) (lf 6936642379230459625480) (lf 6241820701) (lf 6241820701)) (node (lf 1958079) (lf 97863783039024) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 8264916056523206393896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5704851525) (lf 105015709843494) (lf 5704851525) (lf 5704851525)) (node (lf 1908965) (lf 8560181037701221892104) (lf 1908965) (lf 1908965)) (node (lf 3359031) (lf 1098976173398786098) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122437) (lf 3187075) (lf 1044956066809086020) (lf 1122437)) (node (lf 100617059360903) (lf 119859250413626) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523123217) (lf 122608164470844) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389599349) (lf 9002758786880050085908) (lf 8389599349) (lf 8389599349))) (node (node (lf 95117487743109) (lf 16912449571) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 105012756471820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 111057050402890) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 846777896155971622) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108525670547) (lf 954865381221548056) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393243) (lf 1004413776973873164) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520860) (lf 828755799051681800) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 1098981670956531760) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 8043744278822639026216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 1044957720237375526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 666609715228344332) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 134152767569988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 9002956974950468698186) (lf 11208417415)) (node (lf 128104447402121) (lf 14362001480) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092925651) (lf 12819300460) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982748884) (lf 846777894948012052) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892722831) (lf 9297915697060171284496) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 1004396184519131144) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 134148203995216) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719069) (lf 1044926380263669798) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 15033171992) (lf 14429905047) (lf 14429905047)) (node (lf 499757) (lf 860280997248581652) (lf 499757) (lf 499757)) (node (lf 106390194929471084095471648) (lf 6936777487219280986120) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375385) (lf 120952453726256) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 1008900880974020652) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 945849386612178986) (lf 50033081278475) (lf 50033081278475)) (node (lf 128108541542568) (lf 76970377740300) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457359) (lf 120958627971164) (lf 3457359) (lf 3457359)))) (node (node (node (lf 756683911430455428) (lf 11543085091) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 8265105228598277226574) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 1098983325056270396) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756623476) (lf 81369229721620) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 82209907429036952849072136) (lf 954842291477479440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 74773166686216) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 1099005865245966440) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 8560136020396645777450) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 10469572636) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 122605479264276) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 7305757404690416893960) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 990893085037396018) (lf 3211559) (lf 3211559))) (node (node (lf 2214830105) (lf 819750794525327406) (lf 2214830105) (lf 2214830105)) (node (lf 6241738765) (lf 6375899184) (lf 6241738765) (lf 6241738765)) (node (lf 8389501029) (lf 846753700323491852) (lf 8389501029) (lf 8389501029)) (node (lf 3539287) (lf 8117477222917199183932) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1044946171204288580) (lf 1597579)) (node (lf 11544100996) (lf 12214403126) (lf 11544100996) (lf 11544100996)) (node (lf 113813078204559) (lf 122607492431922) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 9002956940865608237068) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 14228676692) (lf 13624369291) (lf 13624369291)) (node (lf 12684992653) (lf 119861129461846) (lf 12684992653) (lf 12684992653)) (node (lf 1761367) (lf 134153237332036) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 9003056024455457079316) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013756563) (lf 954848888546885656) (lf 12013756563) (lf 12013756563)) (node (lf 16644513960) (lf 122604942131212) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218715) (lf 7748299118475156291592) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 111063023042608) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186381) (lf 95668786282536) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834057990151) (lf 1004406082137194534) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 909801898767892488) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 103366441697340) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1099005860212703300) (lf 1105927)) (node (lf 1035927981128999046) (lf 954876376337989704) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6510223377) (lf 108864470450246) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028083) (lf 801722100888240148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 756683904919994384) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719401) (lf 127556167467103) (lf 3288719401) (lf 3288719401)) (node (lf 16711950551) (lf 1044946171204460618) (lf 16711950551) (lf 16711950551)) (node (lf 68727329366109) (lf 8117414160427787976742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747794) (lf 119852807815192) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029098) (lf 1004418175020449804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 765686708812726280) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 115454224400432) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 123156577386536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 1098983323579875366) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 9002677717688710758412) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342661) (lf 1044943977549987910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 119859854393368) (lf 115455969345616) (lf 1122313)) (node (lf 128105521160329) (lf 14630469704) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361377491) (lf 105015977476156) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 945857086750343188) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 7600833256674315042832) (lf 13892706439) (lf 13892706439)) (node (lf 133053390700723) (lf 1004400582565707784) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733439179) (lf 122609640243282) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 846770192460939306) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330320810210796666888) (lf 92369446043676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107757) (lf 122605479002132) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564941984) (lf 8560090965708674318344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 990907372917112880) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 8265069181109560524844) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 1044928579018416170) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 76973062094860) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 134152767570028) (lf 3244369) (lf 3244369)))) (node (node (node (lf 92368641532038) (lf 107214598111286) (lf 92368641532038) (lf 92368641532038)) (node (lf 1053944578930204810) (lf 8265123242996786741326) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132995510293) (lf 111063492804676) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554793) (lf 81371108769812) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720655664502898824) (lf 113259361976336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1396180759362191382) (lf 990896930509520904) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 68725718605909) (lf 6124949611188743929864) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 1044928579018194986) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 8043708243428550230044) (lf 14698111123) (lf 14698111123)) (node (lf 8657543217) (lf 105013293449236) (lf 8657543217) (lf 8657543217)) (node (lf 1990891) (lf 8560136001704948105224) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 846774591849726002) (lf 3162411) (lf 3162411))) (node (node (lf 2214797329) (lf 8264979110216524578862) (lf 2214797329) (lf 2214797329)) (node (lf 5436383245) (lf 14965932080) (lf 5436383245) (lf 5436383245)) (node (lf 7449960527) (lf 909804095509397516) (lf 7449960527) (lf 7449960527)) (node (lf 3318163) (lf 1044938474622943292) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 990895279363031100) (lf 90119)) (node (lf 794657) (lf 113261375242286) (lf 794657) (lf 794657)) (node (lf 6241689613) (lf 127556167467056) (lf 6241689613) (lf 6241689613)) (node (lf 16040911023) (lf 76973062258700) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 13087719478) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 136353267253326) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832804051) (lf 14965932100) (lf 14832804051) (lf 14832804051)) (node (lf 141303956283625) (lf 8117477200926966628372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 87970662154376) (lf 8265105194513416765456) (lf 87970662154376) (lf 87970662154376)) (node (lf 100617327796375) (lf 122604674187272) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 630578719991365640) (lf 6510321749) (lf 6510321749)) (node (lf 2056431) (lf 93465736773674) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 117658213859356) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 765703202493775910) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 74772159954952) (lf 7315726437) (lf 7315726437)) (node (lf 3178801) (lf 1044932977064706098) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 127550328799300) (lf 1409359877)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 990889780932476978) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 747678905225494548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 1117010368419266646) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971431) (lf 9150593986731289870426) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 122608834707526) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 846767993437683750) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677893651) (lf 94562832187416) (lf 1677893651) (lf 1677893651)) (node (lf 11585104750433446281242) (lf 105012756250636) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103322218709) (lf 6936723444023752441864) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050873) (lf 134152767569968) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638221) (lf 11274879016) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 1004413778718703654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 9002956938666584981512) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 108863999754308) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 1098987168514834502) (lf 4765048839)) (node (lf 57727112241161) (lf 981901273039798344) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618214931) (lf 12819300432) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205973) (lf 945837291111579668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973579) (lf 7895909104260166680592) (lf 1140973579) (lf 1140973579)) (node (lf 3288670225) (lf 666607518017028104) (lf 3288670225) (lf 3288670225)) (node (lf 16644751572) (lf 1099000918181838922) (lf 16644751572) (lf 16644751572)) (node (lf 114852675792889672658419772) (lf 1044926379994939430) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 1008919572671741976) (lf 3691192343) (lf 3691192343)) (node (lf 499771) (lf 1044957718492545036) (lf 499771) (lf 499771)) (node (lf 1827035) (lf 74771354484744) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 108857020432432) (lf 3326217) (lf 3326217))) (node (node (lf 778273) (lf 95669054717996) (lf 778273) (lf 778273)) (node (lf 44535120437257) (lf 105015709876266) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 765688905688498188) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293511) (lf 1098989372101787722) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926016521) (lf 954870333855924252) (lf 1099005860212703312) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 1135043453861691464) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 103360469008444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 7453331363877431509012) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175837705) (lf 9297933711458680799248) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852236851) (lf 846751503112175624) (lf 7852236851) (lf 7852236851)) (node (lf 120410684874907) (lf 120953527591004) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 101166478819370) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1261025489527668744) (lf 95667980976156) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 139100906021037) (lf 1004406080929234964) (lf 139100906021037) (lf 139100906021037)) (node (lf 843811) (lf 101164197216264) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 127550597431344) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 9298113870836938735660) (lf 1237135) (lf 1237135)) (node (lf 6241787979) (lf 105015306240048) (lf 6241787979) (lf 6241787979)) (node (lf 16040943787) (lf 891813890684928012) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 990895278289092668) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 108857020432452) (lf 1138821)) (node (lf 123156108116112) (lf 119858445107246) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535523139655) (lf 134153237332016) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 8117477196528920117260) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 589859) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 119860995244116) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510330785941) (lf 122610311200836) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641238713) (lf 1098959680724140052) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 8265123208911926280208) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 666609717040283660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 6124985639985762959368) (lf 6510321693) (lf 6510321693)) (node (lf 2023647) (lf 97861098684464) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 136349911810076) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 860285396503117862) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 74774039003144) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 1044932977064804402) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 1044950569250865220) (lf 4630683653)) (node (lf 96218610196615) (lf 1135009369000837178) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223439) (lf 122607492759602) (lf 6510223439) (lf 6510223439)) (node (lf 8121131123) (lf 7748380189865518874644) (lf 8121131123) (lf 8121131123))) (node (node (lf 95117487743115) (lf 15033983072) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 138553498501216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650887) (lf 108858899685446) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 990883183661023270) (lf 16846315707) (lf 16846315707))) (node (node (lf 5704458261) (lf 11677319192) (lf 5704458261) (lf 5704458261)) (node (lf 138001394393267) (lf 1004411577950584844) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520916) (lf 8117315064743311228936) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3162371) (lf 990895278289027120) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 8265096200508301541416) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575865442498) (lf 990896932522786854) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1098953083654602760) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 120958627840068) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 1044946171204337738) (lf 13355786375)) (node (lf 15637749927) (lf 1135023662652096584) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020455122562727954) (lf 122610311954524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863572) (lf 1098959680723877908) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956875) (lf 6420223621556246741008) (lf 9731956875) (lf 9731956875)) (node (lf 3691405331) (lf 1004393985495842824) (lf 3691405331) (lf 3691405331)) (node (lf 51133398278219) (lf 127550328922192) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 91266713518118) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 14362001432) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 1099000914021089292) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695248) (lf 1044909887320358920) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490065) (lf 990902974870536240) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 7822257251347178405932) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 93464864260138) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 801717702841729036) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359055) (lf 134152767570000) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014209028) (lf 1116999920441557020) (lf 1098993765584830546) (lf 79791760605869320014209028)) (node (lf 102815948431499) (lf 116562057658446) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 1044940129527726140) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 9002857866071852417044) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907356971112272592904) (lf 837748700360425488) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1387172460931465236) (lf 891817738707189768) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 9224371956933029609626) (lf 127556167499880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 846770192997908522) (lf 1056863) (lf 1056863))) (node (node (lf 6107127819) (lf 9297996768450533867548) (lf 6107127819) (lf 6107127819)) (node (lf 138551150198956) (lf 909808494965243924) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892581) (lf 101164197445640) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 101167015690290) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 9298167914032467279916) (lf 1826959) (lf 1826959)) (node (lf 7315480645) (lf 105015977410608) (lf 7315480645) (lf 7315480645)) (node (lf 1126030764498567338) (lf 1044936278015803404) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424599) (lf 891816085681651772) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 111056043720772) (lf 1204359)) (node (lf 11611218053) (lf 102266795671606) (lf 11611218053) (lf 11611218053)) (node (lf 100949364644900102929465358) (lf 1004406082942500914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 990868890010124300) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 963883583041880142) (lf 11476787339) (lf 11476787339)) (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (node (lf 16443416725) (lf 12818677828) (lf 16443416725) (lf 16443416725)) (node (lf 16712016057) (lf 990873289130475540) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475176) (lf 860280996711710732) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 666607516205088776) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 103366441533488) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 94569274638376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115941660810297348) (lf 122607895887910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007269) (lf 891787500258377736) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 103366441599036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 120953527566404) (lf 10000375941)) (node (lf 819750800968704134) (lf 123157785346106) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 53331750412305) (lf 12819300420) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131093) (lf 828755799856988180) (lf 8121131093) (lf 8121131093))) (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 12819300447) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 945866978798223434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 846767993974652966) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525670533) (lf 12482723864) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 76972189941772) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 6936741458422261956616) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3285391) (lf 108856349327408) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 117659019165736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 105014501408806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 666609716033650700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 909835988728627270) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 107212852920344) (lf 990902975944425546) (lf 13355901063)) (node (lf 12416524425) (lf 1117010363385823304) (lf 12416524425) (lf 12416524425)) (node (lf 118211795902611) (lf 14966784108) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 101165002424340) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 6420241635954756255760) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 74773166424072) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626072694811) (lf 1004423677276291154) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719037) (lf 9003056034351061729318) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 963870385950048390) (lf 1117015860944044056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499741) (lf 1004396185324437524) (lf 499741) (lf 499741)) (node (lf 12987084341976450596896) (lf 801715505026449416) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408153) (lf 127550328799280) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 11543314476) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 990896932791222314) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 909804095509233676) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490127) (lf 1098999267706437724) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79174032212100) (lf 11543273516) (lf 79174032212100) (lf 79174032212100)) (node (lf 837765199746654346) (lf 117661569302606) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 46734814781461) (lf 1099000917242314812) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583272) (lf 945837291111743508) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 82209907429036952849055752) (lf 963849490866438160) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1396146124410372118) (lf 122604673957896) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 68725987057755) (lf 134153237332076) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 846770195682263082) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 1134992876326420508) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 990873288258060308) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 7453331357280361742344) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 101167016017970) (lf 3227943) (lf 3227943))) (node (node (lf 2214830097) (lf 100067235512366) (lf 2214830097) (lf 2214830097)) (node (lf 7315480589) (lf 14965833776) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 846753701128798220) (lf 8389500973) (lf 8389500973)) (node (lf 3359067) (lf 909830486070214716) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597587) (lf 3260781) (lf 111057922768964) (lf 1597587)) (node (lf 15302230184) (lf 113261912113206) (lf 15302230184) (lf 15302230184)) (node (lf 131405532717199) (lf 1004411580500721714) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 990868891083964428) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 1117009268907638868) (lf 13624500363) (lf 13624500363)) (node (lf 103365704237196) (lf 123159664394326) (lf 103365704237196) (lf 103365704237196)) (node (lf 65426781003847) (lf 134148203995204) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 1098959680724369428) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 10469212184) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1004400582834143244) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 8559955857719852957704) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056893) (lf 12348686384) (lf 1056893) (lf 1056893))) (node (node (lf 121506572230797) (lf 8043618178033072422952) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848834) (lf 105014501081126) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 990866690986868744) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 990895284463304764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 134148204101700) (lf 1006706695)) (node (lf 1035927981531652230) (lf 963883575726948424) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 108863999959110) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320661) (lf 101165002260500) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774698310208405636) (lf 981863889643962384) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719377) (lf 12818677855) (lf 3288719377) (lf 3288719377)) (node (lf 16711950549) (lf 1044957722653294666) (lf 16711950549) (lf 16711950549)) (node (lf 68727329366077) (lf 8560136018197622521894) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558232961156) (lf 123151745351704) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 990868890211549196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 8560054936911655288840) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 120952453627952) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 136350717116456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874311) (lf 1099000915765919782) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 747674507178983436) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162439) (lf 108864000065606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271623) (lf 1597464) (lf 1098993765584617552) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 1117012562409111624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 103360468910140) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 990893083024130068) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 8043555114444149587984) (lf 13892968591) (lf 13892968591)) (node (lf 133053122240658) (lf 105015709597704) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003542139091) (lf 1098993770618060882) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975676) (lf 891806189405732906) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330320810210796666888) (lf 6862963500321660567580) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107741) (lf 1004400583371014164) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 801715507710803976) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 1098993765584617520) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 113261241024556) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 105014769844266) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 1098955282677366796) (lf 7315742795) (lf 7315742795)) (node (lf 3162451) (lf 891816085010546748) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92368641532036) (lf 927848737836482614) (lf 92368641532036) (lf 92368641532036)) (node (lf 1053944579064422538) (lf 9150566958536455831630) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327672045589) (lf 111057050353732) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130805) (lf 1098959680724041748) (lf 16712130805) (lf 16712130805))) (node (node (lf 720655664502898824) (lf 7896161305839299887120) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 1004423672310235144) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 630578717843881992) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 93465736675370) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 113260167282716) (lf 12550627467) (lf 12550627467)) (node (lf 175925887369248) (lf 81371108990996) (lf 175925887369248) (lf 175925887369248)) (node (lf 1925315) (lf 846751503984590856) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 7748479285549995622450) (lf 3195179) (lf 3195179))) (node (node (lf 270361) (lf 102266258800686) (lf 270361) (lf 270361)) (node (lf 7315628113) (lf 115455096930352) (lf 7315628113) (lf 7315628113)) (node (lf 7449731119) (lf 76971183210508) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 103361341423676) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 1044938474891575356) (lf 155655)) (node (lf 10805813393) (lf 116559910174766) (lf 10805813393) (lf 10805813393)) (node (lf 7315431437) (lf 127550328922160) (lf 7315431437) (lf 7315431437)) (node (lf 16040714415) (lf 1098955282677530636) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 13087752250) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 138552290541646) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416787) (lf 115455096930372) (lf 16443416787) (lf 16443416787)) (node (lf 17249018101) (lf 909808495837659156) (lf 17249018101) (lf 17249018101))) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 1098983321566609416) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 8559919828922833928200) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 1044928579286925354) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 119857237147676) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 1004396186532397094) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 945830694041976840) (lf 7852597349) (lf 7852597349)) (node (lf 3211569) (lf 97863783186482) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 7248412740) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 136351656640566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 1004423675128807474) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 6936723450620822208532) (lf 2007157) (lf 2007157))) (node (node (lf 3020136461) (lf 14631329882) (lf 3020136461) (lf 3020136461)) (node (lf 131403384971407) (lf 136354072559706) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134471) (lf 1004418178912763974) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 91264028901414) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946329107) (lf 954857684640038936) (lf 1946329107) (lf 1946329107)) (node (lf 11585104750433446215706) (lf 76972189843468) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890928797) (lf 747672309497905160) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050849) (lf 103358656905264) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506840682637) (lf 1134999473396187176) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 91265841102886) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 8560280116893024223240) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 111063023042628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 1044943972449714246) (lf 9597689991)) (node (lf 57727649128457) (lf 1008922871206674504) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222141603906) (lf 12348809296) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 990873288056373268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154255887) (lf 8043483056850111528976) (lf 3154255887) (lf 3154255887)) (node (lf 11215841098488869093392) (lf 1004384089891045384) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644833494) (lf 115455096930384) (lf 16644833494) (lf 16644833494)) (node (lf 114852675792889672658288700) (lf 91266713419814) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 13825064984) (lf 5838675991) (lf 5838675991)) (node (lf 4094124077) (lf 105012756578316) (lf 4094124077) (lf 4094124077)) (node (lf 1827031) (lf 891787497708060680) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 945864778902454320) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 9297942734051098345516) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 860290894329774122) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 6936741460621285212172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342663) (lf 120958627840080) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 963877533110681628) (lf 134148204101712) (lf 40134926082057)) (node (lf 102816082665643) (lf 7896161339924160348238) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 1004418178241675324) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 846758099175309332) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852154901) (lf 1004406080123928584) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029675210) (lf 122610311331932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 101166478917674) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 81370236354580) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 945857085945036808) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 1099005860212703280) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 117659287601196) (lf 1564823) (lf 1564823)) (node (lf 7315529803) (lf 122607492284464) (lf 7315529803) (lf 7315529803)) (node (lf 16846250187) (lf 909828289194442764) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 1044938474622844988) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1044943972181000260) (lf 1204357)) (node (lf 319523) (lf 123156980039726) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 134155384815664) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 909804097791148044) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 589891) (lf 10403029131) (lf 10403029131)) (node (lf 59927477755949) (lf 9150566961834990714964) (lf 59927477755949) (lf 59927477755949)) (node (lf 134704470319253) (lf 127556167467076) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114361) (lf 8117513229723985657876) (lf 16712114361) (lf 16712114361))) (node (node (lf 10134659219) (lf 119856431841296) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1004384090159480844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 666607514862911496) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 97861903990832) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 138548935098396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 801731999512805414) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1098953083654275080) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 1098976173398556722) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 115455969345604) (lf 9463472261)) (node (lf 127005338443943) (lf 116560715481146) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 1099000916571226162) (lf 5436465169) (lf 5436465169)) (node (lf 8389566579) (lf 8560036929110215540756) (lf 8389566579) (lf 8389566579))) (node (node (lf 95118293049483) (lf 1117015865977405536) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 138555109113976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430036119) (lf 122608834936902) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 91266713255974) (lf 16846250203) (lf 16846250203))) (node (node (lf 5704491029) (lf 100060390408216) (lf 5704491029) (lf 5704491029)) (node (lf 103916399583387) (lf 909832137485139980) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008927827197329564) (lf 747672312182259720) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 1044938474622779440) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730837) (lf 116559507521576) (lf 121508719730837) (lf 121508719730837)) (node (lf 963883583311200390) (lf 1004423674323501094) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 666609713886167052) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 127555697705028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 774698305241579536) (lf 111057922818122) (lf 11208351879)) (node (lf 101716168335497) (lf 981902372551442504) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222074355730) (lf 127556168122472) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498644) (lf 828760197903564820) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956871) (lf 8043537100045640073232) (lf 9731956871) (lf 9731956871)) (node (lf 63225878437907) (lf 860280996443275272) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278171) (lf 7248535632) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 9002956955159259398182) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 1008926169741606936) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 860278798225293332) (lf 8389107771) (lf 8389107771)) (node (lf 12986944728738600452128) (lf 74774038839304) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178773) (lf 111057922768944) (lf 3178773) (lf 3178773))) (node (node (lf 778263) (lf 102266124582956) (lf 778263) (lf 778263)) (node (lf 6107553867) (lf 122606955561002) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093924) (lf 101164465389580) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408207) (lf 990907379091210322) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92918464454791) (lf 1135014318951071772) (lf 1098999263142969436) (lf 92918464454791)) (node (lf 129205167038635) (lf 9298113889528636407886) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 103361341546556) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 891794094777991188) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429028706310520840) (lf 7822257235954015617040) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 169332575715348) (lf 1004411577682149384) (lf 169332575715348) (lf 169332575715348)) (node (lf 9224371956382669815962) (lf 127550597431391) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 846770193803214890) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 954848888547246108) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 1004413777510744084) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 1098979473275912200) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 891813893235064882) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 136350985551916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5033730061) (lf 122608163455024) (lf 5033730061) (lf 5033730061)) (node (lf 8389501035) (lf 101164465881100) (lf 8389501035) (lf 8389501035)) (node (lf 3473751) (lf 8560181066288524214332) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 945866977925742660) (lf 1597575)) (node (lf 15369347241) (lf 954863182198407222) (lf 15369347241) (lf 15369347241)) (node (lf 100949364644900102929432590) (lf 105015306387506) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 1044912086343876620) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 13826023502) (lf 13624270987) (lf 13624270987)) (node (lf 11611234445) (lf 138552693194836) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206549) (lf 7248535620) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812360888) (lf 9003001981259928535060) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013723795) (lf 774704900767711256) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1004396184787566604) (lf 16644513974) (lf 16644513974)) (node (lf 8389369885) (lf 7305577260705321746440) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 12348588080) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 9297933724652820332584) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 860290894061338662) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9002902895471056437256) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 891816092660973628) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1155205) (lf 3375485) (lf 1098999263142838340) (lf 1155205)) (node (lf 1035927981531660455) (lf 136351925076026) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6510223433) (lf 12348809284) (lf 6510223433) (lf 6510223433)) (node (lf 8389566549) (lf 6936741465019331723284) (lf 8389566549) (lf 8389566549))) (node (node (lf 95118293049477) (lf 16913031292) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719405) (lf 12818571332) (lf 3288719405) (lf 3288719405)) (node (lf 15101255893) (lf 990902975072010314) (lf 15101255893) (lf 15101255893)) (node (lf 2072701) (lf 7453331373773036159014) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 116553870278680) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109979) (lf 122604942393356) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232471708) (lf 765686708007419912) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293443) (lf 111055641018416) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939732) (lf 8265123222106065813544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 91266713640998) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7748299120674179547148) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 108863999836230) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 13086818328) (lf 9003002010946742485066) (lf 13356032135)) (node (lf 15637881001) (lf 1135024762163740744) (lf 15637881001) (lf 15637881001)) (node (lf 133605361361107) (lf 134153237889140) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 891813891221798932) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 6862963493724590800912) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 122604673695752) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 1044950569250971730) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 1098969576329019430) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13745439023113) (lf 16643981336) (lf 13745439023113) (lf 13745439023113)) (node (lf 1024061) (lf 105013292957716) (lf 1024061) (lf 1024061)) (node (lf 17248821469) (lf 7305712368694143107080) (lf 17248821469) (lf 17248821469)) (node (lf 3424537) (lf 7248412720) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 1116987273641525292) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 1004423674591936554) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093864) (lf 76971183046668) (lf 136355080093864) (lf 136355080093864)) (node (lf 3539279) (lf 127555697737832) (lf 3539279) (lf 3539279)))) (node (node (node (lf 756683911430455428) (lf 13087637548) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064430763) (lf 9150548944137946316878) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327135158293) (lf 108858027065412) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623464) (lf 990873288056537108) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 79724190736521) (lf 9664266256) (lf 79724190736521) (lf 79724190736521)) (node (lf 1396180759362289702) (lf 945830694914506760) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332555816989) (lf 134148204101727) (lf 53332555816989) (lf 53332555816989)) (node (lf 14093889000144529899614) (lf 891806189405896746) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698127515) (lf 7822347314543632957468) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 1004423673115541524) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 846751502105542664) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 1098979476094484530) (lf 3309863) (lf 3309863))) (node (node (lf 270365) (lf 837765193034842158) (lf 270365) (lf 270365)) (node (lf 6241787973) (lf 122608834625584) (lf 6241787973) (lf 6241787973)) (node (lf 13429788191944845590572) (lf 8560136003903971360780) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391835) (lf 9002920938456868274236) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 873778601320824964) (lf 3285391) (lf 1098989367538040900) (lf 873778601320824964)) (node (lf 125355869667460) (lf 116560447045686) (lf 125355869667460) (lf 125355869667460)) (node (lf 131405532684431) (lf 97862910869554) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 1044912086612508684) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 981902379597906006) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 134155384815684) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 6936741474914936373286) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 981877083783626776) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 105015709630476) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766869) (lf 666607518889443336) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 120958627840048) (lf 8658034785) (lf 8658034785))) (node (node (lf 88521223348365) (lf 102265856147496) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 91265841004582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 1044909887320621064) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 1044938479991849020) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 909835981749305414) (lf 1543577607)) (node (lf 1384489) (lf 1008919572671742024) (lf 1384489) (lf 1384489)) (node (lf 12396644407632502259728) (lf 122608835559494) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139104664576213) (lf 846758097833033748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774704907479523466) (lf 1008885487810838544) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288703017) (lf 860264503768612872) (lf 3288703017) (lf 3288703017)) (node (lf 136354475983060) (lf 111063493083210) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329235005) (lf 846767996659007526) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 954848892909928580) (lf 589848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 1004423672578670604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 765686710691774472) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 127550328700976) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 138549740404776) (lf 270363) (lf 270363)) (node (lf 44535120453641) (lf 105014769352746) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 8560036924712169029644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 111063023091786) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666164743) (lf 878301993364799516) (lf 1044956066809086032) (lf 22541666164743)) (node (lf 1400875) (lf 15033172040) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 122608163520572) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 101165002752020) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 8264916043329066860560) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 101164197339144) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003542139083) (lf 1099000918718709842) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 93463857463338) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1261025489527685140) (lf 774704902646890524) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4094009373) (lf 105015709696020) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 846777894142705672) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 1044956066809086000) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 8043735273822407524396) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 122606955888682) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 828760197366693900) (lf 7315742763) (lf 7315742763)) (node (lf 3195219) (lf 909830483788464188) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1138699) (lf 963877534855512118) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 123159127523406) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 122609103093828) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 891794095449096212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 79724123619464) (lf 8043735258429244735504) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 1044909887320743944) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 828739306377019400) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 1098971775351947306) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 8265096193911231774748) (lf 14698111115) (lf 14698111115)) (node (lf 175930450870304) (lf 122605479493652) (lf 175930450870304) (lf 175930450870304)) (node (lf 1990851) (lf 9002857859474782650376) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 846774593728774194) (lf 3244331) (lf 3244331))) (node (node (lf 6509830169) (lf 9297996778346138517550) (lf 6509830169) (lf 6509830169)) (node (lf 6241787917) (lf 122609640030256) (lf 6241787917) (lf 6241787917)) (node (lf 16040943823) (lf 945832893065232396) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 1098981670956695612) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p30938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152421444e78a8a139a1f0c38f07c10f6e1c783da87b30e3c1ec44238a92108a210c5490841109e2a4842686130dd4184430d86ea0c32187c375061d11861c8846086830dcc1a0433b86e60cea19cc373067111a61c8846888c70e4423143b3871a0eca25ac54709690c2e1ba830a8ca7035432943b5871a0ed21d8c38d07610eb61c683ac875f0e341d743dd871e0f721efc38f07bd119e1c8846689df151427744eb8a8a13aa274c54509d113b62a284eca1130e3c844455b8a86156a8bdc38d22f545661c89158a32f165488850c786ea431a8cac103009e08e28c9c15f232320043abc82d0ead463e08a813ea31b0aac06c918b81a201ca8c4c50722c9461e0168394a30b125432651838aee192a3f8c8070fe11e564168794a30305d40d94e33846a08dc005856d044138b67168e32a2ff124c09d45b18b6216a434b517d8e2a0aa40f7517b80ae16cc1da517981b2035400f4395870a0e528bbc53b0e461542761c7230a1204ac8b590fd22e111961c884649c5b45dc716847f1d8545de23b84731c51456e019915b22eb15b410f51738b52442c005823aa2e307dc1a48169031d40ae23b902aa05b11fc23b902ca2df05fc06681ee8ecf1ec43b35165840a45922aac53b0aa945b6400882b905a20aa8b5c53b03f214242a851698b521742708c3ed080e3842834ce97206e11d48344ecf8df61c0c36d44658c461192719ce331d9e11d476450019706337c23a8c9e9cdb39b480084751fd5459e7a18e4d08ea3d72232c11f08c9459629d87230aa2437c1c0433d86e60cf28b1c5df010615ac13188110f071e8c3c15161822a119a8afc5470a86130a8aec6fd0dc1456e025823aa2b315142a38460a2af16c42d68714a2ab099c19d51538d520cf240bc39108c91d0e40b87fb0e8545461c685a707611036809901f081a40a28a7c5a9046d0cfe1b9833ea29b0dcc354833ea29717ac04e827aa2931c6431986c69ba3081c05a810085630ddc1584dc78b2a088a6e2cdc51b96371c1428df89b9741d41408dca9b8b37146e882891bb5424e1469092a28f03944685145855a450e30286010b0144f6108808304c93836706913d1c020fb470e513d9c1a44f41f58e04a2830f1c2c48394a27f0924185823ca27b0fc4706ce0f1c1a100c6fd513b807204da6dfc247048236fa89ccd2f1a9e090c6d44ea79d4e091479f513787e60fbc81a513586e6185430c833aa26708440458264a2630a6c89547b98ff61ee2897c5950c9544b601b821aa25700dc11151298d1e0c6a893c6d9224b124432647518f461d42891c5750aee1ad2890c56f0ae21ad288fc12f031d10962a180d3084944760688100a2371c741bf46e5816a02bc372804f003d44666e9829b1e4d445e87d87250e2944561c685490a8e0ed2889c20b21f10416045826281ff04140eb80fea22300e411040fd81a603f2887c11f08d1443639f87b4a217164c10f5109871a014406e83b4a1330bf484c5107803e052c16a830aa20b00dc10f510381260f6a880c17702e60f6a87fc547213e007c0b881eea1fb1ffc3b0c83b0ec143ee35286a30b0143e606881028187178c30440bf817e003406150f781260f7287acf5707da3d2a704ce09204e43c480a4e099c120fbc1f68e189c13413c2038e089b3336146d083ed1b3103c60e480f0a1e71a9c29186e0a1e30fd41f68dfca0f3152406e9078a1df024c1ef50ed8d56115c27550eb8a460da437150e99b0a36842038d04a1cf439c81384051c31439e20184091bf9439670a9061080e408a871c0d101fd438629d820521ba154c86fc7ad100b201c40250dd840a0e0a86dc0352156007a86cc6a102de0c9286bc6430dbd4356311811f05b906f630985810cbe193a0ddc1bb03a606f2869c5a1008a0e8a39fc8350e7d43460d880c0a19f057c866c7eb10861d4a865c72f0f65432619781eea18f19b40a9830aa18b19ec3428714a187058c860c677217f1d6c403882ea17b075c0ea82b10e160c3285dc1450cb20bec33b8793108620a285cc6a709d505062c9821c82770504007813a80fb024405c407b80fa002c03d50b78d0242d63488714a1630e3c85850b3a15604da858c5eb013a0f72857cfa104923afa856c6b1067542ae088810f03dd1f86124821a8ee31f843b850798c0e1092157c377055d1f162a4860708511b960cb819f015e07bc08787c48dc71b8c37c86e48f8b02ec00f8197033e41e23bcc54908491cee39d87788f7b1fec3e2472f8e5e1ef23f0c83310251dee419877a8e6b1cd43f048158b3a0e82399c73310291efe39987be8ee720d43b950a98b2640e2155c3770555429e3b988350ef9429641987708eff209c3bf50a3822a122409f50a190061d2e410874aa13f05340a8801e8297053c0a5801ea13b1a9c0bb84eaa137031c15e80f2a133015c11d509782260b7284ac06f00e2007a329c7010dfa09a4157464d8ca615c4326509385220a0c77a509188063672847c113211b186416e508b83aa07740dc508982e605dc1ef5087a10e3f0c2038fa6a10f0fd41f78fb0a10b0e3c8428ff5080e3f7a842c3f507de3fa27b8cf9b1ee20b947e6508383ae077c0dc508185fa0c5a83fc879057a214a47cc8f920fb297c21d88f691f310dc21c842b11f141ee027907980a607ba83bc035027d41d6149828f05123712839c20506fd) (ReplayFast.packedGroup 6 0x1ce62168a848bb305d48a945d7a2a613f630c864e83a305ac27e911e82b7175c2b685d881e307d43a6876501e1038e0a4865b03a21e5c17c40e182d207d4071818b01c203943b4875702b5038e3b1875f0eae1ce4071815aa5234a440bd82d8a5370104114527b8c0e49ea94cc06302c54a4686a929105b54a5e2f4827aa52b071c0ad5293825207cc0c746c98d3a1b22948c62109d54a3e0188074a51b441c03a528b8fa6200a944c171026606d2943c2cb21b14a161658324a507141c0ff916ea503044c16c516fa33245bc363527fa2f20ac293ec391071e13a293dc0dd056149e632d82f8a3fb10f48fe5277a0f2452c8cf5275802a04da8ffd1ff0fa149ce0bd81eea4e31be437e84ed24df077c3bc526d8ece1b1a935c269055d49a6399856aa4cb08ac15682ab0e164992933c22b056249960f2830ca4c7099c8cfc0dd233d1e0639b8780a4c31ccc3da51f18e3a47c41c1525fa15604f290dc373243549760189107003d496e0ef8102a4b31d5c3d48382a4af17ac3bc525583e604ac0b291a7a34e0632929c1770a3a06e2928c1130279493e1c9812b1ce543d687a8f38a49b15bc2bd864ea497165410e483f84f209d42f5883ea493086c10e800d0ade09e2923d2471ff948ee136923aa48f37d42038fe0a48b3a2c833847f204d1fde3fb87fea4870e040c892418eca1eb2911d2231eae3d4c2018f38a3bb1c148ee523fa3ce1fac91ec7fd0aa941ce3919072846708cc91dc2d1003d48e64028552a46f05c40b99094a46b02c487f523380b6058a918c17102e6007a917c14502c51f3e3fb87cea45b05d48a6522b82e204cc0db51918aaa46440b252298df61c0c37052258e4e4892913c115091204f2912c6a90dc1488e39184f121c148863328714a43f0f3c90ec5fd0829486e356833d0c3b187438a52198072088a90bc5e904f94856358833ea4271a9c28d86e0a42305a41a48190a41f0d7438e8380a41b1d2c3d58382a417099c37c86fd067e077c8ee52098e0a0cfa903c3932029468e8d18554a40b08143918554a4071c741c086c9240320943d351ff8fda12928e3c727238d47f6101806323f715548c88162a3f30aac158860104f547de35083cf09b147d63b087a706fd47ce1bf91f1a34a058a8f7c14b061947b60658416a3d71acc27751e9816602b400f51e78732479632d91e3829212928f0c03501750b5e356817905ae0d028efc0d123bb099c157483f830213b23b3c767107d476e10580d3020547660688dd0a3af012c11c40f181e206428eac14702c5474e0bb84eca3a311dc81051cf8b660eca8e6c69d09b1472e0c086b309d94726095818ea38f14a48e2c2090ab5470e285854ca38346f43d688050aa946fe06882aea37b1c8c1c051bb8066088287ed0fd032146e686f8552a36f1c8c2a98809236b1ebc1bf51b3805e46c604980c0a35f0fe46e951ad832243f42a951ab8e5a1eca8d4c033227d469e3b08754a34b1d6c3d651a390121ebc83951a18886135a8cfc607055d46762d385d4a3370a6c896517d8e6a1eda8b7c8250ffd458e3d6880522ed45563dc876ca28b1e0c3b75141807244fe2c98220a26f3c8c78b84071b9d441e023804903dd20460e8881080e7004c03950f18066086a872c71b21af143c8cc50bd88e6390284dc07d017203541554dcb823e188c16f484b813e03fa372c0350dc921261bb917c908f08448b14845a27e08e2421c375220d20ee1bb914490730a346e545518e3e154241ad0e721c920ce2a2916e905b0fd489b4827804e4502410c37722a904162f08104902b076485e4807870e20523fdc3e721e11fe639290d684cb084413242638422098a3d8c2012135154e29d8552873b0e1c1ce43a3870e0e8a114c20f0451089e107822688970e2c225439f870e0e7a1d0c38707410e961c383a4888f0e2c223444f8716113a224c38b0891136629e84d8882b150420a476b8f621daa3d7c7b10f5d1e663d887988ebb1ec43ae41d1900e07423b2c8070ec91f5640387d48f47201c3fc474d900e1d323adc8070eb500263d180088f171e8c3c547458f461d1239bc7fb0e6d1f8e3fd87e28fa720843e947cb90421f2a3f4c82d0fd11e4641687908fdb20b43f647c9905a1f22412c83b10711fde41d87f68fcf20ec3f3479d90761e723c7c83b0f1d2036421880c8e73210c39c47f590861fd23f5c8430fd51f3642187cc8f37210c3cd479390861e4a40fc81f10491f6e41387da8f13209c3c44749904e1d223ecc8350fb11e1e41a8786901720cc405472d90661cb23eec8330fb91bde42586f69083211437b481190921bda407c8470ded203642086f68ad720342b5480b901615aa3b7c8110ad51db6407856a83a31db40e8476b8ede07423b4c76b03a11ce63b481d080131ce400447378e6e0022398c73100111cb6396800889af14f426b44a38a7e128a250c53f0941129629f84a48827150420944178a82105a226c38b0899466629d85508a9b14ec2a6454f8a76153a8bbc20522ed456e125915aa2e709348b950b98a8a42e28aec70522b9454e1b99152a2c30e448b050998b66426286ec72321b944ce2f09132a2030e3c8805103871e440a887c623221d43be1c790eea1ef0e3c87b50d3870e434a876c54521d942b61b990aca13b148c84e47e180721f82156c37705590ace1bb82b28853)) (q (ReplayFast.packedGroup 6 0x95412b8b0717ba33ca585c37306ea0b6416d85710af60ddc00c827d16f6326c62482350e121c0458a8b0b16a644c436e8b6316ae1af41508a12962b0dcc1ba82d905b615c42bd8377003209f430592e516f64c0c58a8b2522620ba462d4b1588fe2c54898930e962b0e1411a820f163e2c5412a82570bbe2afc5ee8b40a61f11fc1c28235041e0ba46188bc704aa095c2ef8ae318da2f76413859f22a92dee64d8cf5189232545bd8b4708fe2f746294c41852e2d3a5eec385046a0dcc1ba82db25ca15ec11f825504ae31045808ced18122f7402088270b3e0a843d990a5044d4c0e981858f0b163252981c37306ea323c2c6930319e94c3600980bc973b00bc5ce530b801e006405d52db8c160b6a8a7c5710aee173a899c37306da02d41b7431986ea1a5418c510d878a0e8264dc37306ea4c0a647c2c9193531261b98375250131061b9837726192b262ce8ac8986b01a43a185c495930ef42e24261856e0982167c59d0b8908d656482cf04692ed60d580c095db1a2c2e74add81be02ea247c49302790e860138395221a01a2167c37506ee09348a742379896100c629423595922ed41ba837725b6323c991823504fe08dc11f8249186a2b7461d930f070a2bb42ce80431822084c985872f0746126c16785db0aea15ec405823d0c1e184400a8c571892121c40b42cf976a30ec56e80430e5e0e8c24d8213186a009c1c2837506ee4c9462b82cf00fe004c396823d021a15dc624848f02122d7a167cc3b0e5e0e84205877b04260dcc1bb827d262a0f745e2880b1882022c89982cf0e594c965da8c3b15ba010c39783a3042630d401383850c1e4c945af880b262a126c1098add176a30ec0218c35004e0e141ba837700fe004c00c823d0aee1cb40868c490912205a985c81326154c963078213070a042423f83950f661cbc405872d00fe4c561b9837704fa30ec5e283a10bc2102c1ee8c40a2eb0dcc1ba88f1059623aa11bc37506ee38ca11ad323191e08d41248c35046a092411f92db176a0dd41bb8aed264a45d40139315187608dc021806901be02f4009823d0ada088a993c56d22554c560138bb525b62bb411a8249047e00dc11bcc3b17d22c7c0219314846b0dd41bb8235001608da8bad2db15b908de1ba837722ea08da576c3b9078e2bb2992c74510322ed4994932726494ca65da837506ee15b411b9327847e0924985cc3b0b3a4c2a992c37506ee08d4005821ea6474c946274c8fa646323c2c68ceca64b0dd41bb82491c654c8e2c2858919294b6e12592da93230af44c85321821a1cb298fc14725524c7685f815ea637136c230531986ea0c4a98bc375062d4c560728068a62715ec325448f822a123c40b53118016005409e52e386ea4b8a987c37306ea0ddc16d82d90aee005411e4c9b86e60dd464d9303182d4c36048827c999733b41fc8ccaa61730ec1dc85c4a6134c143da53078bd6027413e53058e661712970c5df10152eee1249110976b0dd41bb8bad8b66015c11e4b9d80ea2e5e00980ba873b16741ce4b9389b643ba5c6c04d07652e261b98375023e188c1704b4f86e60ddc97a4ac9975a2d3c5648b8d172d2b265d68b9d15921c241b98701053644c41b58595162306c436d4ac997122ed497081eb03b22c441488b9304aa2b2407d80e511c20da45888b89169e4b840f581d91726095456480fb01ca232409488c0973b2ed41b98b9d06d92e361b9837505d20b8c5dd8b8d2607186416d4bad976a4c0c5dd837506e64a045c69305175a0dcc1b58b9d85362c442038b9c975b4c0c1ba837325022e343848701175a4c1c0d786db06d92eb65da837506e64a045c6930325c2085c9839131035e2c442048baca60f2eec982c2e5172d4c0e5da8b9d080e100c5888bad2603125c0d6813aa5ff006409e52fd8b22193a97dc37525f31a3c18b52f7835a41da97ac09104e94bce3378316a5e30f042ce92ef80860e8a976c5a707654bae308810d08954ba624792e7822a04f2972c37306ea0b6c16c8571001e0882971c3150e020dd438783130d2d4b861ba831317254b7e01992dd8b2a088296dc37506ee012c11a52d98696052432d82cb05f2446c3c987a488bb15dc1d8845d09691876310861ca5af196416582f69f9b18cc7e6526b803e45e493552d58416156a969c63f0c8e450a968c2af056209ac1178580a43b032c90e52cf8cae051c25246eb81921fbc3f587d30ffa105c37592c0a59b060435984eaa2df1c6c8b752cb83fe018c21e9190a5930334067801ea58f1a7c19252c586ca4532961c66b061d4b06101843d0aa90bee32d814905f521063ca879e8f3b1e7442052bf9e920eec79f52bd8aaa4ad43cc8808a577121c25a50db8122436a95cc09101814ace95989eaa56f10c44be50fd83f205ac27b90fd23314ad60a2865905f54ace2fa8aaca563054c25a52af83fe058a954c6570ce541560a292a8823b38344169019080e415208cc11d023207ba4c4c50b0a1a13cc4c452ad8a1614342828982a55700340098078a5531c7c8fdc1ff23f528ce34f869d14654a9e005801301814a960fe92a386ae446a950c37302ea07ba94fc51d0ab549e60ba833ea45f018c917525784f217fc92b51bd8c0e03742134327829249e20d0c1a12155098613083470d4205bc8de8327253b1e743d3522d86ce48b23b1c2052379) (ReplayFast.packedGroup 6 0x167458b4aef8a8e15245d5917b194d2b362a3854915de45ec5664b338a8a15241f6910308892c5e2a38549187e45ec5ca4afd8a8e15249a649f9a14a1cf23e3c09104f114c634785308dff1d143e345318a86151c24a84be89a70bf416d44d186f60de65bf837b16d20dec2a483790a8a440c1f68b6e893b150c2a284930a5d0dee4fc8379035a150c2a2852f092627e21bcc9f900562c3c249837906f6103e0d7813a86f71c1c37f85430a8a1b7429643798a622cb4590935516761c440f6854703b614e42a285490b2a465c9438497093a2eec12a8b2316360ac407d829d273220441bc837b057a2ccc5028a0b141a134c268840e8a632c845a5935516762d1438881ed0a8e076c2a2854922f6124c2988b4d232e095458d82b101f64e6415e8a0b140e110c50645318a92151c8bd8b13092616149aa8b3b07164d6c57e8b1710464e0c2a185450d6e1af429881af16452c5e2cf820f0b0a202c4fd85dd162e20445994afd88e62ca24fdc2110b0a4b824fcc02b0e0e1bfc5bb89f90db61b842ca928722620da49b28b2093f32ddc01587110e0e07b42a181e30a8a2bf48c293a326e64e3c14b82af067e4ddc6758595271a2eec5cd8ce71772302c6388bdf185a0a8418f89f909ea27ea5cdc1e30e0e0cfc0f68711055e2e6c6018c2718d62f5c5d79359863e0a844fe4b9b83da1c4415785430a8a1b045f78b9b26b22f229c7c0391b8e4e3a9d1c71103da150c2a28b3f16961aec3608b4d16461654943829517760abc58b8b1b16264d661508a0d09ea283a8c2cb210e1a1bfc9ac91850d2e4e8624a9384a6b300e46e39359271d461614d9377230a33aa9c7d37719d733e467586c118e94dde9bb86bb0d7e2d2c9b98c70a6ef2cfc67386bd18d64dce14d935983560dc266ac2dd06812bf65bb802b0e0e078c57e935919aa2cfc14d829718d60cfc51cc34514714d662a28aa899ab150c66a4cdb82be31368d2837e95fb2d1457e8c4d0a8615145548cd589e62ab257ec0391b8e1c440f687e12432086c15885830ade15c411f825526b2336c6018ceb175e323457e8cd500820f1c23989f114260ae41d04cdb8a8615142a483d91552336c27992b299b7330c2668cda96ef2ddc5bf802b161e15142a4910307e22dba5b9d2690b8500ae015937316e5122e2459158a6e700ac9d093a297a32f448bd8b86a6d31aec31c431d8c6a2a5a015cb450056162464c402b968a4e3c5bf937719b620445ef9369227a027c2a2854907b2176c2b78c9900560c743d98395080a11cc6738cf9093a4dca18ec211063a09fc90c53a585424b929cdc019027d44f62a385490b3e16749cd431d87161dec405913d0c22183418e8c2d271a33e29b4d369195e0ee464c4b7388022dca9d1c407081232329cec113026d4e662a3854527394e3e9c793992743124c9c2539f8b3e01041228226a73b24044878443120d4e6e657917b177112760d785430a8a125c24e5355891a4d528b1c2050e46458c1c1539996de0fd45bf4b6b8a8e15242cf859d16a245ec5b5538fa71e10149cc44458a8e15242cf859d174a45ec650439b888a0e6c396539987e631fa9cbc5470a92167c2ce9395974245ec63c5393809601e29c8c5470a922ef48bd8cb0a6b3151c2a29358a71f32e41f78c8c9953151c2a4859f0b3a2ebc8bd8ca8a71b18649c5c11305bd4e2612a91ba99e300cc1114c938a8a15248814b4599262d14678538788d64e162a18547098145b68b68676891f044c01c848e8ed31fb43b453838c7219bc249915ea703464c8cc537f80160eba9bec29b26d944560269114a6f71a3c8af53798a8e15249a5537189224dc29bbc5470a8a15241ed83d9003215ec234537586820dba9b9c29d250d4dc62a185450a5920462a28549093f02742f583e0893b1b6429844118c320b7a207c49f093a10442078810997b124436e4b45968a0fb465e536f905619da9b6c59522554dae2a38545269d4da62a385450a920eb41d7857500260f829b3c32906d54d9609d870703d21bfc386913b0db6044c2ca864317764d8e1878316a6c3150c2a384c6a50f00e46e34b458a8a15248818b45080e33c23cec3690dc11a86350879d250d4d7e90086c6a6bb0a84113535b8a8e1514305860d16764d6608a8468a6af19bc26153558a8e15149a85353822644ea8acc61722b14d4608a8462a69f0e44887534d965a45ec589534b809a0eba9a4c657028e1c841c187a90eae1fb44158163268f12941e08676a68b1acc0c0833ea687142c339916d2331473e02b91cea56f4adc4b95341848e171299fc045044d4cf696684eb02ee0dba99dc31d06dd4ce635384e6a66f19a42c053358bd60f7a999c17709dd4cc6264866109814cbe33784c8a65b1e4c3d2837ea6570bf411d53298b3e4a6a992c73b0edd4c8e3b98730a62b126c260530f85fa0b72981c09b013a0cfa958c66d256109b6136817d06714b9611382c70f121dd2921c0190181449e26d916099e72d4c3394cdd905219da64dc0190179323e1b9836a98b71a3c8934c4983ee490a5eec299169d2d1e1f68b4697131a3c3274b818d1e19325bdc7210ce60e0c5a9c7af10612c963908382962b1cec3dd4b1196220daa585d303171208d4107837306ea0ddc6248c9b16f60b6416d92e50032182c2bd827d1616323c5c08cdd17c20e1423a85df18ae))) (q (q (ReplayFast.packedGroup 6 0x26526e1cd531b863b5c12183530e0a1bf42ca86dd241e38c276bc3531329370e90785950b063fa48058e6b078600b423f8f7f072a3afc3da859f04864c126a9c7050dfa165436e8ed71aa60a3c4cb89f12352090c35e91591d92101c8968dc29aa73b5c38286fd0b2a1b746a982911afe090c75c9185225a37126bfc5f5137d354e4ca8243048e3ae4907859522b2451c10d80331afe344c1738d52a507475c30390f69daf3b5c1a98ffc9eff483c7358595201645648a382e71efd3b5e38286fd0b2a1b749078ffd132e090c718d1a922b23b5c1748e30932f0d5c4cb52739d6a0f0c4ea5253809a0ec2917c35b137d45662b8856f0e0a46148ac833f05fa046c16e521f8e0a1bf42ca86dd24230d5c4f851858ade15b48c2520f8072086a8fbc20701f546a64f8834b139d46468c8828f051a38628c8cdf505223ff28c2c2a50472004c13c51598e0a0cec19e82a5013209e28a3c5710ada0bf4995801505c144f689e828f05023c1289ecffd050a3bba887d14325a1038e29f80e2a1fb07fc8c848478516211a421c57f108543862c59368a13b16149a046eb88661baa820c71b25052dbe0fd922e96672dbc59944cf8b12133a807c0cb243d3fce0b791f68aa314ec2a84ca9851632a261fc253187d2e2e0a78b8a9b3f09149944d9384124a7a6c8c1f7241d36061049252904f0e144134105842204125e8c03317a10dee091837a9767151484e408981122eca675c36d06e205d41a04ca98106177c1314ca789b60f7a650d1f904e904fe855813e98d700c409e4c3f8b221a2c8b44c278b46169438a4c1d8cb20be2601c59304b92fae1b1826726892f7e048808d055d2f4612c910a977305dc2754baf8af215cc2e7445d802a053422e4bab8bc60f825d2c5ab07612e8602881ee972b10dc21c8910971708c41864b89840e033c0f74b6b97122e2c5b783c116d52e2e5c48b331b0a0ef46c54b8997122e2a5c8c25500f52e265b78b8916d52e2e5998d8097132dbc1e4900c96d72dac8124b6f878a2dba5c3cb8707720edc8324b87a0920f0c8224b778b3e089a5b7c3c7077641025b5c3c9077e403a599cb331b3e0ee46c84b3387860edc6c94b1784b246a2589d1972222164c9714afd8c3a0b7a577c54901a607ba570c1fd02bd22e60fb820103fa22e2566cacd08060fb47f94acd9fca0fc47ef49558bd6027429183de901f17fc2c047698ab6074c0eb84ed0e0a1de2338c72321c1166e04d84e107bd1666048827a8acb1bf438286da8ac715149394561841604022aec1f9031d14c60fb92108a5b1c7c95444d5998a20445f144cf8772461a092c6190c9500fe2678125011230e401f8aeb03da076c2228249006e2ca45fa80fb228d133e0928089007e2bac1238bf4899b4aa43f58828888b16541248220824b2f5c09241578e3e43f2092c12501122fac123803f15c1049601e83b90b1200ac2db938727420de40169309072902262db84d101122ef4222915f0d1e2e52044c445270e00f45d083b90b6e02242c483950f6e207c0928bab0a86151c30681570d6e4d5c31c4157974211142a185450a9214b40ab8bae888b2ee40928bab270e00f45d083b90b6e02242c483950f6611145d78491177a183426683ed1749133601e8387005620445c389fb177111165d085450a92055e1f58ba522062ee42048b12824b151c2a28391221e2e440ab84870249055e2a385450722443c5c89159024b0b9c5de40c584aa01e2044c02d09a1021e13392c4810315c4110406d8b2a2e2201ec03d0b1201b201ec5490a8e02048bd806d070a4e14235803d159a209c3da8733078e00ac9a08b8a810301b41c2938508d600f456688270f6a1ccc1e3802b26822fda036c5470a924e5202fc113027d00f69bc8ba3007a15b412591ba807b445463c9115007a2bf42038cae807b44542a28549220632841f18ca4805716dc2cb859f0b3a00ac566911509a2167c2ce802b159a165c5d1824b237600fc2b8939105d20b9c58b803d010100fe12592de807b1c440f68ba318c20bf416e82db002a0ca4157823c805716742cf85b7272e00f40158afd166644f201ec59d0b3e01b49c89397078e009c2cd855d0ac2150c29c854508fe0b9c1ca87b30f761edc3ee87510e8a207c040936b15de00f4085844b026211340c1816b007e16ec31c86b70a0614cc654403d8b3e1674036939105ce02049b58aef272e0f1c013855d08fe0e543d987dd0ac2049422681590b3a167c9cb806d27220ba423f8125007a055c29c859b0ac20f1c013855d072a1ecc3ee82e701024dac577844b094a1fcc3b587ed0f6a1ccc2cc85630aca05b426a872d101e017c33885c88103151c2a48b76807b0f1c013855d072a1ecc2ce859f0ac6159401e872d010e031404480810742111457e823f1022466c5e4406d96de16742cf9397078e009c2cd855d0ac2158c2b285470a7215242988b6b00da11ac2488487072a32a457787b302161f74225844d099a133c22288110ed205640ab84a50fe61dac01e872d010e2f423b4c59f0b3a01b42438aef092232a42b0846b16de14c45b5810b272e0f1c013855d072a1ecc3ee844d099e112c3dd87450ea21a3c2cd85430a7204c427b803f0b762552036d37b16dd00fe036806b03ea00fc01e876909492f5e3479360973700cc9c94b77983a45ec5c84b6f8b3e) (ReplayFast.packedGroup 6 0x342a3c7c1fd1d991ae67c886788947164c35c8311139624a40fe84a313d641cc76687ad100a0ff48bb44a3828a07f425e84bb13c6279c096865b15c21d4c3aa87570fd61e3c3d484a305e24a8c237844308e627c44f4851b20654a0e7d784071bd949a6389871105ba0b6c195811703dd36b604882aa9aeb464c2aa4d6f87321292316c555025a464a02ec62f068601746ba89290b2a164c38586fd0d2e27bc6d686fd0e0a1c2c39081fd06fe1ea43ab8791105618b46b782eb04960b2418489cb227319643394dad80b6300c1128dad1251433e0af90a9838e062a6d6c7050dfa1c840fe837f0f521eb43c887951056201495a89cb1b5a18d431989e313e21b6c2788525233227aa6d6c2eb05924aa486389e69aeb164c2ca870b0dfa1a5c4f78d751329342e31a863313c634bc4f8405d80ba24a22eec2051d9901762e4862f0686165435c82551b5a0864124805d074703fc1a189ef0e4207f41bf87ad0eca15cc2b7856d0e0a1c4437e809f253e182406992830db613c40d889630252065202ec3430b2a1ae412a8dad13de1c840fe837f0f5a1f543a687a910561d5c2c187050dfa17e447082bd138a181c4ee805d07461774316c6350c6605944f189f102521b6c29589628bbb03246858d8f01d20fb420a43a391c2271430389dd0192027c21780ec80bb0324439887501d6018c02e8415082e17742ce909d10261cbc40583a30c5a4aa26d6c311139624a40a281fd1b5a27ac8398ecd0f521d5c97081629b5b07f40a284bd097642a44f189e702c604b432d87530eaa1d5c3f5878f0f52128c17892a308e611bc22189f11b5a3622854c145097a12ec4ea89e313ce0f04096865b219e129235cc995043644b401982c501fe23822e4c5930b923f5c35c859304aa36a485489d5078a418a7c8c7050dfa18cc89c89f08d73164c2ca90710ada483c10d912d1d32002c0198e1f1b52039407f88cb04820b9c769932b1f2117262e489d51f620f0c7e545c98b2a18bc2b686b904aa49a42e480fea69b079407d532582064c0e0698608a3470f041e390108b93027c31792690ada165435c821904aa09241a185730ade1c1438886fd0e1617244f7872123461824069928302061b6c0f881a509e20dfc4b189290f5a04a43b28194a347034485781030b320ca40ea93629b5b146c4f445c98ada165435c8255049208fc1a187050dfa19bc1888dad0b92181c069927302061b6c10584f113d6437e8bb90df20e5172606f856f0b0615b430489dd053e444c16389eb0f1610c440c85c89b5b037c2c18dac9d9b1c8c8d14dada04e3b346d08027078e01042e487438e8601a2697c5250db51ae690789950436090c123800b006636b469786b91a3d49a647082bd058a27144ca860704aa2774217930311c20af44e2860713ba10bc2b78d5d204e41841f590f7209d212638286fd04560a9442486db03620dac0608019011e3352424c2a50e0a1c4437e870b06da0dc40ba81a524d22122981ce1901ca3682941c36d06e202ac941529f8ae615bc38890af01a2166404880c125070694950814b062d49ce2b8856f0e261c141b6837102ea069457780ab04f249a694f8340a2731b6c6aec1b1017d354e12391388d730b9c9958d5c8c5f18bc35c8d52a2db45b42aa46b98b2a1ae24b0c12d12c1495e3a48774a43f1a3c26451918cb219da8acc04d22a1402e21a89dc8d73164c35c828f20133f9c1fc8ffa8d731c1437e86dd243e164c80489f10d7218dc35d863313c627bc25e892913d64a940fe90df23313b5676a82411b55354e317900b1aa542be06882aaa0170d4c90f4feb8d2a056a6a9c593200d18be2ca8d530c5e3fac38286fd0dba0a3c7ca85f514c60f0c7cd4feb8b2a3faa7fbc2bd13893fae37e85b70e0a1c2c36e869713e227bc90f8ef58c663e8a6bac5bf13a9354e6a9862f06a63e826a9c62f243e3e82317cef51aa618bc2b7870504aa08646ba828f05223fac8c883f91be53fae9418091017a030413c8f7f81a23ade10381029aeb0a1414782910ade35d41fc934c9aeb3bb42cc8df296e70d544b1462f90e621d411f856f0b061c1437e85950492095490f86dd13e217bc3178d7516e64c0c1ee8f7f0c0e107492b4b738e0a1bf436e900b13e118be7f58eb50c5e18cc2cf8b729aeb17bc1f68eb71aea3fdc2cf83c70c5e49a484e500b8ade160c7bf859922961fee3fd8e0907f23f7a7bfc5ef10e621d47bf83f924e635c4776859f008203ac9d24f7f9aee3ae47ff8eef0082167c31782a1264a2dda77ad00b1aa609547bf8ef49daf3b5c7f44f7f8e0a0d4c10c823f0ade3fa48578d7d1ffa0fec8ac8df89deb15bc9a68255047e15bc1a98fe9215e35f47bf80eb1dea0a84718534da27a16648c8500ba016354a9a0c09101794c161a289cea5c7004c03a52e187922752805d21f20154b460e981df01f5388e81e905907de388a8acd15925054a7e08b82dca5070cfc93c817d0181402e38286fd0b2a1b7412a823f0b063fa4857900b1afa0f1c0208ffd01d627c48c2c637074145660488279017a0a7c06f8e309eff16648a58ed79bf20fbc7fa4e31804e0f1c4fcc041273e27e40344dc3840e06ca6a9c7050dfa165436e8d531b8635fc121824707f238c414789f123521af48ac8ec89c6315bc2b683f908020f9c6b88eb51be64a0c7ef4d7f9afe)) (q (ReplayFast.packedGroup 6 0x1552240c8010fd2120246ac99127fa0afc15d88d4a7fb264446582b71199264616282c313213c0e78183c71df1200e0a9830e81db1ff440187cd0e9603b29fdcdad23f14fe6094812d130125860948960a5e3272c805905513dd27e64fc8d74a017402c47046ff80864bc437f8068a67f021499146c58d8a1bbc3395303a10e0302682cd051c2e0f1c6fe47bd8f7a4cfa971c4b713c643f61c9902489af27540fe89eb0e4610c497193cd21fa050c0e38145028e272c4f392b109ae12e498144d7888227ac2aa87fd0fea2004415834313aa1c1437e870b13de13247ec85bf0cf2114436f916d13d227c437786bf09ad47fe8ff8416a03313e41e79018a7ef0b0c46053f586a61e3a9f9c145279928563c793cd20aa0d1c0a193e1142a081c95053f1840e2bba9f7c14727c643368668162a7db143c1ae90dea7d72e1c81453e3828e4f8a398c0690e7e1cc29f4c7050dfa0d0c1ac86df0a5223229f3c3530bb94f968d28ae0a7c70e6432b84a4a7c324c4512896706b21e3a9efc1ff25794f761c98513025639da9edc51b09d94f661aa85dc8d93446c90086c8a7734d949dc41c183824e1415d89c4a7af0adc49653d5886217729e9c0430e860b3a9e8c5110d954f3e28589e4a79b1c8c8fd4c4d83fa04a41aa8c4d02c14f2e4ea843713d54f2608d81eea10f034c84353c78732410a941d2831fad421e047809315de17242114de7a10e37bc6f183ed1bcd3f5636086bd1fa94f1628693c386aa437a9e0c3bb1f794efe7d48fbf87da3efa1d2c5a107494ef60c0817908cd4eee0b18415a17e19ca076c41501d94ee67fb88e0a76f054c18653b58926103a823cda920720eec82353b38e0a1bf41b386e0a7573c1c69f83c71df942861018555214203b299fc5a1267d4c0e09689e2a51b0d0c19e517b84560c5a884cfa91aca0eec7db432b82360caa774c31b1f5d07069c28994837f082c37e855a8327064c0df819482cb13c4370416182ca07040b04849838e063a317d361132a0b1447042c1a2f6442415542b58762036415540e9a706015c3038ba480bb3ba442482b500ba18bc16080e8a4e7126c26340e98b2a164c074806f24e615bc2b6911d260549ce939870b0dfa1a5c38281d5040e082c1b886db251a181c9d0d3ab272d4a362b683b11fb313242638485096903a62ca824b00664d9407487130e2249cc94693650c0e3f6447c52739bd20a447e542c19dd2212415a805d0c5e00bc2b9856f0ada16542c9824b274201bc07b80f927661824160819b011e0dac934c17921290b062b9856d0e261c440f782c102a6052c1d9809308450b062b787c70ae21c1437e927324d20b029d9c0f701f200bc38586fd0d2e15cc389871101d242bc0f78091213e1bf426384c50ab634bc9d8c1b106e14e861259365005e4e84017934105553ba687888489dcf1c848f94849856a01744248ee69be337c41488fda9dcf03fc9b08c030b264ec2699cfcb050a3b9a424c2b500ba18bc77485930b2a00dc60185710ade21249cb87c71a654ec65888b6b00ae2e9430393649dd3466c3174ee5857e26f2699d3af050a3ba469983c71dc94ebe7eb8d6d078e3ec2981d30302014eb64a68399128d47ce0fe91f2a75710dc9b753a9812602f29d3c2c312254e8e02484b4856b4e6415a53a181aa02f29ccc25521e14e5e15b8a02a72b29042168a5ea72306041a0538f8bea298a9c2c2bf056e266a9c1c05704714dee15f89a4a18319648608b6e9b5b03546d653778b3e4e7c3b8c7710b89342e39081fd1a154dce86f8a90a6d3437c4a94d2f8e0a1bf46974a21828e051451053558c664aa218ec63306393f6610485591fb103a60ef80e90555434e6cb8dab0772363a2e4c055095e0eca195c32b05bd0ad615a862f00ba17242c9936126ca09245888b6b0b2a15b438286fd21a608241b885590db52c4616188f685830d0458842b58c5e01742ca82b504920b0410c83430ade15b438286fd26aa18240698103040e0dc436d936926df0adc507536989e2437a9aac0ff215e3dfc0489354a6b707fc9ad536585860adc47342c186860b029adc659028a1c7c9ad50d3a192434a160c2c311ee244446092e3056e23ec30388e6856b164c2b6821b225a002c07f82c111a223dc15a936511cd0b0615c82c1133626949b2c60707622daa9b0c2c3057e23429adc55510024d5e3ab879510564d5a4fcc02513f1434e30387130e220ed4884801321a54d5e60e815f05ce19ca864c6070e261c442578ba5002603648645355818203fa178c12d0c6a0bc2996c4c108ce12d2992c7190c6619ca971c1fd08623b32970c329061d4ad638f81ff0aa94a7e216878ea4732c54267510d84b63faa869c055219347e486482aaa14f429c11347bd8eee1ef486950338542211a7ecc56506e110561fa84149f23023c0cd80c09c4300349714d0ba65a4ad22e4c20b0ade15b48899324894703ac88640e9865e02648fc405d80ba17242c985950c5e0d0c38286fd0e1603a434b89ef0e423f647d786331a1627c44f586db040a41cc27887ad07f248e2074c62f0b9201742c985950686128c18d824904aa0864074892887470dfc9b787a881d327bc1d180e88d731e3c4f540e991c21ae407480eb1b563e4468346b991c20d0c39081fd06fe1ea441586b90f1e27ac6858e2101ca36aa685c7050dfa) (ReplayFast.packedGroup 6 0x258c3909432a68f051c32b81fd0e420d7488d91f30f521fb44159346a86750ac0a3938089af07cc26b837ea85b258c4f187212823144ca06540783fa1c8438286fd028a4c145708627280d50360fe835528560dfc0e387ad0eca447a9fec12b03fa0d7428a911b09af1ea43d687570eca135a9c0c4b713cd4c160a286590ecd175e2eb8928a2d70d5483945d793de175c4f543f3831e062c1ff83f32439175e8fd85d722d54c0e1a187848baf017438286fd10ee175c295880f0dc20d0c94f82ed13b9175e4f1850521be0d0c98286dd02ea175a978c45b176548f631f86dc92bb0d541a2895ca3f74f144b151e78a1a437a8b5d16b13d545b632c8eb6a2d727c4864c3572821402e0f281029fef07940804eb7a54a18cc6794e5791c203b47fb44538e3207e4229487584161c4c30180d302060404038930290e7082ca1e803500e203fa424c8090f5e4a922bec57d0c110636425818c902b07fc09685072701203e38286fd0a5618fc36d47ef806a04da3e9c5270ab51e1638286fd0db9114e1b084528dd707cc8cc88010ffe1d5c3b084d79092057a229c50f0c664d0a1e8c5a30b9d0bb6301880e81db017414f84d7047e21dc8a180ed01be0b1c3c28787214a1bac17684b913ce24a44ea83d1082712f44f543d183fa181c4ee87230862155440087ed281a479c4e542ed90ee450c305860713ba17e44f782ed13d62754a1a89f10e3212dc4f38929073210ac43a887327c633743f785bd0b721f4c2b583d108250bb649489ef05da279c0ff860713ba10b422942ed83fe27bc38f88772286181c4ee86010c0a0a7c38582ec8dd7135c076805d10ee450c30389dd0c0a1c2c3758eb713ce402c1d6892913aa0e6410580d1028e07f440a89cb0cb650cc3f9875d02c6016c081481593c608ac188881506120b540968c6b1cad402e2608eb793c60344303870b285a24a44e58145097624a44ee89eb0e4645ac4b1842d23f62dbe02d8eb68dd7131449489ef09ae03b402e88772286180430286070e1647e44e58b6f03fa1baa5b7c72113dd1bae32c81452862278a176c9d523f210c44e592bd20aa19649cf916c81db0174076892905da27ac37584bd13dd1bae17689eb11c2181c4ee84b713ce2754296c1fb27f90bb647081fb0c0e27742fc900b05da12e44f3814713aa03241cc86eb082e12943e686e924790bb6303900b11c207ec4f782ed13ce114e0a38991100220ac3ab878f02be0ba429642ed8c0e277480588e1019217e40fd89ef13221ff43e68417072e114c4ea806325e103b647089e305da03b23e5c96306ba27c220ac7190c6219ca176c60713ba03242fc892903f60bb425d89d513ce10cc0318399028e105c3e88757025a0572176c9ef03f60bb44f381470cae1f2a176c1fb00ba135c38589d500c60bb44f88415139619640a287cb8e4250c220ac8772286180430287050dfa1c2c1158153061e1c8462687cb0c32258c25a82090a52432436f42ed8e3218c417689cb0cb210545b742ed8456054c18792a506ae0b2409687a90f220bb2076c92911c227ac10186072016278c4ee80c90bf2275403185050726153c0769026a87b1c4c388813e88af115c5dc543b8a4a156a85fd0bf15c150e60a2942aa86f47e42625407a80e1b72a1ad2d31a5d50ce0a48d6e99bb33749f1542b83fa50aaa18c12d0c6a1d9a493c35506fd2056068822b06222054493540d81a21804385822b062242bc18688150612050c1698599281a03eaa17c4c723f308ac8fc815324a60c3c3e592b0a85b08ac18893b6a85704a41aa8cdaa5c708ac18790af05a616628fcc0d1045644ac11180fb001a07548fc82d3061d4a36115831104b927e64fc9190924f44ac07d47cb8722188c2c04759833a030226bc05d13aa18bc3038877125227744ca914300ce07f426b89270976279c0a381630eb21f2c94684bd13c54a361cc842b07260f2a493c929132a07f4033860713ba27bc49393ef13ce18142e9892910ee450c26b860713ba10ac9715193805e01e226bc99500ce181c4ee870b13d610c439191fb028605140a389cb13ce464c25a861709ad464e30086050c0e1c2c07483b1215e0c3c00982d304f545ae0ff812b232645aa761c1d3040e258c7618509139e437c169928c99bb195c3f58cdc88a74ac41c884532285258622984c8924f16fc4ca491792c2249c09789168cf313bc4f446758cf21ba433a54298db21932a13c6570ced470e38d91c2a84b0d2c34f88db8c621b1a46cc8db08622362a11c6ef229150861b386dc94cb025413c4a4d94ca18d452647cf9fe61f3c807541f89de077425a51ff829247faa0ec3cf1fe147fe21591fea83710b44a354198d3e0c8aa0bc35b2235505641588250d8b18cc36251ff8732196c8ff54038a220e4c09686372806057aa09c79505f15046319940a93330afc15b8998a81f0d5c86f540d80b647ea7dbcfc91f6e0ee47d44b87970e40ec1de9012a8171c6428581ff268745bc3779342a32b475c8ca47e9a54a18dc096851107261ea43f48482a813165481e53d18e3218c49e851b5868646d2a03c757280b0d0c3d4837ea807120c3f38754a8030d0c2ee51b98e4607f428591b925494ffe0958192a7fb018c9f7531d91b610b446f4767a63a19ca13bc32904ed1b2e094835f0e3218cc2fa851703261d9c36549918e3e)))) (q (q (q (ReplayFast.packedGroup 6 0x32c02e8a11014e259426b8347238e4dba1a3c8790e0a1bf41a38a07101e14ac17686e1140a0d0c94f434783fa081c282855121be20041a3875713fa48b40ba85e50825135e15f80a712ca28442eb80cb0dfa284c2fa820703fa0d6ca0b87ad0f4e201441293d1140e135c3e9936e89af1c642859198814f0afc50880cb014e284c26b81f30e420d648f3936f1a5e189c25b8129263e282a362c05b1095135e15f8a110196135c50340a7857e284406580a70d951a860ea8ff68be3142c86f45d781960afc9b245bd90820c822dcc6330e3e4d0a209c7130e2209e404880cd03de03ec0a19232879714348d642bf8196017438286fd0bf2181c2eb83cb10ba255c4a389532286150416182bf0e4223044908413286a252c45a89310cb216e448e852927661b84262893506864bc435089508b731c841ac81f706fe1ea441586350ce5104e49f8607128e18144ac8413096e4eb41d685f50856410a209c93f0c0e251c5b7894a8797181c38286fd0b7217c41e594350a4a22c42de86e103fa1c848da87f28797017420985b90be2180430380cb079622c47728a9514c2450c1c986c50a52159430b8bb3150a2a9c1ec90188d8b181c5428a6108562a54068898d10e6493a1e5c05d082616e42f886010c0a181c065870b0e420f2c36287d1116a471c43b48b58c021814303870b286d21de26b896727f2501a26bc72109ad1f46524835314da1c840fe837f0f521fb49f18a8923f2155450f46c5a286226c26b886b0a52193c2b243cb857e0f2c9bd89af22860e4c26b895b0a52159489486171f5a2ecc27c89b889af0d64095851309ad17c620985b90bae032c02e8aab115a450c15f81fd0e4226ec3e8878510ee5012209c5b90bae181c06593a7082617c458882c303fa1c8447d86c525a612dc9f4890706fe4f8c459c7f10f591b1630380cb0b72175c2f882c311f62c4448083930856471c81380bf052237f22f8c2c3122116e63028607019625842dc8a85155e29842f884b7153e0eb42fa842b278d17c65308607150a2dbc54a45b9819625840fe86050c0e1c842dc86c5150e298c25b83ad15424f8c1cc93ef19ba1fcc1e387af06fe0a3c80845bd9122225c9f184b7114516e602e80cb142a0afc1e8872103fa180430286070e16395c36288b7150e2a5c5319143072610ac87e85bd0c1616e42f88a2923f227e455045f1916622d4390829f028a409c14785f11a1647cc3b7873b273d1b161ad81fd22361e9c41287a910561c842fa86c49caf07f44df89af245e446c3d388251afe4f425b7c5f5072610ac8134a1592c2181c06593a7058607f447d8915282e0d6c3d487ed0f2223dc9f18907096e0bc448049f9828e195ca1849618bae032c5558aad0e320d6c0fe837f0f521e9c41292b310561c6436248778fda22b48a1860714fe2aac30086050e16297c9f18a9d23f2155451248718e3207cc09588158c624c122ebc5d70c0e032c49f894708624f9a2ebc6070196175c39c93e68f93258425a45d781961f242eb8815086e181c2168a40902b0344388854b1029175e3eb87c900ba152c30086050c0e032c38588710bae10c444b942f2285175e30086050c0e1c2c448914306a6175c8fc805b14a621d60a38ee690e34fd40654815a6b64f845b78a148faf017410e47d18c7e13223e4c54b0c0e032c47c93e68ed700dc03e46eb8dd60a3c1408eea8dd73b8c1428fa08cf307fc4c8880110561c7c0a292bd13f24152316d0931b89115e29084568baf034408180ff03aa4b8a2aac1450cb24d5a250c5090dd5104e161885287970afc438425389e212620e8c42b249d05761aa81d081db1c6c40a40cb81da27142eb805d1252032c4ea815d082621dc30185ff0b0218f421b872303fa155440487af254a177498189f082bb104c4ee81fd13aa17e43918ec30972279a065c92901da27142eb87130dfa17e472b81c113aa057406586030bfe034c12989eb0416040c08084bb10ea01bc84383b31b260f7c2114253939605144f181fd0e4610dc31640cb939627544ee80cb04a627ac25d91ff13cd094e4ee89cb028a278c4ea81fd0e4610c4316415d9252395c07681c110ee175c02e87130e160c445c5825313d6082c0ae86030bfe034c2c08101020600bc843884282bb175c4f180ed0976279c4ea81fd138a17e44ee867900b610ac1cc814723da1f443ab87c90fda05741e58475094119e62eb89e301da070418884bb13ce27544ee8399138a032c3858b8b174a051c0fe87050bf24a2c2d180c30cf210ac8f646798a7e1f443eb87ed0ed612840b38441088619e2945c9d51ac63eec1e38fa484a724a42a5825309813b0e218839925161552129c31113c621dc38987050e221bf438593b7218e455ca0785ff01a6160430c869704a63b0c081540f8dfa1c4c38887050e160c449db9157218e2e2c5d28609256215ec2f2811f08ce278c4ea81fd0e462774218855510021e44188940f0d164f5438286fd06861b749a291a8a81f0b2437e870b0d2e189c9f5c12d05dd4a2e94591ec91b310f446c492783ee249a5c3cb8727d5481e283940e8baf24a42eb89eea38b10ac90345d78bae50b4a2086fd0a4e4712a20c5d7285a278c8a491c713e150ce2bb857b0c1145260fe8721254614441ab8eb70f4e1bbc4129148a85b175ca19942ca87f04a41aa84d6a867) (ReplayFast.packedGroup 6 0x50c0b28911126224f439089151d6e452432b90a1120124d60a18931127a24d404f896b8e4225aa414c8292649433e15e8a12a1530af45034935828624f404f89310e4224d2850c4b7120d24d645c8934a08b080c4c8500f8c3212443274fcd8a124f0a771c7050dfa0a6c36e4ecd857a3b341a289fc9b873b34514c34511e105960a189311b86027c51480a71dc6050c4988dc30e0a3db41b486fd1f9a0d140b290de9f9b0da438288f1052e49e27b6d0c912293b8e6e181431262027c5148ee292d70af44b589649dc7050c04f8dc3126207fc38f8935926a23243d6812928560d543b290a885e30bc400f4dc3828624f25cbc1130fdd2e1e15e8a072292284a557d30b0fdd2a7e08f8466950f146c36d4a85a05241141dd8da2874b01141d24a37805e01d2514c43d0e71289e3198635120528860e9855a943b0af44fa4a1583e604a4867443d8e3e018c21e91fd039a42824b5c129285625660e3818a92af0d741d1494592ae241a488c9451221255e15e8a0a928b0af4507493d92260af45084935924e2322498c8c1057a24b23cec00b172d1ce615e8a028d4306e424981b28af310b421b888887e71c14385941e868f506c49e842b12890bc63898711022e4f220a1c0a71dc60d1c03783f30286255c49f82f112ce1e3c54f8ba5286618244ac864b0c662e1a178c0a707e6050c49f8953094650cc3048947126a4f541ab895882870d1c0538ee307e6081c038806f00b61c4c38287110dfa1c2c35089670f1e2e942bc92370e72050c3ce81ef2592156c29384c5096a04546e1834303fa48bc77387a9028a1e441788a1e8287081c0a18a3703ca1c4c388908b0366149c92f473994c228445428aaf08564a943d687d5243a403c1e68aa70a3a13b2350c347014e0fcc02d870b0d42128ca19860904aa496c39c89350e4224c4531916d143524c63908930926b1c1437e83690dc21b74295864e926344bc49a8931144a45b45564931886224c249aca1d22da2a1a498cfcd20aa28a239ccaab0e724fcc513479d8e16496a3c7c7050dfa14a43ce46a19dc61a82251c0d31ba10fce771878f12ce18242bc9433068e2a7c05387050bf21c2c1f986a1236a288449f892d128e128c91787a90f5a1e443ea825524b624c44b58a1506ca10ac941893505b647b41dc82cb1ed925ae12a864b12b218cc175896b05920dbc14a9177068128863c78ee312ce50cc3048a21236b0d0c50a88b494430d1c2518ee30f1e1a841f9805b0e163b9c91781450f521e4492d8a2105e212dc50f4a3786863b9a1f9c9670c1250cc02d80a712ae26348f48a85142207cc1aa8c4d02c21c743a98755155e1f343b08a1506ca0fcc0b48a36a2ef05f49344a158e0a1bf436e86e10a4a193a4b3c20b01a604023c7c34700b61c2c91e896722ee1e3c4a9891d0a1a4da23c7c7210e0a1bf4251922f0f521d5c0b093f9249e1e3c86f84f1236a285436d863f05da313495b51778e160d1c91e89670e0a1bf41a186dd0dc245dc8fcc355123945de278872123fe13c402d917710021d5c0b0849127f1259e45a896723f2254a4b3c05b1dce050c0a2896724b70954125830ca49f31344c5523d868e016c5558957131a1c8c6264ee3868e46d405380ad016a2c5c12a824b05360a5c84a923d02f23b8a91ec705067e3b8e2be8f9b1d663b8c7ca8f9f05420f0c50152338ec21e9c917c72106fd46d61c691b4a3ff50fc4c551f9923a4fb44ac42f5828a0bd28f4c957025226324b3ca2912ce4fb451251b5871e15e48d6c0d308450e8e39083a2a1fb14342798986a127179413e50198b220f42805c207016a03ea7fbc01905bd3dde2d583ac9ed707549a646098ada1822761c5dd14bd0d1e05387130dfa0d1c10580ff1f32135c081855b016a2bbc0678a9f174a3b0c5b584f112e6298c805893e9d870d1c10587131f32135c5778103019e2e9454f86fd0ab613c405380ff016a14945b589731492298449f872128192e2e1718f76931f3e8c72982e71ed5128e0fb81fd12390d1e05380ff015a02cc263870b042e0f441a386030bfe3e64251838d07520bb44c7825d10861b2a4c7c2171fee0c5a3e4c7050dfa48f2251c70b0f910d1e05380ff042e44c41e88297015a02cc05a84c908d6131c11f87050e1650cc2bc8877213e135c19f8b8b068e12d46e58ec3131e15f42514b8b8e162e9402b801504ba0b7c76147c9896a1f241c882ec9433051c0a28a1890872e2c4214ff79fee3b0a805c71d287d3fde2c082d523d125b61a2835506ae25b2251cd5f1f423e547cb8fa30086162c2514f9983aa402a741ce831ce60fb47454ef59f323e841f68f949dcb051ca154ec3862e09241874e57826e1262697c72114c106561aa89272482065266ec29d067a09f24b0c11312c12dbe2be85dc953f1c4c38287110dfa309c1e886098ade18224b0c961259128563238564931f4efc7e5496b86ae3bd20c5c1f706aa249c920818a92c315fc16e457d86aa0d144b545798af215f245ac35506ae263a365c7130e0a1c4437e86ca90ef178c1ee48738c3244ba420c08f011a07ba028c05107611d660478758901f179413c47d385960c9a3e8c09903dd1b2e8ab823c8baf168c2d6825c857f065c06040a781960afc05393d68aa30b7c18744d783a6496a209c5e321ed0d1e95d84c6814f032c15b85d7057e)) (q (ReplayFast.packedGroup 6 0x17da8ebd1bb0ada475a2f0c2110bc146de10291b6a85f18ec32082eca66b027499a507b80ae50ba77dc6610d2d326e0078c9a9def41ec11e4d379dee3bec1e08d36a85f16cc1d8529786624a5aa16c5750ade1752a14c61d05b5293652686370c66292a743ce951cf60fac743461b8c3e186c38a54238cca1c5430f84b48ee3167c3b8541f81aa0abaa0dc295282f095c0a0519d8d2a4672a08c6150c261c52a07c4bd0ca150361289168a80f1a34a1449358e4224d41c154058b2a19429fac6a90681197e87786b10bd60cfa191d29d0645197632f865d0b014fce1c181cd0f521d5c94c40f3840203ca906c1e5084d03ce90680f2a53307ec94c53ef8e4a1b6a4cdc99b057a2342854d0a912013dde1d68f7727d716bc38a53e9984e173a516c35714591ce639c88f6a7c7473c15886071eed012e00f917900960ac29f0c201070128b61a28a2ca7074e0c74453db92024f5616189e2a7a32c444ea53c992260b0c4f753c786a60d144e64e9b9d3640ea9e2c35306ae27629e1c57700a139367268f3d1ec611fc723407780ee011c0268426a6bf0d5c38e935f25494efe2f383d8905b1ea43d287950f3620b417c53b78c864ece29586e2807f00fc5a253ad8b4e174a9d3c0430b0a091c2ce83c118694e8e2d18aeca70739cc1dc8e7ea28b2a8c5568503131543268a289ba9f6f3edc8648faf076e3eea130c20504c1493e0d6924ea6df1c9ca1d51ed8d4e4f6a2fec5fd23d91176332845c88af1aac22b53698cda4eda9adc5b3270517661b385d887370e1c1cd4e0f809a4e8a704c02f1c1116b652f84f122c503a62d680e889ef297c52d84f712e538268e380c09bf7382470783f908020f9c6fd534da69a4d5e9ab83f90802378a9abcde9080e3ea29a6cfcb1f620fec6f7534987ce3e9a9a1c00f002a01e21f2c3f707ca3cda221c8a3114e110c44d53038bc60f62707ce0f07d20fec80e4e0f9c0a0f8c70752f1809a2e92921c9a50576280a8d2c3b707863fba53fc437085629fa8b3c163234a0df24bec97d12e541ae23b8dfe9d3741ac23a8e9a9c8b490c72291669c9b4bc472684791c814bc623e847b1e854b8e15d8a06a57f0aec50252bd892650f295dc20b01f94a7e06880faa28b0aec50745e18bc24514082528b8bca0a72941c5a30b26174a934ccff078e378a6a0cf211e2e0f1c6a05049878e0eec8244fd18b7e2a5272dc1fd269138c61508d869b4b395473084731cb5366e6cc83e307f2366a6c3c2451c613486690847f08ea3f42690cfb308ee3eaa68dcd871a2a346c2398d209b0f361c23f84751b49361e6c784771b0d496e25a84c2a49f00d4246918ea487459c23b847f1e7541d600792429e6b41d479c8f351a8941d683a8f35076e351a83ad0751a913cd61df83c51e6948f64cf834912b535366a68d491eaa0f1c79c4d4d9a9a0f0c1e48d449a9b35341e28f3ea3ff3e6426b810315de01428f4d1e91a9a351c1dc8d44a3d34afc1e083c71e693f262ff90ef23593c0e7d48d65078e3f226e1ce79078a347269dcdc31a6e34f41e18d3a9b873c0c1e48dc2a38347046bd8d71078635da8e0d1c107920f1c7f051c19fce0f147fd516f8832030a54fc623153d41d61dd8f449e333c5c78c83bb1a813d261f383f91e6d383683a8e0d1e7e0edc7a450759e723d141dc8f549dc33b6c1458f30850f0a1c83a8ee092fb10ac4be50c99f6e0f0c1de8fa49e0b38647fe82871e09118e08c8462a17b07f40fb89189d1f3a3c2398e769d9b12d426342f78cb20bda722d0bd1c8938361de83c31e69370e1e28efa99e7081439191c0983b132422a84c6970f099c0ba8363067d2d4e14c911c9413045431249918c6618d415e8a0885df0bbc951496b99e6249a483cc1d105b071c19243cb8a3e1b6a101c20307951e46318850722dd0476706811d105a1024202901c8a5318cc29492a48797028c1e5467589560552294cb530ce90bbe5a993248453145ca1f4165808a08a20a1c1650286029c38987050e221bf44b5893d12620bbc48383690f22244410485290dbe06ec84190ab092a370a3c8c1fb08763b341b481fb087626444008b870f221c140ba833d059242a431a93ea970f1c1437e852b0dbe12540dd490785de050c498893d170e241a7b6c06302c1241e0a1893105de24f448890c9219d0bbe37e80a712d605940a18705120e0da41778911041214a40dc81bb0dbe12540b88dc3842a04f2177c0a712d6241c1b48143126205940ff82ef11e2370c1a290df07fe0fdc6f942ef814e0da437e893d0e421c140ba833d05921b840ff84f10a56466448088010c6a04b43c882ee920f050c053896b127a1c8449889150c663db448891e906860d8c47892a51d6e1a7c3d38657104a241c36384b70a2224028f4c14312d624f449881651eda244448a86330e42360448792a506ae3adc34e87a70cae209448386c7096e13ec4804f6d9eda24c24b5c143126224f48f48721057a259462680e512d5472628a91c8a1af1c6486b51e9828624c449e8721119247a4a088900a3d3050c49e89310e423b9448393c5096e244250eca1d11d506560948194a36b1d843d392a4a2db50cc304864ea14318cc38c8201254624d65a992a88f1f508c992416582ca050c053893512221e3c0a1893121420594488893d170f433c38c8b871d6e12dc32b8944a143) (ReplayFast.packedGroup 6 0x429e853f0b2e008454d45978a7e14ec54e40218002150429f8a750002008426d85190b2e327426f85570a3614742ac853f121610745448a4394860fe42008c87164e11dc5b380352579290e64b847319b1242e29c853f084e07ac06987150d0222ac47e843914ae18c452a48fd921618c448448ab948610e447e4597879a327429f8cd71956324423983b714850086000853f0a76008454e84e109be136c00083cd193a14e42ac85570b2e106c20c8a690b922e340f78ab71156009c5584a698a72169c2d78abb0e29165e29c83ad1eee169c55d40218f86000600080210b2e43bca2447db87a2173c3c5c5a7084d165e01080010f16165c04dc09b07bd1f6637a81c5039e1bb4861478b804214f429d85591545165e010800107b2165c253878b03d61c4c213478b8b2e12ac000853903de025c65345978042000464e853d0a72165c24990ef07b21f6c23983fb148a2acc1db8b2b0edb12bc20d81ee8b2f327401080010b2d17062a0853d0a7629ec25b8a688b2f43bc1ef80970fb60fec2c78539161a2acc01681ef22fa12bc1db8b2a804300041e68c9d0a72136c26f84e10b2e163c3b683d70b8215642ab84bb0a3a1e2c55d8cd70fb20f3466b8abb071e2b7429c8021213e07bc20d841d096a508c99b4021993a163c1e68021006245f451fc3c515fd22ae2c78ab915620f148be478b95ba14e41fc8abd27d117061c780010b2e1db43c584b90b811f665bc802d22fa0fec1db83c5168632ac57f84af288517061e68add2896173c1e885c10b4e1f623c5cc9d0b2e136c3c5847307f233623edc3fb16711e2e2cb83f909b633642cb8c9d07f60fe45a4878b0a6e06c40d68c6f05d22df23c5d44f0fba208c306858f0d6e4cbc31c476d8002165c87b83f907f62d222cbc4df079a2b7429c8c91156e165c2ab84bb27d11996006939a8b2f17bc64e8add079a136c2cb8c8708ee2d9c55b8c9109be000429c83d70cca0e3c2e0909f096a169c20c90b50b9d199601a94488bdf150429d878a8b83169433285808b2f327426d85c10e6a321ca2787e30c1a0e2c1e68c910a3e12e456e853b0b9e22ac5568597192e17cc2f7876c8fb348347ec47358a762a422e0c4df079a2b7429c85570976324455b93e88003170426d83d50aea00041fc83cd15ba150429d87350f1729fc51f47358aea12ec2e78c9080030f3464e85410a7e33bc66c8c970b1e11cca2787df0f7e1cd48be8001004e0e7c581925319591cd61db83c5195a456458145c18aea0f3456e85c119de1cd425c85ce8e6b2b741e68cef192e15d464e87350a7a14ec545852f07f611fc5a481ad16f9170629e853b154617042ba8add0e6b12ec2e745c1879a10fe1fc8c90879b327429e85390a760f341fc85c10e6a2adc1f3840118fa2c9c049878b190e10fc3ec84ad0fb6179c2f187150aae23e41ea8a59087224323edc4af01262adc29c90f721de106c27081ef034e00dc05d47d998fa024c3c58c870a7e14ec3ec90ef0fb6146454e47db8a7e14ec54e853f0a3a51645b3847715111f662a0853f0a7615d43e183d5076a29cc28e879c8f8714f43e0c53f15351e2e253848509b6329c2bd8460887f0fe462e80df0a8214eca2087e50fbe1e2c3ec843f07922ba4026802f23662fcc13f8079047e092c14b82c7173e0a845e64735879a0fe4a3045c1879a0fe4a3083cd07f21704315c3bd18ed17061e683f918ee0f341f38c9d07f2161c2a0853b070e16741ce87c30f821cbc3df87350fb6204c21f85c10802037c3158c8718fa2c9c049945e8c57161c2428c7d164e136c5c98a9f28aa176c60c862b042615aa5b6c03701710f3664b83fb288e325c64e8587079a11cc8be802d16fa0fdc672849314910f361e683e319810f361fb83cd19b23394a2884db0af64584a2b8b7c966311fc5988cb7196a493c5b654478786325a062c03301892b7664e944d28ba325c2008b270ade0f9c63e8b93190e024ca208c5d0fbe1f64a2385410a7610fc01b8adca8bf3174a2780bb08ee517aa30c3fd1915517e01a8b66a8bb5134645945387fa325a5cbc1ab172d5136a269452a8b70fe4672545387f20fdc672544d87f6513464e94470ae615bc2c1853928b65174239917d289e0084013802d0fbe1efc1ce83f907c62df46568abd160633040d69453012643dc00f810f28855176278856f07f20f8ca28545b87f22d22a2cc035261604e2a2bc47f090a515629e8a44a2c312348b05127891a449aa29c5410a7e00ec026839f195945f6239839522fa513aa28cce5169233045c98cd8a89f14f429f860d088d51362c9944b87f233baa23c56f0ada164ca2383c507860edc57f8cab24a61724026944b15760fec1fb83e31686338c65d944509c243baa25ca3707f62d0aa23c59319220ef463b83c915d2511ca24cb270802325aa23c56d171a494c0268ab70ae6511c51b80d30156081c91a5447805e15b45c684a7190e494c02685c9156e15cc29e85390a762e7407c94451082007c088817b16ce2a8c23b84b71519511607c8aeea88700bc877841b012613840f780f9017531760d681b116ce0ba462e54418c1a14f429f844f088e041c085846b25ee2d9a67bc1ad22fd327667b8c9ca87b02340498778873b150429f839ca87745f4a1a5437806601e2a1ac53d0a7e042c2244cf787f233da2c5c6bd0b16))) (q (q (ReplayFast.packedGroup 6 0x2a221f9c419000212440b184510a7a12ec5478a451292000431386f5038a073c37683f311fd114625d841908a200021f9c3c927750f560c086b30679072e66c8475192d058e29f81cb0a76058c54e41cb82c60f546c981cb02c600042358539098a19f434584e709662e342b685770c061944353851b0e2a07642ad41cb8002189c37881cb038a1bb429f8971127204ac1f988ab14ae146c46243f386ba1cd21eac53d0f82058e0b183d501a614f41f944b38c5628fc64843d582c6075c235800107aa12ec2ad84518a3619321eac76902c6138c228842107aa0e3c33481eb0a720004a0880010a7616042c8878a88a31c0c259845089c707ac0f285390e2a138c20d859689c712d427184208ed3058c20e85968c570f0c1e48ae888332ac452741638c56058c00085970eda19f434584190a722ac43b4871509be293a20cc53b08321e2e2738a5e8edb11ac31584c88ed32adc1fc8abc8c5712ec23580010c56193239ac51524da4722315c7350002058c25d8d930c4e1bd40e281cf0dda146c418855b03a642e425384270c5625cc49f876782561d9a39ac16309761da439a851b0ab6074c85c84a7084e18ac530473589761cd23b4c4bb10621cd623583a98c9a00020b1c597071e058c000853d0752129c21382ed0b22139c52d43a98a7a0ea452d441f8b2219221d4c41f0c56109c1d383a88c57000420c901909cf29a41e1862a8753139c2358163083e000429c84270e6a0dd41d492fd1922335c1e2878a8753109c256853906ea1c542f383a909ce0f0c1e48c8715d21f0c04d876c8e6b109c1d484e7083e1cd41e183c9190e2ba43b487c38ab2082c645807508e200c45b34769884e12b429c83c3156e1c542f384af02c6000429e855b0d9a1ad49508951154e261c511887115511cd621384ad02c6000429c8735156e32443b487148e6b109c25684e708d6058c20f80010a720f1439a87150ed2335c3c5caff08ea11b45bc8ce3006215643b690ab033204e23b4c5e7071e16442c04735957619ce2c885ce89cf11ac264841f8a7a14ec25d8aa282c7000437a853d0a7207140e786ed0a76139c39a81630d1e1a2c55a8c5128220ef420c8c3c82c7058c29e8aa682c71bb40e781c50a7a1bd4000862702c61d9c4a841638a761bb40e781c50a7a1bd439a857b08d613240b190ef12ce107a0b1c12308d604ac00086270dea14f40e281cf0dda19cc417875b02c64a6402d83c9078a1da446390ef25751da6104855b21de42246488c37280e06ca273c6f50a7a07140e786ed0a761de4273873594b212ec49d943114b9139e27380010ae24e8ca2387688b2f139c66083e3192d139e1f383f918f905ee0bd801e88a3077c20d84ee887f081c07e441f887222f21f9ca5b0872243a000c53b000210fc29e8aa2879b1084211870b03ca12d2000c451000210fc1e683f307222b743c5859687e714fc29d87790842034c2538905087229421e6c451087e000456e859707e60e3447a8451000210fc2cb83f309ce0f3464e8705083e4ccc27781d31485139e27384e90e0a49ba276c18123d5114621f85ee879b10fc00085410a7e14ec3e183cd09da29cc5358a8308a2147c99c44ed89da0f340008add0e690f3621f8001079a2b742a0853d0a7214fc29d8a9914f62a2c83c84b914b2253c552890b0fb226dc3bc86fd0e0a1c4c0a193e9180d1f0e21f8c9d0a7a14ec27687c3151612e43198aa48fb314ec29e854114f6034c48680630fb11f0e21f84ed193a150429d87c314d612e43198a808f872b7400084ed0e6b1cd4210838d11e91cd656e800109da0f3429c86fd0e0a1c4c39a84b927d232ec64883ed19dd1cd621f87348f17116c17644ed8b2e10fe000853f0f1610fc25e87c3115613b454448ab906214fc55044ed887e1ca43e18d930f1600042a0853f1156074c0eb855909da1c143bc894127fa25e2455c78b0a7e253421f87290ab61e2c3e18d93115614fc4c248ab887e1f0c64e87291b260004095917f12062d9a3e1c78b0f8520c639389568ed332ec1f18c90887f1e2c00085410a7e1da42ab87c30a3614644188a67115610fc212483191fa3274318883091fb150429f8a7714aa10fc21c8425121120c664e85410a7e295c53c8439087e109447e47698f1614f429f8a9b000220c49388768906329d43c5c8310f15255e28d8a2123d920c60008c9d1062240e1fb847307f60f8c5984831800220c247ac4210ef2129c1d381df0d5e13ba418cc7d07ce325a1f9c3f308411e2e25d84b7079a1e2c41846af8d561abc2c0478b8f1612ec25b83cd0dea15040e288ff0a36147454a88f514de255c4bb48f5800212dc25d878b079a23fc54a851d0a36155c37a81c5087210fc212890312ae230a21fc3cd15ba14e4382871327d210fc677478b879a12dc25d8831079a2b742a0843914da23d43c592d5120120c64188a4a8f171bf448085cf01a61e2a418c6f50a8207143768a3b126e19dc3ec883100b61ebc1c180eb23b623ca000c00115630fdca2940018002293ea2d8c8a91eb338c1fb8c90918b11ac29e853f098a1ca42ad92d50412231452788f512e20f5c0518513167a47845ba48c58a7e10e41c988c50a26322a53ac53f0a8229d247fc4b70a7a17045478949148a1f6402d806323b623fa534ccab076e3242485c0670fb1008606984268003) (ReplayFast.packedGroup 6 0x63c4328863109a13e41e7842f2095063e09b8501031e214444980a3085e38520c7c501031d0fce33b84f10a9a471c2fe83f30852063c43543f390f215348e3886b09e217f41f988b0831f0d240fb88b10e4205bc1bf87ad0eca1e8c0c78ff3025621621f9c3490e4205bc1c6838f07e646b444b87cf085622421f9c85320fe0fca33bc137113517f62a688b1026e0e3c44c91c710d2144c6fd809f069214c60fb92330a6115e61c683910cae1964440454d899204de09b88b084a71c9c29292d4826f0e341c8889d2562222c456813704a60e3c5d783cd115215e406f871f10aa17f495a854d09e6216a2fec38d10021d5c2fe8b6b00b6217451f88848bfb1ff43e6880110561c7c42b887b1112051432c93df232241544528677004a19e437f85fc9153005c008838d00ea2dac44848a583fe35d244fc589099e16748aa489d898e222e09b8253096e222c5d7936f002e00441c6820b14f92256218889690db14ac24c48558a3e29d209bc13724e5192e10380b5253d04de09b91c704a504de325886d003a00441c8813710aa126431386570e4225aa436c49b04a61494263464b8e423b940fe81470cae126c129838d0c96189c9dd805b098e2ebc8e38b6b10c1192e24d8253098e00740088391238e149472b425384a622da27ac35720e5094e42e82530afe15cc3258357254a1ea43ab889f09ea21b2129c57f0ae6192c38e825289eb225444e88a9115e13d486f489f86ae18cc38c83911d6e094c0fe86ef14ee14e444a84f10932048c27f889e84a700740088391030650fc09b8252913b11ac1c8889d093212dc09188a5028e2b82537c0d106a122562908a6e91070e341c886570cb2220a43ec38d072221f4958889494ef0e341c886570cb229da44fc38d07224c7c9828881913e4ac4440479fa8261e7a550c71d01e5227644e852710d92a761ae91b525251b1e34e871d0d8d0c2633183088bc30a842f04a9b82ea0ce254cc53f0a7a113a547c24d047505962d0816495171a5c541c7030db921be32186dc90bf21bc29d885e9503146c53a48a18e160ab2441c8832562228253ec07516d529ee29d888294f30fb48254a7790be4ac44334a75871e0e4499c419181460642539c51d14dd10a6303838d071e03742144a7183ba07540db4a6f82ee49f2535c38f1bf51f1606e87c494d34a7486c4a678c3e1182273c4e7055d1e461a5879086471a7c1914a5d972a269252cd27b174a0ac252bd3ed1301295630d846694a30d8c8c04a4f99da101c5a04a4b880e0fbc65f45af8b5e19845c64a45a5560f72521c04d286d28fe0a292ae947b0b1448a491da7f204bc48e4a3ba462081c0f781010156052a4e0d27b10ee2702511c56f2625288646482bd12c927d61ed8dfa8cb7196c0a390cd23c5270685882ac936f18ec3208580930f26f41628912930b240416289ae92f749ec85849798e0a0ab24bbc295273125c613c82750bd20cf24abc2850542177c5bb800504c5254612a92de918f231c70f88c712a2385a4a7c3f9129d254646383f91c05253e1f3901a8f0f15ec3c3494d83ca0ac24a4c2bb058a239a4a1c0d3019a0f724a0cbdf018124ee0578664921f0a5c3e3490d8542242e18f89c2921303441584839806601d2143c3431b8a20e414348038cda200a3c3c26b10751df63be8787058d1d9e011876689bf179c26f83de920f4cd48cf83da920b0a84113435184560ac20c8c16906a206423ffc2a119511fde150939e8fcf151c91045d58aee15c42ea4553a16237ea190c169064110960a9866d218e0c3c115831a8387082c04984250e26180c84340f5840e06da077c0ef038603d2241d19909061f9c3ff44d989e60f3c2a987f709b10c9637783248cef091433b42038876080a481c58911ff0f1c1d0453b869e14ea3e8c275012a1f4226ec4dd08c123f66908da491eb07f492c43ff87fe0ff470248c7918e0fec2039062918f40e42009024877b3f9c7f083bd1fb923162e585cd0b011f0e1fc87c2917f16342c4858f20e122f62ba856f0b9d22ae331830a90e31c840a390bf284d089e991822690630dd41bb82cb13811f664388b0b182e2fc441887d906e60dd41bb89fd059627d2438cc9508023202418cc9506ee0dcc9838c7b07ce3202417c019001a04da3ecc23505422f2a3e1c83507f60fdc70e47c1a15631aa3c5c1fd040222fa3b6c21101061cb23b4c49909811cd6673873519720fb46464735991a324c39a476781ca4e9a20cc5470a92106239acb3f080e339a378c0351769191638e911b0f5250543d3462b821611dc306844c8bdf429c13145c1924204a44ad453b8596196434f88290f261e6c48344e7a6b6037483d44b382ee082428e81b68753191431e858082ff0ddc302871482c7081c05a81b8800314fc37681cf038a14f42a086f50002189c0b1853b02fe29c42e084bb128629f41d4876712f50ea62a0817f02c614f429d853f14e212ec25b83a9000110662d383ac8753471c326417f883214ec0b180010a8214fc0bf84bb0d1628f4273934b096505fe29d851b0a320ea20bdc17f02f5165e2d385ce8a77058c2f745398d8e4804917416382c61062271c7290e4e19320b1c0010922058a228d20107010fce0518c4882c7058c00086870aae13220b1c53b07e6058c000841909222a421f9c001083212441f981630a7e)) (q (ReplayFast.packedGroup 6 0x2aa6345915e936f07f44db4aa7985a0b9c67c4aa58082010c01e4a8180164c3253ecc8926d6306a53dca7b14fa330c1f58c9894fb100c1f88c7e94f715142a4910314f632642048b2894f7100c2028b4a94ef142c3384a758a364b52539c87f114501ce00680728a1f07fc094850f252a4a4a535c71d0a2e028c0ca407d8532069403e48c58b26231251fc02f146e007c07c88408897042c23a844a947710247a046aba14a1ccc6cf82f30d5526de0a38cda90c3200c18b41f5828a21820c8c1f50a2e06424cdc65726491aae97985c688bf1aac22f8bb893071644328405580aa2e82078c0a301e121f643e81b492d702742f5827881b7036c00f46c98e3a17d41ad86c89293010c07587431591231612b91108efb0a0c3be8ca8917316a42d38059003d0cce199836e916f1a9c36e42bf811e0afa458c70b0dfa1a5a457c249228e0882456c12d028e4f941be48a986d206ea453c5ab27d500460088a3a914b00444db48a3802249fa3c3c0110f0d227600888c4875300441d446af80221aba0bdc01102f5012e008804a9137004491a4899802248c232ec0110cb9225e00891ee912b0044a1742f180220bc2449c0112475224600891769117004491b42ed80220bb2444c01125a5221e008926a910b004496448838022443a440c01121b521fe008914284670044119487d8022497241dc01110751b9600886e490f7004488b4879802243fa0dec011037921ae00890fa829700440a548698022427a433c0112129007e008801e8b0300442c042f98f521e943ca879b05f1219685889072606507a431c011218a17a41d4486183fa459a1e5c6a70795217e2c893a28f171c8477244f982f213e226ec61f09b90816102878a90bb092c8eb400180022dc242dc001190521660008af290af0004666485580023322429c001174d21460008c1e909b0004623484380022cd241ec001199d20de0008cb2901b000466347fd8002334a3e7c00119451f3600891788f473f24010419583fa06523c8c66710851c7e38e8eb68dff0f0437f471b83e6435a0aec1f702b90b068cf82c08d87034c3bc469b87ba37ea34cc727242519e61fb8fe88cef00046324659a7ea0daa324c169040517f640184c48bf31d843d3837c8aff3b3c1874325895a0eca17cc32505f115e639182c501e50e661cc87cd0fd6105c3798d6e8ae725ec85744f985a20d02276c60710ed12fe25391ce88870cf419c85e90f8d0fce33e86870e290f9614293a4879f11ec23a8fce87230e441f28f4d07c63cf21c8cf4b1ea60fac79c438f9292266a1c6c4ef09d21a9c29b413986ae0d544c1407991720df200ec01d1ae20f047f3401d87760ee46bd401b88d64c5200bc3c11f49004642e80170022006c03a889110a6018c09c401b80f2221442e889100360074008838d071e07f48d68897072212ec25e88a3027a226c1cc812d0cb639bc1e28e7e87230e341c791ad10ba006c0fe8079110a05144488391115a1c8c1f98895079e016c3308f99096904e600d838d16d61a546b084f91ac501e6448801b02720e341888011002e01e434a8b6a827304e425f889711220e341c892b111460e3c1cc8fa51f6a0fb47de43f3871a0e3c1f993cc8273005c008885300ea21741c683912562228c0a38139115a1c8c8fe8890827321741c683912562006c00e8011097a224444d84ed00c6110c6b08d6314e611d41db81391cb115366b183b91ad514c61dd83c71f7513e61db8d6489db0e341c88fb91f560eec6b343f3a35a22521e7c897110a22b491f88a2879b0f1c78041d18cc60c320c7c71b233104de34d86990ad5006e33b818f026e0e3c1c8888709da229c00d88ad03a2110c1c6838f07220f3444b842d079e40541c9889083a30e441c781d1202e40841f3902e83a322c433b8635026e15fc2b9864f071e0e4482983e320b9006e00d8391071e063c44384ed0cee22c409b857f0ae6074422191c70c9222dc318906d20ba0fe481841d183a20fcc44b41d187220e3c0c7888709da229c33b83cf071e4714448401b8cee04dc00d889710d60074008813910ba0744448401b87220e3c0c7888709da04dc00d84bf871e0e348d6401b90d6006c008838f072202ec42980a307e6110c6ff8e0b07c6384a1f9c38d071e0e441e6418f826e226c0c783f30a6222c42a68a7a881b388c708901f07ea381a0c7c8b1031e13e429883f310be29cc2bf8573026e192425f85110c621c6434f838d071e0e4432b86590af221fc0b786c3081a0f3443e44bf8a221c64a12883d105610521f9c71f0cf20e341c892b10a62144445886310e321a7c27c857f0ae604dc0c78649097e29cc433853f0bfa20342fc838d071e108443183f3081912fe1c68391256204dc25f471f8cf214c445884f914ee29cc2a688828d870e3c38f91cd0fea20dc82883f90d851c7e1f683e320cd19e62988511116218c42bf8573026e063c324838f0cf2415c81b83ed20dd19e61c88531116218c42bf8573026e063c324853514d606c40d6834f1cd917f638c88372849153634f82050f2114c60c788b689f30d2445884f909e2153484285308a9b063c0c1933a89f30d240c184f9031e4cea27cc38f08532b347fa8fe907d640120c7c18f150215321f9c39310c1063e2fe854d0e4e04dc00d8011071a0e3c8e383f30ab64b540eb80bb0846) (q (ReplayFast.packedGroup 6 0x2b241bc871103da0a54157822704aa2c5c9bc885d168a2fdc5d182430b81089e04481e3844e2d1401e802b007e078c67c8b05181632642c382ea83c712745648af5007a002414a829b06860de41bd81e315d62fd453e8b29179e0e2c085878083c700f40ed81ed00120a6c07d8ab5070a16140158009052a0a6c01f837b05d62c240f18ac115a6183481942eb84861e32113c009053610646578b2d080e31e2044c49d01122aec5a240898b6e00ac1cb849d00120d0c564837903da150c0ed854901124e640818b6b11f22ad455b8cd1044e3212044c0890b0e1274004834315920de40f681db05360404175840d160a302c66880250782091c4a4440d83da076c004829b02020bac1fac1ed03b6040455c8ab50ece2ada175cb91093902262db849d00120d0c5648379007e1c440f68cf9181e0bac14d8295169a0abc3b38b0904aa21742e0824301110bae0158397093a00241a18ac906f200fc9cc8b09166e327c113d09d24c2133a0f1c5470a8a2b6c9a78af882db0a5419491470439038e0b680e282cb48e40b2403f954e00261bd8a7b0e6a002401f848b26d630ba01fc009093a0dec0f18c2f184225442ca8adb044e2d1401f8c1b048a00ac24e8ac906f61e4c5ae4227893a0dec12b8221183600dc58e84071859078e004849d0e0e078c2a28549044e0cfc17582570b260884006800f006e0b7c208857b169a327c1f083ef19890bae38381e3044e0cfc00483f509a200a42068b45093a2b241758cdf17c62c2464f90010716042c1088083154a46ac413440d893a254464f840719f10fd6004849d0a920fd412a895123762d342b78cf921ee2ac21fac70703c6089c19f8009168a00ac24e8ac905d6337c5a68be31612327c800838b006e209c4578cf90f662ef485289fb048a4a6c30582f305b50bae24e8a7b0e6a18642ca84d4844f089c004849d1592076c0f1876f03660bac5a284d10056103430c89510b2a00fc39b823f07ea2b0459d8b290f27162423a878d878e4c2441343f583da12740ed89510ede03ec40883f515e20fbc57543f590221e341fa8bf88f1b13440c280e511910fd61fa8c0a8e6f083c11284d1168a204438881ed03b6088457a800f05ba03ec15882f3071e2b5c5ff8b1b17f22a946cf838b02164cfa206c81115650bae3b788110012103424e8a7b0e6a18641754227801212745648a7b0e6a319c5b28c750716042c30c822705d71a3424892fc844f2aa43b78b231022318c042849d15922d940048c7512a22b9c012837b05d61e343c981ed0a8e076c5a2803f00562a94122820f044e1cdc14f877725360c9c5f780fb12892aa60048c750b2a186424e8a7b0e6a1c1c0f1833f09ab104416d800f04420c448074009893a2b242a3854515524d3c26a84d105d22b1c591876f17920844004476f806e127438881ed052e088c896856f04920ac448740098a8a151c24e8ac915524d3c26a84d105d22b1c5918c67021618341c58b450b0e00ac55e876f15e62b9c0128aa50012022c6498c6295e715142a3849d15922aa49a784d509a20ba463384770c1a0e2c5a282552376317c2b6889f222a3182563c5450a8e12745648aa9269e135426882e918be101c6384abd8bbe31c2554c37b182a0ba45ae44d58b26127412b822100162bcc01b8b1715922bd426a82e918ce2b9c62f8b2318c22af41c5810b08ee163c02183950f6631c43b68bc910220fd463144d58b26127412b8221006e2b2459c449d86f61c1c0f481e30e1a304c26a8c59155230cc1748b6109a2164c90c8b0d061a12749404781810608440208780955330e462a8aa922622b1a554cc550ade30e42a2854907b22aa2563c40716412aa61f68c4289ab0dec60986190e1a07a4593803f044a0c3416e800f05b616541118aa70e0e078c24ec33f10220a5c6218c5507ea2c821bdc49d05c60b941bd84d509a22d8453d8735092e2aa21bdcb83167e0dea26aca7b0e6a1344346849122bd127624e82e709aa30cc5eb8c7489ab127426a82e718b22a9e53d87350db24dc226ac49d158e2d1401582e70212084c38881ed09aa09544a889772376466c1578be3193e15b45a68c0f10ba020c1c2802d222a2ef465882a10486011411344d5893a29ec39a8c5b09a91ffe498812d215113565638b4505ce0b2458487ff047e09245de8c0f154e44c45a684d5193d1df6150877c89ab039471883ef09a92a9e2c18aa7193e0f1c9bb82a107da13523ffc2e70592466c3ff4ac785ce0b242c99131158e1ffe3ff8b4c958f29ec62d87348fff2a9c2038c9e893b2cf424e8b6106f30de438881ed03b62c5c2c98257282e506c5639131166a0abc5aa8b0f16b603ec150824101ca23323c0c7810ffd2d0e0059274967f231462c4b3d98662d9446284d096732da4587840716fd2cde5848c9f077632c259ac5930e2207b45a88b65049a16a414a8221055e2cc60058238964f29ec593873496571a2c27e449d94f61cd40d7849c964f12445544b0d8b2609348884af595ea00b40138ac695eb2da40128aea95e7151c2a48af2951f16a45474af38b4e0ed255ac5430a922ad256ec5a90ba52b26462837a957b2b9c1dd8c609577150c2a38695098d2ae60f6854303b6152459b810111f12ac65588c9e956f07b42a181db0a92040c47c8af4956b23e45fd4ab3993e33e4558c3ed1989) (ReplayFast.packedGroup 6 0x9fc15c848b051a2746019821f00ba228c158801523150a36245827f05724dec317828d01a24414375c05d0561122e15c937b173609fc15c912d05190a3e1468afd15a50a36147828d1c0a34241e38e1e85730ae4375825709151bae15c848b0dd60ae412a8ad315fa03fc58846eb8572122c146828f0572095c12482551c0a387c56383c71a110ae613f912b0ade2aa43e382b90dd50a061408aeb13a22b5a140c281051e3c1c77e89d1878644f215cc27f225615bc55487c70b26092412a8ae715d62b5c56089d105722b6a573c281051e4eac5734aa984fe44ac02e803717be02f413f912b00ba164c484824b04562aa48e091131efe286c49f8a5f12e61c8ca1c4aa9806e09fc895805d17be2424116801f04962aa4147827f225615bc02e91bf0b3205e40688bdf06ee164c01b8b0927c621a40f7820723622bd2554c27f22560174484824b1efe2aa2593cd5f1f2a0eec7cb4b2399fe378c1dd8de4964307640f58102963b0adc4b24af19bd20f0c6f149d195b62b5c4e883c715e12c6e3ec8ae3078e31b21dec3bd234a3fec1dc8fec961f224419f4b09a08e468c6c683b91b290f3669b8b09079a34e2584c3b9077634f2582c9c11bf52bf64e882911bee0f1c6f949d193a2401a57ccc1d1d9929f632e8696803b007453e8fdc95eb1de483d8b6a95e749a46f64af1850a3bca575cef3050a401a573c281051e3a847838d3f05723bf256dcd7d050a34d256bceed050a3fa2569cd7d05223402564c03721352b1e147828d1a12387c6e082b91c092b0674f82851d7d122e245828f051a37ba245cde105223e8211dc7250db9014e01b80d1044a08d4882856d0ade01745ef91bf018209ec11d805309152af602e912a95773f6c7e9847d1cbd08ee11d8899029607ba025c01500952ae63918194956f12e48e74ab583be075c0db4ab386b60d644ba4435834e06740f7423381a20ddc05881750bb2122c119804f10d210d2558c3c127a52aa61ac897294b3013483d8a58954f1c1401780f900de2244178833c954b342c4754a7d9fde0f1c6b94a7b8a0a437a52ac49927b528fe2a285808b8b103403a44af895e0eba15cc0410b3e091c013858926ee171415c874293b701042cf8c3493a30f1c7f448d98a9202f243dc113003d176e35d86c11e6510ce219931c8acf21a425a4435822e055213ec57504f90c360e88567061910c6218887a886710cc21a89d08867236421989da8acf1bec381870f0aa110d621a89d2889b159c2ed844d09960f82502c38707163d1a4bbc019114510c686482bb248610c4502449d893a0b724a4cdcb23964d3a482c17d11ff05e400f48db89aa4a9a1f4cdd31e720fa479b48af9c1a4bc46a648a7a1ea3d247a783e31e812206188926490fb081c24545c98b4e172203bc02100ed21ee4d289bb11a210c401089a8894304b439183550941218e138817d24120aba027c053009e07ba420c1df220242242ff84269023047c311930e8fa30a5c9b6448d891a4d423e0c60d0895163e2c7918689cf03a4273935a8f27125c97b478d8f1a1e4c74984791ce91e4e236846f1cf91e367478e968f034d6c5d68311218d1dbe04c81ee89d74e3c4ea41e987ba0f6c2f384ea80ab03e407b81e903dd002600480548ecf002451f47378012229a39ac00910f91c56004886287e700241f94711801250a2386c00914a9004600480108e0f002492f46e5801242da30ec0090fa105fe004817e8c3700243e044638012118a2f0c00915f9154600493e88a93002442045478012186a2a2c0092821150e0048ef6827f002409f44d580122e22268c009184d1276004861c834300240d0448b80124a8220cc0091101046600481188823002490d440d8012441a1fac00922ad0eb600486e48713002443d437b801243121bcc00921550c56004871483df00240f742278e32236a0f6c1f706aa17e40ae41e98012065c85941e3801201541d841db8aee15c42e9408b8712083c045890481130a5c3e3856f225500fe14b912c807b18344fd402b8aee193a004d3870a8e1524004839726f200ac0f1937f044500ae00485470a9215b41d64009801229ec39a802b03621274564871103da07a40ed870d007a15c401f8255273225dc52882af06262174187934305bd00fe01e85930b064e1c0048a7b0e6a00ac0d881db03da03ec5a285430a9223e455a8ab7157232145528088807b002453d8735005606c424e8ac903d2076c386803d0d2a505c12b8a5104420c5400791690ba215dc2a8403d893a4e24004938714f61cd401581b1007e2d1401e8cf9195e302c5a58b051932161c021808981ca091c47f403d801212749c48a7b0e6a00ac0d88b4503da150c0ed854901f623e41fa8ca4805729ec39a85430a8a00ac235852e8057022424e800906862b241bc803f06f61c440f685470a8a089ca0b9399168a2bd4015803d044a083c158840d181e2f9c6058ad717ea161c9a78aa5104e0e145ff87b30216183440589fb0e5a176c5e0807f04f1103624e939903da076c2068aeb1932104407d8b29052203944704411807e327c1bd8a7d0c1a0e2c24e9417168a161c01580370ede46c45e78c7f050a1782206c1ed0e220894158849d282e2d140159399007e22fc1758b05081a00dc8d883ed15e1103624e939903da076c07d93b8844f022424e80090686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x832258cded05223f5a0abc27f014e083410f86690cba055c8e38c8f0961055e0ab815580a6087c13f81550afe34ca2b1c5ed0ccd055e98b820d0cd201bc32e827f043e029c2588157098d15264a981291315055e106866901ee03e4017809f00a60c5c008815302ae158c3b344b181f23824393936f0a924b5426284b100f919a602993648cbb083412a80f701f200bc029821f04fe4e5c678913306e20db42b680ab1f6e2e34448886903dd15fe02993a0856f1acc9c84157843e0d0c15b815689533edc5528c45189e0f0c3ec449d8b6a1602245c549018105563e3856f2261004e009815488f711ec24e448583b207ac07d4331a7f224744a5432f8a8a44ba161c9892289055e5078965141a055c508420d80a64d9410680fe850b081c0da420d843e00dc13f8f9105860dd401b848500a64e5c9b2821f04fe2dac111856d0ade47fc3e382071a760dac9eb828527ea4d4c198820c8587087c01b827f1f22087c0299365272e121401b827f044615bc3e382c30ae215b459091ff040e0cba242c053272e4d9401b8053043e09fc89983710446081c2b6856f0f8e47fc161447b860e0c0412e43cd83d20472198c12916390cbe1b5907505ba4fd203ec6d11581014e03e832f00a609fc3178b9b215d0cbe029807d04fe4dec31790af00a6467c83d82c28097004c025405380fa09fc31780d1065e081c080827f00fa18bc06880530fae0ac2029c27f00fa18bc197820700a50cbe03e8331079a290c19743cd866201f413f80ff0c5d0cc613f8091006e0302197d1bd0aa50ae683a87ee851b11ec3c642818f1a11fc834404b8016012a139c7e70cd216020d4d331093212a426340bd86620db203ec27f00fa0a3413983cd065e0974117827f035202f413f919f043e4df40d881ab27ee0ae49ed84bd097223e41608b6b05010ae60968abb050a38d205ec27f014e0abc06a82b904fe00dc05e43cd851a03448df8abd23ed0cbe13f807d051a467c12490af055a0aac06c93d1174a0b0e1e6828516110a36019824b055a0174111427384fe01f410f837104e60974117828d237e0abc06a8b6d057309fc0d4c1a927a10a360538601114a22c2139c27f00fa092485782ab1592035458242198d621602106ce991cf60f1c68f41a995e60a449d741a1806e4d020bfc48700d901f613f821f02fe01f41b3914b034209240d491311bcd06a613f821f06ce452c2b785991bf5068613f821f06ce452c0d080371bf50686111856f00ba25dc13d407d851a09fc10f836d065209cc03e81a10016003c0198037043209744a083170d1e09fc10f836d04e60c5c32e8331065e09c4194837704ea0a9c43f8625035213b408e41a180fa087c13f836d06620ca414682c3044601744518015034201d460141a184fe088c02e82b103ca4fdc0d0831727920c3c32a871e834309fc111805d091501f610f827f06da0cc41398329051a0b0c0bf93f7044a0924117822b045a0a8c03e8039006e08641068581025a4f6c15c865d0c7a18946f8848505ce3dcc35d8f7480fb09c410f832904fe0ddc111801f0b2a068403e86891be101f610f81a104fe01f40d8811911fa29520bfc28d04fe087c1b58371065209cc19783310afe002c007803304321bac12e8941062e05fc33a4941a51a199c053894d061d19d61bb831704ea1974153887f0aca18940d4c1a90cea07ba375c57f043209fc146876b043e0dac198827306520dc41bb8225045e08ac15286eb15ae28fa2bfc27f051a1dac10f836b06620cbc19482230b2a017437588a3002a01d413f822300ba165437582b103ca228c2b8821f06e209742bf812106ee09d418b830f084a3b3c24284c308c24c6c8f6457f8562079410f827f06e20ddc13a917f0afe0c5a375c21f04fe0dc4112824904562b5c36d8df122fe1a2610682e71eea0a446ef428d843e09fc06886eb051a25041b391f70d1244c24a0c27f01a21bac4a0803701fd250613f821f06d609c414680d10dd6088c2ca805d12120924116801f128203ec105821f04fe0dac1978f6b06522b9c0908aeb08b212145544aeb843e09fc1b5832f1ed60ca45738121183a13043928efa95cf045410f827f06d60cbc8bf90b915534cd408e494184fe01744a0428d84fe034414686eb8066092c3758222851b034410f827f06e2081c1b6827104e60ddc8fb8037157a4df40d881ab051a2424124822d003e046424c91cf11fa2aa256dc47508fe386a56bc72505712b4e2a388178232205a563cdb31b7611cc6db4ac18dae0c52106cdb10522397a0d4c1a90ab20832554ca49161217d454b42c385862452552c737076119ae3358e791a3a0eec740466b8cd60f1c1dc8d168cd734541e08e6e8ccf19ac333858085c315ec170417f8e4a19fc0bf88a49333179c18a480f8e52156a344c56f0b3118b633f868906290ae613f93c905724fda245c37704e9055600c81548573087c1a182c315490a3e09087cc851b0ddc13d8869065e07ba140d3e714bd09d634186930629087e13f82b9051a087c2c9910b220a0034316880f04f209d42f4942d06e61b9210fc28d04fe0ae4140862d051e00cc10f856f255609e2147c28d057226641478281851a09fc15c848b05022662245c90f0ade4412146c27f0572050413f82b915522744146848a95530ae45cd828d0572122e8e0937a851b) (ReplayFast.packedGroup 6 0x4e4c04f805b13a2210423e429380e601ec07c87290ab6464c02680f70ed20a4c453447d8f1a11f45ae4769884600842ff859a80972c5c3b4807b00e6012c05a9193009a00bc9c98297231a1e349218b5d219210dc09493828ed301cc03d80f92326103427792ab166a254434188a717460f7c2cd84e51c1e1da25f1d16314bd13be277807b00e6012c0ad9193009a00bc9c9831b1f6e490c420c297215d13be18d8b34809701ec03980f923261034026802f2556012c3ac80c110820e420bdc17b09dd2f5e5ab8c0d05ce2f925e7c1a5033607ba141c70b05052f2e2b69182979338fc79982e71e152c6672182e91eb11e3649082bb125911f692a8b76885b10b44ee428d822e2c62140c2810f1a11f41464bbf82ee2efa5e0cb9307512efe2908284977b178c1ec432b86560b7c19a829c9623423430c88fd8236045c47e82da948b178c1ef4a3b9c7a3c941738f088a9f153c6e98a3b1e79153e2a78403080a376a2a7cf61080e37620f8d3f9129501ce8dd856f21e22cf45218a451bf6439c03989430ac204046e881f125562c4427690c916ba153c40487af22d501ce0398bbd07b92e9e3928696948b29149a646518c3219424b7c937025225ba522cdfb06360c4c341869306ea178c03d8a45174e2cf452191bd248610dc8644bbd948646f41c74999a86615122f1c5e313312e865d08e4c976b0b541874baf819646fc0e04ba78ac22e8c4a14ba5825205825d1c5e30bce09d25d0c4db1c892e6e34791248097032c02581c094a3081c5284b938bd217943164b1180422c425c8c42b13512e264e08b7487ab0f5499a4b8389be0c525bfc52303752de604e829c8ba715d42b785d2893f127c14e4b77a5c626ba4e8c9d10381127e24f930696eb4cd41ea93068c4b1c2c382862505d92dc67998e3f08fe3c9a24fc3d5093d2db64b68f9a96d34adc4c54b6783b206ca4c6c98d0b7e256a5b2c2ed084d2d8643f82b096bb256c15d896496b73c3c7ac8b5585ce390a333c667112d0b069ad85b305812d460ea81b28d9313fc36448158e3220524aec35312b92d361a987ca96971c8489c47878ade1e1a163c053058d020601c8080957b188455e476b852e1daa0d0c297034107e60fc90e490c703544314a758e4e29d25a4c3290ae20a542b78ff704f50fd611283f489b310b426c4a9383fa336a4bfc05325c92476235891c8cd309149bb40cb80a6032a1f7d2ad152625fa1f4c66907d23d2c1f78dd6966f2cdc1fc8fbe966f3f0c1f18fca963b2cdc58e4b459ffe3f8423f8e66824318640904b3f88063d4a185c14b06150206040938a851b11c41469030967b2cf46ed91af1bad2cf659e8f39080e3d5a59ec40107f63d0259acb351e392cde59b83f707fa3ec259dc2490ce92ce6319871f0dde4d7a29cc7190a712cde7e58fa908063f1a59acf2307f23c5a598c29526e92cb61f68fc096533e847cd83f91f292c8e2d285a70992131c43484b508aa22e258ecfd31f5a0fe47e34b19823607ba588ca451bf52c16604840716312bf662987d9080e2c7a57ac43727b12bce30c940495e300640be8cd495d701041f2c59f07c92b9e79083c31e2d2a4e28985171525064e920819295af095407f4ac992da437a140d069050240ac3c64ac192be274a139c273062919160fe83570c89048630b8120957b0cb416d4239809e08e255dc0ab0162007a554c3e71b05278628289e090fb0dc443e836c954b05442584a5587b6379a4afc35512bd27664ec835d12bd276e23f84771fc519661fc84011be5119632c8370856f4b3423282b687eb08d41fa49d38bba274a4c4c80326b64ac2456c1fd1159141628293ce92ef161c44d494d82f613a24a0c3750296007c0f7811b061d026e0bd809a81db051407648fd86e607ba451c8a50db92276781889d07920f147d7489d9ac20f0c6b5489b848a276a448c21d043615b45984293812613841ed428b85160a4c1448dc8851737d41458eee895f002425781ee8fcf22dc29b47d7878e353a3b3cf2f1a86091475246eb9db23c8c1448f14850f0a1c0298ee11b891ace0298bbf05123022356cf2b1e620fe47934689a1ee229a334c3e907f60f8c6ea457f8b1216147a045519db23c8c1458dce843f2184263420d81f2154202ed02923a239ca029c05300ba4d82053c0dd27c646f2029c053014e1a5410f866900a6093493d827f014e17345e8805d27a2088c00591510419087e10f80530afe029a33ac667061d029e029825700a609fc33480a7049a0ac406a8b0504fe014c5e8821f049a158a334c05d26c9026604c827a8cbb164c882455181ee0de443343418b221b3c2a8421986821ab410c45ed8b2648622b1cc0322610afe01a82be80bb158c02e457f8b9a44c22b1c053043e12a62c9913085231ab4358889c85071c0c2b1405d80ba03fa106cb2305223ec49e08d6c80bb014c13f8bd080a70174029938482ab2d0c947405d84fe014c9dc81550afe014c9cb820d04fe33c42b6805d0505055e9a58fb682ab055c1068053043e09fc334806f01ee4e5c2bf81550e524b540d891b326fa22c434b87790e0612a22d8c6d906e108f62d886970cc608f20aac57f02a912c6055889a82af09fc02993b90afe055c13f80a7041a014c9cb8cf10ada0a0e258820d00a609fc5788fb705060a449298eeb12d61b0a2bfc27f2732)) (q (ReplayFast.packedGroup 6 0x27aa662c4bd0a651276382849c954714045514cc39ed23c4c1738e4a99833d0c1728f0c997f3a8c1728eb099773cb47b182e51e2132e601b8220996f09147b34659852e0ab21fbc3f71e810a2e1458f04886319642184cb587f234225b6c6dd16da1dba554caa91b1910c62188df89967386474581851ff932c677e80831c0930de61b8247048634b2657c40307da3a121a8c0cb06a24ee2656c22b24f532a606593b906ee0c5260dcdaf1bba0b9c6e647719c5a304c3b88c1a93db326c64f45058a0a14444f648d9817e00d446c44e983d213a2652c47908da3d72073cd4501ce374a159c2b309311a863508f62994733f41228dbc88e311c47d54c9f806a04f264ecb65155d0bae2c482ea993335ec1208ebc91ff0ce413688fe96cb04cc1d644739eb611cc7b14097812e2d9264ad0fd13152bae09d81389503090457548db91b62a024abc24312ad324e53f939493b31a2c4ec4ba3a1622e8a646c353235126b629089ac94a302d452845e58bca3232287c4f103b911ee37d847a846702ac119436186c2143a008c37500210d0636a8340954f03dc55342eb8b3e0baa44fc387113d228e39288a28d43391c1738f10837322640dc417391de05cc3504469826a04cc00f42b3836e05c40bb846880e701cc1594c8f81960ab49dc497b92f625aa646c2a714c9322e4f5843b11c132261159368875b089411a83ac84e71bec1394c85807204fa641cf151e4a0b947844c819e2a3c941748e3c98ff0a3416c4bdf8ef2108c30183b292832f7c1578ab5017513361228e2482fb485485681d303be05f418080591281129632b8147099a129263ecb9520f928f651e89be98bf08b462f4c7b801e4c3c2bb932a8bfb17f418b48fb885610e447d432d86020cb418a4aad955a10ec48a442781ae109a63cc4751e7131de1348c6086670dbc1b983328c37186c0d94c758e4e4b52638c7ef12d931be15a8bac983f0ee46ab433383de0ccc18a40db983e036c1e183c51b55319e8678914822304440dd42b5a33e0ad206cd3e301b203741d742d790760b5c6304c6589760c5a623ce731d120f1c68c4c379b4e090476842b5988e41ec2b682b496a3067c5a842d385a630da631c47f1e7131863e682aa98bf0a944434c5d9d563d541228d4885030a047338fff05ce3dea62cc243048e34c262ac20b253d2e0e79d8f4308de3cf22abc5571705314610481b6989f269416288f68f8b467c99a87c4822304f408881b896bb02bc05b801e8fdf00d43f7939d02220ce215dcb5d069248f415d89fc989338dc7318e691a2638c47134c47a33e41ec41d93c30555310e01c8bbb141130f61249098987300e49284281850239441748f8e85030b8c1728e8c827304e44b6833b0501218643084c2986f09b45334c358a5622a258ccb191e552c5658a8d9e98674d4c89d810f061d19d65118675062d0a3e15581df03ca0a3a5dac1df03ae06ca450c8a1176930be7968c2d9d7635e47f28ef11c62400a504c2ad10760aac38587050f9a044c5044c278f9a0aba610c8ef027a052c089830e976b20ec15581e5176a1f3206dcd8f079240ea06bc0d701b525a61a28968983f419481483c71b4530760d1819903dd306e68d8c131b3e38b2477c00d25fd230e461834911dd306694090970c4249e254fc1ef066e11f2533c14b061d1186253846094631a9c53349a1802a4caa459c8b3259d23ce1ab83451461187e49b89a100c223ca19dd345153e0cec19c861f2779305e0bb84e8982b1aa438848fd953e4d146e542738e061c2c387827285bb23f416e45e78bce43da46cc19f11b1304e74d902d1d2211cc73c4adba1a6412480983c120752b1e0d78ece95672b1c56d906b1c0d20d61fc83e71fbd104641a8f9c84df1044137868493b3125497e476f90d61b7204ac0950edd1a1620886848a9b12ec1d745319566276200bc0170a621532607c3fb20b611d47454c0ba60e0a724cbc353132d30261d384c097ff3f547ed86bf1fa5264e911899297f7178c8774bf99fc23fc41f68ffc876f0edc6cb4b89813a2e225fbc2a10cd12fd60d691e0802f3ebc00b8d6097e3025c1ef44098876488a202c40917e210142038fd297e337bc2018dea97df1aa41b54be783764a1c3714ba3a4f24d149df4b2d8ae2088a4e8c2e505d2393a2a3c9d10a8e100c5964b6d8e0616d25a8c133032e002400f49d19f623f4c1f58fc2935b11645dc498399e6264a4bad163135921be31f86470b01210605b80af112d151e7d683f11f4d10267d88fad0812378a230c54708c120d67ca84031f411f0e14c833c84df09bc2c0478d806e44fa38acb371f624d247d444ef8e2a13ba3b4c4d10b010ace30380dd05651a1690a85808c13009c0168d1089df1a1433d83890a8a260a272c0d114c911f614682de883b178c1ee84e5083a07ba218c3fb1fd1103624992d487ff0d5c1aa897480ef01dc1d941dd906a1f0c1ff90350802380203bd1230e6d01ce99a907880ab07745a8404b80e600bc03d91932726037c026804b06ee1c0438983730e1201dc23e89d1248602d414d87d907262ddc02a840d097a10c44378b6c88fb012c5f48055a632012e0399193009201ec0178055009510360ad8fb6852710dc4dd4167a242182413a404b80e601ec07c9193081a012c27787290ab6067427884bd02ce0a4c03d8073005e) (ReplayFast.packedGroup 6 0x19842b340458b4201123b8d027202a0fc48114685880629e22f4cc4507f2314a2f1c40d027516d64b385528a670fe41f6903e894f0c5418087108887354c66a42b99932091c1218d2483c727dc4f987d31401059e0f18695094e0ae429981670dc606b407f416781fe078c3418693094e0ae40cb81ad016a00d410390f90a660c447cc810311b62bbc44289610bc60454221894d02ce088a299c2b9094e06ac07f42b9894e03fc29982b922fe14cc41780350182037c124829718e247046638c2e8b571f5c7a0458381960fa20f1c1e301fd0afe2f48278857345fc37142838a4a1b8a0f1c1e3118a129a10fc283061d078e2c184a7043e0ae40d686e30156081c15f80351f32040c46d8aef110a11a408a81e9044615b40f18b6b09d62934a04906f07d6416210fc4a7016a09242d58035273a087a2d5c13b081a0c5c37d8c328b07129c0d5853385360ae227ccccd1ab23e341e38f8289ab014c4f544a784ae00ea22ac42b13b910d63928785182a08ea216c9591525105676793ef26c50f962868962844f089c377841487bb16ac8b7438d821617ba16ec2fd05b90cee4b1851313c50cb64eb89c91a162492161cc9521fa2a8a0f8cffb1fc23ae41758d76807707c4235832d01fe00dc124823f01be135c01d82c31a9a336c19d80f50a564f1219dd1b1114d0b0e01b82230ada3e6426b82c30676081c07a810315de14ac0288b6b27890cee1aa833a8587014c8e089d4807707c419680ff006e092411f80b5042e02b414b838d09ae11ac06f82c312da00ec66d42c3a68a197c19c833f0e061be438286850d8616d416185330416002425b83ae8587126425389488077135c23580df23820f9401d801f05864d1419c811f05a2126466283168587470406f82c3097a0f746638c2c87bb13c428c8a6314c242f46728a330a710b0e06f8c490a920f7424c8c2d08b20b0a1eec4f115910e3605a86e30a4a0a5c26b92c508d6092411f80df071a35344b48cda871b1b8c278829709ae4b1405a857d0492037c6248347a1be152219dc05312c507c619680ff006e092411f84d703e21b8c07a833b044615bc1c6433b89ae03d437180df052e2bac1a384d483e33e6419680ff006e092411f81f1085a088c2c1856f071a02ac21a8f7f04f2250c1ee88a701be346422a8cd30726366c19d80271c5a226c60943dd81be13e48e083dd1e5e38fc7528d431e6600944bb43dd81be0f7450c438d847e2d3427c838d0f8e242448e80cb1c7d10b604f80df016a0a5c29a934512da0d1c88c8e3f19b611fc799434781be0cc462441f19f320cb407f8037049208fc3c2890903e2088c2c1856f121e0d1c8e3820b09150d1e26b914d1f321dc40d3843515de250c1a393c7114e037c0298a1919a610b41c98d9b025a009c715889b1d110d1e27c8b4514f60d1c0968e3e8ee325741c6c0df09f224746248e3e83e3092419687851f32135c07f823f016a085c14b92c5071a082c393851b02062bbc5b68461019e153418b82f30afa037c0f88e4519b507c68e080df199e312445f877103e10e362788f9909ae14bc3f386fb0e4a0c5c179830f11fa0e342be80df10fa2e8466d487da382333c45f877126e513e606f8d1919b513567268cda88ab037c0298d19143246a41eec12d18910cb607f8037053644c42b6856f065a0f7427c84991f32135c1a1837110fa06947bf84d501a622145328455023e0ed46758b6b0df2156c69044f987ba0cb407f8f99226215bc14d8343006e0dc443e836d1efe2214532894316624b5437c869309f20c5a598ca7b07210f7619680ff05364ec2196c0ff226215bc2b6829b006e092419685651212243c1ee8c751f32135c24c834311b6347c0d28abb15de11541da8b309a43324c7614d1f89320d0c23280c1012650f44a484a71663324c5b58ec287bb0cb407f91310ade0a6c01b8f9909ae31d41a18a7b166206940558aef07ba0e42598c0c101260e4253dc0531a3229ec4f548178956205a196c0ff226215c414d8037036246c436b86d101823e44048836b08ca2bc419680cb114d286602989288e63061470245ef870e010c3984045854201142f7493996620dc2497ca19127205244974d1980a6278a2f1c5e312851ae635c89288fcf1f9c29747438e86171a68bc5d525f9344e124912c9a2313ac7984d0f8e4e1b72684c7370765291e3388a4692d30d544b44d01a29e4bf213ed15304fa1dba67fcc13048e346a67ec0411abd333e06f857d199d33e61248297055533b6354823a899b39242668d0e931b26344b94ce7935e3f445244b2d85b20b6c0078b2c99b3015c00f467987fa19e25f7cfad079e39724f0c6db17de1b8a282c68b02b512d628289e0805715b4015427384e612d23e2c0d90f8932f637d8703197a48a21f2ccd9199e0f941d089030b1a401a1f2cd251af634d41f28d7c999f333c7f44ce594c618cc5304cdf85ca356a66dcd431d4a010466c4cd399a633466688e7a99b33c9c6a189031e5d33567b28da904823b4a669ccd305d239e471c8d15150238a2669cec92076363c5408efe99a30ba481e4ccf9fce35c475a8a811dd9257e1a9895e999b33346ad83c31aa933361e483c51f09332625e8c928ff71bec3819229092e1b72170c7fb1dad03f607e8c9284ef0ca41708276998f25cc28b8a6285270a4c4d2442d885a))) (q (q (ReplayFast.packedGroup 6 0xd45a882f30b0a11ac462820f0b3e367c3bb87730f72209c180817d0c16188c50282d30ad6177c76e432f98661fec63843018536076401a80af14ce1bec38587fb065e3302169c397052e00d4462829b06024d4c0be861905a64ecc516417d85fe0c049c5817d093a49e21c3c05901ae095412488c5052e0a6c04f8ea51a860e1c9a986bb05e6306235dcf2f08d61aea1c3c05901ae095414d8d43118a09247858387062e0a6c7978ea508d6027c17986bb9b3e1aec3bb4387918a0a6c797805904923a942cf8f31052e3b6c33787031e66183c557846b03b200d40d680af16a23cb479490e1070e27ec4114703a6021c0a422cf310e073cb42018f268dbf06b437141e1835a0782360ca8306711aee3dc882722311ad68f48a2c8ba7067c0d6803516ca48ac63042a98926199202cd197053632e42b88059212e2abc0d686e306261aec51e8c8280b3016406bcaaf035a2c7202cc2a9193a0aa418d866300960a5c14d81d9006a30cc0d6819f015e48ac2348b510296299c6308059010208dc06b8ba307210aa618d8663197215c42b7856d232e0a5c14d81d9006a494409d8c9f25ce24ec9888c21035a065c0cf8a9b021e0de442286e3233e0aa427486b504e9122612e8c6f00390eb618b831b0492308211bc237075a0e3c08982970536076401a9251092a1224498913b276602bc60c8b5118ce0c44958893d128a11e632b871e875b08dc0898297053644ec2f481ad18320eb42e988730dc61aec633445fa45245741c4421fa2760c5c087821e846f08dc557829705362a6c057838f006a117c12b82551342076401a8479027a2d445b5873888f3319c09990a90c6e2e0406d873888bf0e3c14d80af042e07642f48c670d76125418f864d280a327c343845f148a151a18fc6fb0e061c2c4204237835a124c0f0d30b25ed07660f0813b0926076436087010ab507860d687d903c2012c12a823683c321ac0d6809f161611e40f086df188208d460689f717c20a8418f8aa283c3027c0f08b0b10d6292a36fc4790d82471c04f8c41161608d41bb86bf05ca2f945e1805318ce0a8405a89c688f306b40f087d910d608d46398ae317da31a423c82eb18da231461846c199ee027c585886b0e121c041bb81e10dbe1b044ff891118ce142c525cce918460b9463446c183c2310404f8b0b10d6037c5258aeb0d8227fe6068be505ca2fb2360c7d9046a1b046148c11178638c4589825515b1078604f8b0b05360782360c7d90e121c0436f8afb13fe1afc3608cf495f708d45e38c6d186238c4589825515c527fe4ff82e517c127fe11a837306ee27fa575ca4b1882027c585886b046a1c241b9870106ee231425486df17d2315c6188bc518221afc4ffc2a1063e27fa525c7d9149623146254a4b846a30046208bd50542037c6708d8715f6012c12a8c4a90d74a1c3e8937d14962bac943937d0e021254345864d10d6096c985879295df4df45254aeb8fa24df4575895106ea423c11a837306ee30c46088bc526b22fa2575d197046a089497d825c959308d456482a117860af48ba4ac986ea0ddc50e823515460b2c56c8c2b18522a962c2866895470dcc1bb89fc83c32d3c0f088978356119235dcbff1f463e7435d8fa0854b09a4152870b042a225a549ca67061e02cc7b54a8386e6074c0ef8175190906ce06886608133166404c81b294f73c3472082e71e8517960ba8c190671108e21085e5084529e6817903d08ee39ea538c1670635299667e8eb28e631cc473d4905920a4532218c431248d293634184c490434774410458f88fe163a525c495027602d414e4a3f849a2b72519c59115d928063318ba693ef3e247c983f91f1d27ce12b913e93af164c12b919c93a30954025424f849e012a4e4c25502cd1da662c8ed4883f164434584910ed2107a4d0d1c7035a1b8c3478445092a4e34430497784920c6a2f4c9770bd24d5a420c31507e649340de45e990822c7438a852b0a461b348779103249a17fc1f985e90fb125de9a680af016a3ec47918b37163a14ac29181ad120e1ffc72f4961892a31aa45ccbb307bd210612d836909a22e9c2e8467b931e27445c58e608ba7198c420908b03a1128e64984a318f9119e43f909284b70da4233825b0ba6175639285cb0b9a1dba2e9c36904b617469d98505a38e132212dc68b229e096c28289d91151096e12d85058a56340212dd1c7015e02dc2c885cf229e119c1b48b1d04b614144ec8a71117206da282c1d71645119e282846689a31bec541446788ce0da43c280b509a217441c7859315ba0ab22e8c46721d6174c87788a689a30a5c233c59308ce0da49db815a88cf450489f800f09a24eb423344d186d213440f08b6689a3345c33d836903761b34369831509a24a2c452446786d2119c3928a8306d201545bf91c703b64cb2233c36900aa2dfc8e385d10baa1694233925a8ed31b4c36685450ed122e60ef8171117125760158595147d21ae37186e10056165443549599d0e32bc73b83f11ce111ce5c18ca508e50d461a8854e929b2a9484549498d1e13f249ac5710ada2684987490fa1aa4b34948403d871600f247ec6e3252e4fba45fc16b234121f6112927a905f051c94c47e783fa24d2079c1fb00c61c849f980f28faf01bc02547c7809603fa330c04b020509962ef82648b43292c5a38b2e8acf) (ReplayFast.packedGroup 6 0x189c4e48f4100a609546c682491d8e08fc2f2903901ca084c14a80cb12c6213c10f807f010a4a5c80e82752296238c1b3863311c9087e011859f0082083c0548747214a1cb49cf929b020e0a7c17982cd04ee3e1a109c02301ca027c0298efd19621fdc92b80a88053179481c919b1c0a00a473d920f0072444413f829500963d04a048efd19623634072802301521d1c85287dd0fee3b1c49a8f87276a489c81a902f08de087c975804309360b04808402980960e347c38029052a08741739408805336341c68f870212084c8cd8e050052179481c8efd19623d04029824701ca02a43a390a50fee3b1c131829f26b615a658485da84c740e47a08efd214a1fdc763877b00a600a413185690eda17ce02184e720210e368cd8e050bca17cc9cc821d16923bf46588f4100a60e322f9d19b1c0a179413f82951e823bf4658804b071b084401490391b1a091c07280a90e8e42943fb8ec7102242648178b09071a40422f2c2571fd5176e2f7901087ab0f548a545d3806e0a5c95c455d93b639b2277c6bf1d290e9e6238dc3188e0f241d3401d803a2b6c174866a87cf13bc1f383ed204913be4a7904c89630a6c6ae420d83b20832119c20704650e2e0d99194843f0e2c10f447b87f21a1220cc1d908310afe15f883e85ab1c9c16a418f8a0e063a22dc1250ce904e61a18138883b1c2c20e44538e1611ea1d5c03516a10d862038c0e8657081c258411b82360caa13cc59109dd08f62178a4083d71aa429583670ff1078e45293ee82bb078c531815d14c2014c4ea835703d6297c22985dd094625ca0f5c1e314c6057453081eb047a1444524423d927e078c53192a50f5220ac0ae8a610c6634bc25b92a914a507ae59c893e83c71ce4921805313aa08f44b9893f02ba34bc0f187a90f5a1d5c3b28355189a1b1450a41e38e72490c02989d5047a25cc0ae8d2f124d057649f81e303d6297c25e91c7149225cc289812b02ba04ec1aa82790db2146c3668e631ca639ac5b1862d07da22549818e6484f31a3c72e415d83c607ac52f91c712e612f452485130e4a24fc16a8a5b02d6057413c875f0dce1fd445f83338976294a16ac6a7150d09e60fe835523ea447a0f5c1e30e72014c4ea9243047a25cc28681ea847b02d456b85e883d71ce449f87230a9607f41aa8129032a0eac04f87a90f5a1d5c3b280ff0aba016c94a41e791164b420f1c73903c6297c531871d127e014c4ea850b23724a9425187a90f5a25cc3ab8765032a1b141b041e394c60d5c0f1868b03ce1ce402989d503c62c5c9218a63047e037c12680ff05363e847d18f951abe29942f9918483cf1a540f1c7290e72082c531893f00a62754921823d06220d5c95287a90f2a1a3c25d89c904aa1c3c0f5871306e6079c11a84852016078c19982a1052e2f1a11ec72900a627549218217047a15d42bb940f14f908f602989d52486085c5318357047a097413c87290cc60c2425e86510d2d09e625d892f00b60d5c38e91f3127d08f6029873913aa490c10a82170976298c11f80df239e092c8ed8279016a0a6c11e8b431f4217cc7ca8f9f1abe3e5c3048ab0847b089411a8729047a2664a074279844a08d4394820b01f64b447b580cf110a150c455823d05aa503a0ffc45b0981063e0ff818e812b025413c409787be025c1ec45c582ce0c4a2d5c0911c1115fe25680d8893b299c18b447381a22d82210cc7d24450f0e0688882875741cc52f43a79a3a0f0c68a43279bf6180c21083ab0d8628da0a4c6030d8641e41c786030ef2075c21083a70756169c2d983970d8641e40a48473064d05263018421074e131c3018421074e0eac2d385b3072e1b0c83c894502920c9e41c825c82931ce43478311143a24c4102814923ca196c3f9805b0f321d74193815f05ce036a239c94508e60c4425e8a1d12621ffc0a491e50fe61d745704473928a24f432b8931098a4b3c9b787eb1052319a22bc9050af90e1e7468e9d07f239f2197c593147d0c16125804a8603125490f813b238e2e0211bc70517722eaa10fc2132641078604988a682fb068406b8c9b006a05f406b912d04924a1c55781ad03561b8c0cf819703b231840f081ef277221146468a9b05fe17920f0c0d703b2079446c417d81ae4a1c90c8571155e06b40d5817d225a300c0f081d9032e067c02781ab006a2a6c2f2927910f60c140468a9e83c31b8c9c58c8300a646a4208417d955e067c0cb81d9006a171206bc297053600d406b817d043e08dc0f0813b24a24b9c36089a1170211cc65d8a2f152e0d3c2ed8f3083c305f40f0421f82fa016406b8249042e0a5c14d8c43055a36b45fa915d170105f602c80d70492085c14b829b006a05f411b8cf9233e310c450883b055a36b42e981df092e423c31e90ed1756087a0bec05901ae095412488c5047e05f46a78f651d5e16ac235859f0afe3d0441382d38f661aac3da417d870e016406b8249118a0a5c14d817d05a60cbc0d68f5f08063cfa169c0d7118a0a5c1c3805904aa0a6c169417d870e016406b8255118a0a5c14d817d05a70c5c55781d9006a02bc5a885e5276e1ad20bec2550492231410b82970536076401a8311065e06b40578b5102fa47a424e8d4b1a8e100c169830082fb052c756845702fa299c65f87fb0ce9115e2bd845707be0fc4754449d83b20a6c14b832f015e)) (q (ReplayFast.packedGroup 6 0x15b41c5831314e2198c549411b8152043c2ca8108821f0344044811b021e034401b8885022603dc06980cd023e3dc409280b50276061c0c481d904b90626110856f03110766087811f006e22140898125016a034c7b8813b03b2164c66485ce83b315d40c4c9430e29061e586818706162eb45b5815c830f1bec2068c92824b02a40eb8037110a044c06780f701a603440ef912b0bda03a42b68543218e0ed400b815c823f03440448037110a044c0ef829b112d043e0688089006e221408980cd021e046e5779286821f043c14d8c82821f1bc4641410581a2077c13f8053006e22140828d130236043c9be81250112047c0d58b9708c9047e0c38a3b023e0b4418392b1031228041b6418983ca131457c849904a64ec20c3c0d320f506167aa859d1e89049605481d703be4c9c2a1410f80a6043c356411b849a1972087c27f020a344c068808900a63c8c1448ed8820b09fc01b8dc701d303dc896912b0b2602a44e4825c817323d457040a981521f6405c8b050152027c0ec936d16162f5a05cc0b90152041205cc0a9013e07645858b5717ca0a6c1718bec815302e42db87d901d2027c0ec8c411616043c4e8811b053602a456483c716362b641718ac2815303a408d829b0172043c4e8823504861f641b9837501be02d418b866f015215f4571411b8e0202e4074809f03b2043c4e88b0b046a090c3ec870906ea1c3c654936d01be0c5c33780a915b22b0c1738b06821f03a404f81d91616043c14d811b1861043e0748c4100a608d41bb8bc505422712074c37706e603a498385a10fb103a608780df01d202e411a8243178a2c7c3be8c52821f03a408780b90fb204941dc8839009a30ea092c37702b9043e05c85b7046a08941bb825d090a0e3a074c0b90fb20ddc4e880e9159e0f1c0ae40e993a202e411a82a10b3e1f642c4838506e60dd41bb84851546287416580e9157e2c0456c92db108d03a605c85b70fb208d46c383c701ca2c2c56440b98fb2332c07480b90fb20dcc1bb810f18161682087c125013e0764585810f0235049605c812481d302e4074812598da043c61840e9846a0dcc1bb80e9013e4bd458586b3024a30145ec890d185104960878be9021e2f1411a837306ee0a844858c1081d31f645828a4f01d2061208dcb5f05c6304205cc0b9023604920c2c377277104960878afc823702e408d87090e021c3c14d8bd1164232a208dc0b917d2043e12b8318820b2c143ec40e9962e121205cc7d90172027c52740b9980a014c11a837306ee2c2c5a08c2917ba2f6414d82a11062270a054c041004e16242cf83c70e8500f640e881f1036161c306803d0b7618e2045c6cd0da60fd2034c0cd10ce012a01dc5d504aa12f418887250dc61b749d9917f0e1200ec21a8c7d050100a60f88f2a8047008c0148fe91cf60ba403491292079008e03491112812483c01180291fd20b947c3829d010b016405a9352804701a40148fe9007e008c888940905ca03a47c340239cf6008c80e85eb013a01a401f80291fd20ba41718cd128123e1c925868f0c3225240938125090e046c85c83de804701a401f8e05010a2744034803f1c0a00a47f485e52072022c73d920f222209fca048023030606248bf9034804736347028f4101ca091c2b8802301521d1c85282e51f0e24d484b8ec705e64ca2045c069007e38140148fe9030a048c03485e520720ba41718cd128123e1c925868f1292049461a898c80d3179481c823f049209547a08ec71b1a01042cf810500d20a7c4bf406981723bf408282551b1a022c01281230bca40e41248ec70b3e01047a08053047e00a47f480891c0a1cc408780690e7a1d048528749253602a41798085203a25ec5c49335042e243c174903d024f12444a4410f9b1a40e41e490268173041412a8d8d0bca40e41248ec70b3e01047a0823f0171041612a8d8d1e8203ac813408b9cf6022c10b81050fb2042601c868f092a0c7c1d641059cf600a481e8fe9020a0b947c341058fb227240be80e99872124c082408b80723d0402982551b1a09240148fe90fb2179490c92870ae250244e4817d1c0a03941728f87212e044c22983111866238c610863327662392014c029030603a414a81090492022c73d9219250e2d241b8836b0d524ed489d810f0829022e0748295011638140148183030e40d42d880e9052a00a40c1903d05ce4d9c7c3410981d20a54907821d1cf6087ca0440e981d227446c640e981163814011805b1dfa084465880290306179481c81271d8e09247a0824701ca03a4719935b05fa2c248088f870bde04240868e7b205e00e485140e98bca40e40938ec71e82091c124808b1c0a0394011805b196200a414f821304c609dc0748b0884ef3d0407280230be601a2131c7410f120b1a109d0391e82091c02d8efd042246fc15782131cf600e43e6810709ce15a2109c1291175049e0458e050bca3d0481c82450b3e010477e80e501730a844bf408b8052060c3ec85e52072466c14d937d006e08fc1248255139202e47a08ec71b1a05f43b580930082167c73d8efd203a0094093808a805300a481e937d18b604162879034805300a47a0805304aa36341248ec70fb2179481c86271392084c702829b02fa00dc73d82631dfa0a843fb87750efe04149d4901c84c744c410fcb4905ce3e1a109c7d90052) (ReplayFast.packedGroup 6 0x13f418b8f6b061d078e117822d04a2487c8ed83b123d105ee0bd8cad0456078c484417b82f6093c484927b03c7292458b88ae82f7016c4f1835302f6285c0fa893682f72c5c5738f1c8133007c503817b013234640f1927b192612bc78e41e3849603fa04cc01f013234640b38b348133281c00f817b01320344037807101f204fc125927b121234646d68c9305e22d6a0dfcb551e1d05ee04c91130496444c068856112124fec6d68aa71c120dc204cc1bf040e034404c93fb2239026604c81bf040e0344116911d06560db48e384c0813306fc10380d1006205ec48482ab0c0202620bdc1bf02f6081c068822b08f600c47bf824f131d06fe0df824b1efd06fe10380d112120aac38586fd04e206fc0f18b1700de01c418384af0d2e13120f1d1f702ce158a0dfc0d1055609c4484870502ea081c19e828d10ce47dc0b380b11806088a0bdc343037e05ec0f141bfa78e04841a18863037e078e1a9835713c906fe10380d1046617648fb828d10cd04861aa835312c5007e503801f024105ee3c28908803f0d0c00f857d01a2081c32580b503ce11ba090ca0701a237440bd824b140e05ec090822d04562a3a090c13b140e05ec1158235042e09240df82430242174c8988489149106fe45891bf052e438a090c0d1042e220c30c8615042a3dac96881211272317c14e417b846a281c2a2817b01a20aac14b80fe82f70344155826712121814382878724f605ec0f1836f037e324c1f78ff8837f06fc484417b810a219c038806f01a20aac48486050e0a1e1c93d845d041642c408c817b0a6a2d4c451445da4f6021443380d10982117410b88828a8b281c06882ab016a192c10381e7052a11ba11aca070992034411a8317042e220c2bd854504960aac2b982951de915168ed8c55053643dc77a4235846a08ac48480850e16085c10a84af09fa299a07dc2d70d4e1052018c37b006200d407d431d863a2a522a1c54f12aa0fa20f9c129174a07cc8d340a981521712084c0a90211143e05493f0827f02a409f44e7815229c222fc0a908bd138e054895c899b02a442044af8152272220fc0a9083d12a6054894c82cf02a40b34435815210d2253c0a9094d122e0548d08890b02a440b447d81522f0223dc0a918fd08e6054823888df02a430d43ab81520eaa232c0a90aad1186054846088c702a460e445781522fea20ec0a9083901de054807688a702a423e4279815209e2221c0a914890a36054828c865702a4195442981522e4a211c0a9179d10560548bbc881b02a4257407d815201f21a0c0a906810fd6054848a809f02a402743f38152236a004c0a900110f0e0548736876b02a439a438d81520fca1c5c0a90e210e26054870c86f702a43834379815218721bbc0a928890dd6054846286e702a42f0431f8152151208cc0a902310c660548832862b02a41c44307815221e217ec0a906f50bee054837885af02a418a41ef815207ba166c0a915a50b1e09782c18c6a0e1a15cc34d03110a9617d87970fe21d6c8f283c123a90a2617182e5070d09d605486e484c708340254085801a0212092c249042e08540924245815209d2121c6410c760f0a01dc6430075007e068801e846b499411582a51211021600c8c7680b341ec1978b6a807f04a4a158c4d038e016c425818a807b08fc025823500b200f42038442807b016411a823f007a02141228243007e33ec23f803725ba1da2122c08500b200f42358235047e341c01b92dd0ed204f423f8d1c810b016401e846b046a08fc6df8247048200dc96e8769027a11fc7174059846a016412382411d89016611a8d8b0486349a01ec235047e091413182b9007a00fc6838d1d232e1da4907808519bd00fe11a8263057208fc1218cfb1a1a483c02c803f016a1fbc2be4263846a08fc1318243233633ea131c23f2336341a01ec245046a014c11f8263048633ec01b803f1972110c96e8d230ade0fb420187690bbe162c6948c370d7a00f40498ca71a55098e1228235047e341c01b92dd05d21da2122c235048e090476983f91d9508d613b8ea7046a3d941fc8c5c846b09dc75382451d5e098c11f8235099a465c13b920f048a466c0428cbf0ecd08d613b823f048a0b0411a82891b7a466c1748766851309dc753824505110b0613b823f1d4e09142ca8cb919460a262038eae82ff185c0bf42779a8a353c1fc8d4884c7101c65142359aa232dc758421f849224d4110421386023ea2089c1130f2507c623d904f07d6418209ec0a9006a05f4087813d0276067c1bc41e996c20e3a0ecd1bd12d6108a0c9c77b214a255a0c4ce6b1cce0fe4731418781964f448df815c82f313b48df40958152025200fc267055e1c1400f412584ce0b5a03cc1830252064c03c411f89c6156a082c95b01422652074c2670672077c410401f84ce218c19f8179042a007c044c22d18c10146028936d006e043c44281e503be048405a80d1011203a406780d3019a1a3c2ca912f0c9e124424381e908ae10a2028c0a9006e27cc07b8167044215b42b7894301a603440288b6b02ba229a074c0a901ee4df40748167233503a6054937d053600dc4428105019e03dc06980d103ae077c254913101d215b42a1811f05a20dac0d88b1c823f431c1da8b6b13a9046e5c889a4821f02a401b8885022603dc06681d7021e046c0b3920f0442)))) (q (q (q (ReplayFast.packedGroup 6 0x45439280532336086c10e800d0ade09ec18d8550822b039c08980b7022a1b4489680530a9d045605b811301ce014c36d81b10a46086c10e800d0ade0f7c1f440e7816e039c00d862e81cf044c1b38343016e006c8e38115233608742b7821b001a09ec60d90f10262232c4c183fb01cd04c60a0803d1122467c21986b8822b044c1b38dcb1c8a471c00d80b702260d0c1b382c91b962ecc098820106fa1e943cd886d022904c646f88d711ba29a43b1411586ce27341a182c91b9643645d989de82271e140898115176a0abc05b801b0c5e150a08ac0b72259044e05b912d238e02dc00d88d524920a1c0a08891007a322c4c940b78036471c1b4825b0bd20c4c18d86e32766134411d86a9022604541c780b7053a255445340b789e202bc05b819d034e32e42b68239007a299c4ba8dcb1c8904562f4831306d20c6c11d81130d521a8c37187850036471c08a80af016e06740d3814b03de037447c81a1055a134c140411586d20a744aa8dfa82271aa41b484d127661b8c08781a311de0a7401c921706f60a8c61041018c3e09da00dc2070036040406680d30226148c4fa411380360772087c1ab0dbd006e08780b1016a006c272810d8ade088a00dc10f016202d40868885019e079400d91510226229c5d780cb022a172c2e686810629045610391c709922be4295922b02660d040d441138156250c1ed85e710ee22f429182fd27dd006e08780cf021a02d400d83b10b6615d44a18109175e229a084c0f700a2097200dc10f01ee04248e380b516d6061c7aa8f451e72352400d803d1a263c7200dc0270b12010c06f83a100361bfa087c0ab0162081c8e38661020601bc106888b060e044c08a810f015604341038661020602d4433811917660f6c03780b1060e0ebc58b91c7036204c40c383908263135470641158156081c3308103016a219c14685d900de02c4008915b1941043e1038661020601bc05580b1060e222c10691c7021e044e07a852b0981043e0849400821b081c0874109840e471c084810d021f034c33081030226066c0d8806f01a602ac058820710ce0c1c08c8bdf2172043a089c06f01a602ac0588207041a222c18380f517be148c087d0ef0f4615d45c6410da38e324a084c10101a6324a02fc10f02f9001e282864c8007286425084d480030004001836f000b16442d38aec8007000c3e74001909a0dbc2ca833d26fa00dc31386f5038a073c376895125ba111411f87d1044609fc0008aff15ca04345658ad1160605fc084859f0e9e204c40d85850bbe2bdc5628ae90b8617dc23a810b005a4eec1ae813080030014000833d06de1f4401b844502fe001c5d8805f1751001e001836f000e32ac6038bdb19de335c1508475056a281c248840319c5001e02f8bfd000e2f4a02fc4752876209a003c3c70b122fda002c005067a0dbc3e88037088a32445cf8bf3179a325c1508a810b0a018c334400580020cf41b78037088a16549be853d0a7e00142358007192205fc03689490c16321c085844f0fca1cec02f8b8f05c62e6202fc33d06de1f4401b92dd047e01042cf8bf326ba2f32003c00500020dbc23a805f000e05fc66b405f867a00dc1b7844502fe2ea2003c3c70b1211d41c2846b004a0cf41b787d1006e4b7411f8595041e01042cf806b0e8a1cfc40c805f0c16185c2b581cb0bbe2f4a002c00500030dbc2ca8109000100161b78595067a00dc111827f0fa24b74222937d000a324419e836f0fa200dc2228b9f17e62f340bf87f7190e1ddc3f19434800b08fc00283c710ad001601280050f76209c1ca858d19dd001601287510f061d140358005000e01040988b8517322edc1a68264821b0cf41b78037088a1f445658ad515a2064c5814107822a00d48c78197033e2aec442815103dd017e19e836f0c9e32e4337823f0b8d000e001880d06de05fc426400390b6000c236847508d6017c08687df0f7e090a02fc10700be044c11a872f0b3a204c1dd8b7d213a2d62089c33d06de2144089885480bf0cf4000803504e206b402f885084e30dbc6718c250b222caa083c85900020cf4017925110a1000e00187b30e5e1f74a1a824280070dbc29e853f04e250d422484470006041c2af860b072a0ee41dd82f1158a276457f42f1800225841b742718fbe1efc138824384860bc458b885685e308d4562836f06022b7a138c7df0f7e0bc411a836f04e20e7c57f8acb0b221a2ca068ade873f09c43ef87bf05e20dbc4298c3f10ad0cf619e8842873b14740bb820903690436308810d153109c61dc8271099d0dbe42d836f067a210c41e87fd073a33dc000439d806e0fb441b82e9012619dc14d90d086df20f442a840310b50cf641e840710b50bc62a0853f074909c6865839c84870ee41ce42358a8214fc02183bb073d08ce1f3906283eb1be467541e796ee261414f801e836718cc0948386832b007c503417b8b6e00f200fc17b003e06548cf82970f8d06560ca801f02f6012c0d99113192506ce068900b2226135c0438b6f1521065600f804b222605ec068801f0096402c1f7894b13022a5c38e8195013e1f1a0bdcd1902f62a445248437244505ee00f8a070133082c0d9401f940e007c04c8d1902f5078e19591f682f705ec52481e303ce08bc5198d4083cf242442f825c83c7034434781e312120aac38585950fa2) (ReplayFast.packedGroup 6 0x1bc07b8077011e149c55d855b00920a340fa408f81ee04341058b17009601c45a683710182023c0e18187081a0ef203bc0f7021a012c037803100ee1ca411c8371046908e607b832b098901de07b8031021a012c58b820b00de01c496a93b10eb208d428e8abb06560a3419c8c8d00ee0ef40c3c1871a2108d65a6821d86620622086c04b162e006c393821d06d61aa411a805513c214940868e09047215c4578824b26d228042624239809601c4111410d843a012c038805505aa259c08683d91bf508d62d58cf10ade13942b0421d80361c9c2f18699046a4cd42d5821d0a4a047210ec21d009601c46e3421d80361b7435286a9043a16641a982e0846b006c39385e319e21654141821d00a61baa10ec917034d086e43380f705190836326809883e32fbc1e7847083d30c5c20291030a8d04260848a84839f4fe40e5c13b0311071639283ca82271a443408112838310e448a41bd8a1616e20ddd0a9127a1ffc16041b983121af427741a99b6a39cc2038e8a834f396472a83f91cbd068e04289c0813318dc1c3403f8c5e07040258a1901321354029803f1efe258a01fc723007d0266317809903810686096812f1231042608483c5076d066636686d305ad0126103922b157606ec09a81b8806304ec1038030808f1e74024804682e71e1c333411385ae1abc2214109a052404c1df8d8e808f011c21140e786023d62067c1f10ee102565a68ac106e22c9a014c59500521aa49c686a7012a082c02a801b0afa06241618346805302540e980550036037c30c80cf0e4a1b4c840831b0c9e11ac9c4825701fe1f4419f857d005219e461740d782520d540c440cf80aa049c37040958c32015404a8b1108a60bfc35481ef066a040c587804a812b014404a80cf00aa0a7406b868f062e0c6c10a889281af015404a829d019a186406b8467242e4c1c25386d3023902560ef8055012a45340738dcb01a603340ef81270799039e30c81df00aa02548a682df001e006c0f283f4812b03340f2861901ae02541bc85750852420418d80e70b9e0422073c31705a20c6c43380fe81c309fc895828681af11cc06882dc80ab4df402a40b78886047202ac6d903b9006e00d8055249602da000c00101c1022e00086f68037022c073801b238e1082045c0e7016e044c32180d70116006c8e3820500aa189c943936d0376054432a8b7b1555054636a86cf05ad039e02a801b27a2471c0298c8b016e044c32193c90e424ee406b808b0c4e13542ee920506860d14400922910562d2c47089cf1252272c965843d02ea499c091809f01ce06d2089c0d70116015405b936d0b2a2f9c36a86cf0999035e04580b70da61b3429585950999022e05b80d70116180c2ff886f00aa471c065921f226d035e05b805526d9022e02a80b726da0154065854f0a461c2c37e84150b0601562f480b701ae14ac036808b042a092402a80d7016e1b4c309863b063e050c0428172811702dc2ca80d70d9a01541b4801b222232e414e8bb50116044c18d408b8aee022c0f441138852228a06bc0b701ae16541248bbb197222a206bc11301ad04c6841805f1569044e1b4915d055a0ac414b908281af0da402a8151016e006c2ca8113053a035c09887250c86117c87987ff0aea0f7c4ac413180360da402a8151071e0854098893c82e7186431d849c8227006c1b48055071e085405b811302a302bc5bc811c826302dc4a8805504b60da400d8931238e044c14e922d013e24440ae91c1087a28a2089c369052e04740dd85eb25d222e202ac8a70bd202dc0898055015e04c40a5c1411eae0fdc7b0414182823ce41fe8f3c82830fe459f41318a4614ac36990ef088619fc9264113816e229c1b4801b007205f4974829d17664cd2087c5e90d1e02da02ac5e906d202dc02a8c350b2a1a3c18d84fd249a0c5c12481bd061d02de089810f00364ee40a08131035e14ac05b8c39190504c60a0814b0362006c08781308297006c05b810f277232020a0c10f016e006c9dc9137006e3c5c78f93a907d63c6a099c87b0615043e05b85e90036471c087834306ce49dc47c8f1d022b014c35c410f8dc60454089810f003637ec01b8c9b03421f343c282ae822b148c4aa919f10c9044e05b85e8821f06c41b383690a4649dc4328dfa81cf075c8bd82b081ab167c16940b7816e095c12a80e70036471c63e80d51eb2390c79c8d4d1eae11fc2018f530a56291a06ac0b70492095c12a80d50036471c0878b6b02260da49d984c88227032c9dc82b50342044a087c01b02ba4f4404289c106d237ec3c2865881ab1a5405b83110e4a039c00d91c701aa0da410b93b30f0a10d43b7824916da302447c828081ab1c9408a80b70622039c00d8249021e2cb406a93b90d42330c2018a7a81ab159415682b101aa23f208ac6a92841043e34180b70622039c00d91c7165a043c02980cb191601f4140410f816e0c4459680e70036471c63e8b5a81cf045408780b701ce0da410b829d04921b8c9d987850072068c0cc8c3902e60eb4392811304f904c69dc8b3c822b2b1c26840e7821e006c0738725022a4ecc3c2823b116e23bc35486a504f60f7c1f493b90fc20ab208ac10f035e0772089c2ad24f6154a073c5d1035e3b3c1b3810f016e006c90c87e10ae24e2c18b830f03ca0d4205bc0b7241e039c0898367016e)) (q (ReplayFast.packedGroup 6 0x6864f680b502f9061e1748e3a830b0a245e4417f871e009a0b6d1410079059663e8026805b0d3401640e381c625aa044c00b0111055e21c823c822b075408a40e781ce012a0a6c6430389011e3eb8046827f07f4917413da4f205d43108338823f46fc4a041198dfa107208ac1e5095101160298044821b070453140098232045408f854b1926034c08684f102ee081c09f83d70012008438289ad027a1f5c08140098a96324c278810d022a034c09f811f040e05dc004804907ae11a409e8bbf08b24df424c413f8ef21c148e9411f822a04342a58c93023205dc08f80210d860f5c103800909e204fc260413d957604f209fc50f01a60534195813c823f152c278810d022a04640bb8705177207fc08f413d840e0ed421f411f840e324c06984850a1d0466286843712e504562a58c7c821b10dc2798a5a821705ac10140f99242234403189a481ef0db400d836a81cf03e410d40e385322dd206ac2b1060607ba063cadd107503163c3927b0d35030612881670d1a19cc18b8bcb00524b0a052c9e106e1004e2cd844317e2004c0f740959c9a1374722407186ae17c2018c03100a601c44f593cb10924ad2038c053006201c44f384b72292278a038c479006300c402989ee806300c425e87e91a3100c626a805306ae4f2c2ee401f90924b0200cc0531916014c08a835506ae258c00d806c8023032c12240038032004402980030036032c4848225007e29bc4af832c8033000c008801900a6006c0528ac080330044001801b007e032c48480d1053e014c10584bd0032249400f8071027e030200cc20b00360312008c03f01962424124803f019629bc484917300222272001c0110006032c01f8909045a03448898053098e078c00c89628007014c4948003097a000c01f80cb121208bc8df8031012a11f40b3409580623dfc04a80cb0062031694f85d3237d02560188003007e032c484822d00a6081c05280c509724bb404a40c5840e000c01880a500a612e406280d9002d031629889d2814b014c9e540318196242400180a5028a46fc0298ab703b2324c02d93cd13d5000e0688031053e007c0658909237e000c0608f7f018a082c2e9929e818b014c25a8963025614dc2758e948183093c09681a68007004414f801f018200fc0658909045a034400181e30981000e029800312c5030601f80c127322e040b340c1807e032c484822f237e030413c84bb01b23eda060c29f003e0e4c394820b019646fc068805309760b3406c805d03b21152052c053019600fc53789ca80ff1c7422886c680db014c4f8406ba25a4db42574041809601bc062402d82d24a12013c07f1e3a390c020802d00d6095c0bf8f551eb23ce423f8026808301fc0208e4300da318c7ac407f805a00e4913406d9e3a3fac0364041805a05fc78e402d808200b40528f58805b189c020846b00d6009c7aa802d1c86124c0a540418082390c79c8f57027a101c6eb4041808200b40208f591ea211dc03640419e3a01047a8830118f2390a020c07f0082390a03fc06d0d164bf430c8f0f05c63c74795937d280e153a036c06b004e3d52035c9d11e39009e6a480271c8601ac7878f1d00723ce441383c70b1216dc10f8eab007a0352035c0271c86352478e80e71c863ce441383c70b120b947958f570c1e1edc40f93b51ea64384337831b047e092406a8eaa80830c0478e40278246009c0358f1c804f352478e8f3900da048c41387b30fba1cbc1e385b7004e3d640208f45030a010c977880701823d44315860d00fe083c1088eab1dbe2c64124816c80ff042c20587dd0736227c03f83d3089a3d2a060c5b721aa20441798eab007a0592036c595024e052a035ce431e72352441387b30fba06fc0364041904e1eec3a287b30fba429401385b7070a0b2461e80f71d5600f47a8820f018201049cf810b0c561f04481872d00d6031c0fd80e281ef435461e82f31b3e3aaa036cf391eb201b4052c491029501b67ac817f1ea2165403689490c163c3c225849b01ee316c05240f78d1e49342ca89490986047c894831703aa2cea066cb3d19ee052a060cb15104d02961718f2a805b3d447ac8f1d021602946a48f39005a0e14a0b859304ae275c65c8f351e8a375c2c780430f661db476f82e9052a3caa05ec5930b2d02968868f1c8123028c0528962811f04ec0d381a112dd01a648b813b034d00664f593ed13e1004600c80532732004458b80690036023c1a98ae712e6479c52f408f8032014c9cc8f1c80d30064029939900222c5c791938f25662b9c9f3401980224f2c034801900b61c8c62685dd12c60d5c03bc01b13e1006690288090f5e006427a892a80d300444f5401980364f644b14011a73200642da804b00d20064086820b00de01c407b8abb0656004408c8077017a4ec499e855b266a1ca45ef81e880ef01a402580f7162e01bc10580190122086c195841911160434259897107aa1f1477a8157278901a600c804b00e24ae400c8967216204341b88b4d05c1006603b801900d2158200cc10d011e0dc400c80cd0182146409d8234819b023c03b810d06e20a1c4b1820b0ab627c449487170451030603b896714a9023e03b89670ac203340478d8113e9023e03b8561019a012c4458967021a01bc038808f0a3a27d2047c20b0ab60a1437c887b19d501de086804b0416) (ReplayFast.packedGroup 6 0x240403082c5039a057c54891c7152e053c55040ef9202028c077415f887615e20a9c01b152d03be48082c5040203bc3a587ab06aa0df2077c90100c20b14077814f8872292209fd1c71302252c54a872102760cc449383550f1650ac62681890f522a240e3805b0eae19b40c58a49013e3db4480819509ce4aec14f916d02a104de051818a805b05a40fb8355028a0b2c17c837f0dce1ba43cf802c81171c74a1392cf0fce195c2c382cf0b3a18a440987330e5e202c09b88070bf6022a09ac6b7041904ae39285d51515046e048815c8233165465c40f981f2307c6ad40f987760f1c7c54049823203c44d7892100924a943d48757025a03e40b041058c6e1a7c1a790408093248407889af137e006c4ad812b0232234409d8049007e041405f8dae809326fc09a8365009226fc00d895b133e03c409d8921135e04ac0d3831b094226ec09a83430232234408d8001028e12ec4da4135937e006c4ad892101e20d540e7411b924203c44d789bf0036256c095811911a207ec4cf923d0bf245c2078c11b023226ec07889bf14ba46e449040f1823626ec09a803f0076006c4ad83590ec603c43d64135823626ec391811911a204d41a1836906ca04fc4ad4135823626ec391814f026a046446887f90d4e1aa400d89b9247a042c4ad414f823626ec09a86430a56256c28f89b902d6256c08c88d10e46080c1a18ced247903c608c88d114ba0124078413f8c92267a09ac921137a046c4dd811911a22974024904510021d5c4d2807b01f23db46ce852b0b81046e024811b023203e409a411b8a4e149408d4135809604d208dc11b12b504d625e831b1ad1046e4df811911a229ac4904119924204fc4d7811b12b604d408c84b7137a1e2c4da41359376012408d895b0e4650fc490411b8036046c4cf892103fa26fc34f834b026a26fc024814e826b046c4cf813f135e054c10380b52512012c968900b036a04d44424153937e0d2c34f871d027e26bc49081fd09e2149c29089bb137205bc26c89a901a6053c025900a829f00fc6bf9202823704fc4d7811b137a04640f589bb029e124c5288293007e265c679414f82ea053c0a9803f06c6058a0a9c9bb052633ca08dc11b12420d5c95287a90f4e20ac41280490f1d04fe490813f137604644de8153238e45244df4153924204fc4dd8119137a1c844ad8049287d04fe49084a1240e256c08dc01b137d0466025892103fa476c25d89b5023226944908147009226a408d813f12b604ac0af87530eaa0e643b081c9031904fe490801b280626fa090c1fd11662c9208cc4bd135d032e4fe82bd11e102460488fb6804346f40a18020812327445b5401180a60042038d26504d205ca005c21f001631ea034cd03196a43a201dc0110076279c4948071030601a409088ac80d3278c04884bd00d227ba048c19f13d501c6494806913de00ec4f38147002202444f8871d00e227ac25e89e3025a02e2048c9630022471c4f5813f00ef002491140718a1604fa034c03b13ce24a40088e5b13a900ee494803b00d227ac038807680d312dc01d91c713e2278c1ab80690076471c4f8871d002207f41c087a7104a1ea441584bb044e27ba034c03b238e14444f8403b80d227bc25c803b0f960dc40e74069807627c44b180111b221eb4402871b27fa06fc4f5403b807647ec4f5403b896e00ec632806880772dcc0e781530cda04ec4f1872712c604a4008836b0d5207b416b89e90a3606048f692cd0076238405f8091067636e201dc20b06320462008c0cb033e27ac00889290076279c33681ab0242068439382d70d520dac25b81ce807724a40fe803b13de195c3c582ef02ed00ee0cf89eb007e0044494831113aa00c44f884bd238e01a2008c19f13d600fc0d681a1238e00440e08929024200ec0e741c1862e06b2008c19f13d606848e3836b0d5206b40088316837f12dc4f141a193e2068449441ad925206ac4e589d500d2067c4f589632702067c4f581f7097a27bc9a389f104a61c8447093b9218214b4152887d13b906ae494801b13e2068601889d4833f04fc1f2801b0a1627c20bbc07712c504fe86f921121be006c090411597f220d47fa83e31fd10126024801b022a04fc2888a3d1246234c4d3807b072605da09fc13f135d065e21c80f282ef018c6a2413f937e04fc4df8115097a26f446884b7214226d208ac9bf022a04fe28589ba822b045409f8177137e1444673413f89e20124103813f101e26f20bbc049040e13c4407413f822a04fc28889ae827f04544d889a70cde0e4c0ad8ee8822b26fc02484bd137a13c427f8115124226e425b8177029e269409f87a90fda26d443a83c1259d045625e89bd022a14a448f4115897a26f425b8921022a26d20a7c34302c6265a08ac65703fa21c41d1810782460d0c25940498092145c4ad4049937e01244dd84f10e4e4b544ad8513135e256c27885130a02041c9b781d32172121c16a41079356268c467891f00c612f425b89bd136621d41a18349244a2672024c50d12b500d60248035098a041c0cf81ad0d26156a083c049006a1302024c04902f902a639c893d18ce18cc0844049892a06ac0d68197016a0124055826307e6053c0544035860200d425c817d0156098c2734035860206ac0d68197033e00d492881a1022a041c055826303de059c06889890151))) (q (q (ReplayFast.packedGroup 6 0x5740928071800225ca02dd27b233e089412f85bd05ed000649f805b145600040a28a1a80b723a401688ec80a3085410b822b00e10006094834d000100be2ae8188805300bc02d80ff005e016c05a80ad004e135c14d8297008a038c1e383bb00a204d40b38ffb20c6100c82f84df067e0aec014889c82cf02cc89f8173053600142ea816682e700bc02d80b313e6164c07185cf0b4e44220b3c5cb005e164c09a8297008a038c1dd8051053602b405a86910d02044c22183dd268a25b47f64135808a00bc07183c7016608cc4f9871481c700bc02d82970536009c26b80ad016a05748df81790e0a045419f896880a30ad48df919f2086104c299402f808a0144025824b01e604d405680e71382038c05a87d7009600bc14d825511fe15f47cd41358096095438a40f380824d32028c0ff016a02b414d82971aee135c6cd80f309be0cfc2be402982ce1a3c7cc80ad042e25dc028831708b6040c014820b152632f443041278012459208dcfdb1f660fb47e24111a5f2059a06fc60723bd020e00d813a808b020c02289d71f51020e08d8083204a044406f8fa91bf609240d1411b82220a5c02282b50105037e0228027148601241238d848107044409a8027204e409406f8fe105360a546fe8ef91f5209541248d8501063b0206fc111026a009c10b9025204e16140298fa904923b0406f8e7305d20b8c8148f8302361f4477c81930bbe206c1ab85f68237049c0ee40df81be05f410981dd20520b942478f82808b009c022811b02e64094024824702f621746c241739f521a5408d831a826b037c0bf411b82e6011408d8026808b0a7c7d49027008a095c12a8249204a02446c28aa51d810116022804b1b09011601381771f5204440029029118a39cc3c68dfd204e0b9c1748f831fc2002c14a80451df1037e06f8111026a03fc0598d85004e3ea44f98177a04a091c02440df81be09247d440df822204d407f82971df2361481380df004e3b04540902502e7095c7d4413580823ea2088c011004d020e0728a80808b3b042ef808304be027c01387c701ca090402282a1201a0ad446640ed88d604ec00d8c6703fa03b44a2814728060572076c11108d604ec00d8c67007205cc47792510ace12ec3c08911100603b450e411183fa11ac09d801b18ce24f438c803924a204b440a89f9143a25148638977100504160828c670036065a082c46b025a18dc1c381350a223a540888911040a05dc39181050906110406584070cfa1a1c966895908ae36e2088c111032f28849ee815c8223006c633812d022205741c985111ced04460be846b277200e4104801b18ce18dc088836301961a7c0cac51126bd06363548365047505de28386370902063a0b9c03925cd05be096809882a713b41ee414f912a0c5209fc1f1034d0016002813f0d16056c58b80c19f32030209fc68b1466168c45e8577083e2c72002c13f1466168c34588bd0aee107c00285a30b5215dc45e859103ba00dc98580bb14e6109c0498689019e23ec39c413f94661a2c00d8bca826f006c2974123822a440c21840f3a1223682077cd991b362aa2052c9330692246a050c43121de0452045c89502a101e60918079009203bc4a54079811605840458121007626041af894b039e04dc0798729024624040508053062201e427892f9014903ce090803b00a62a44391808b13020d64091890101e64f8209bc1210076014c0a740f38f5a201407941218116260409189011296048454a8153027e29ac54b412192960484544808b0f162602090c121026e1adc045831d0c9a04ec1988386826f048454a87211296048c480808b13022a5c1988355039e0d945178169026d054e04581608243022c0908a9702c204fe4a5808b13020c4409d8331143e0d54016818906ca28ba090c6b7024212ec5484121952e022c52b40f3a5822922045c94b024603bc0248a491202018c00d8a970e3a080409f8357254a1ea43d687a50eae20143a6879b105e4b043d88a891522281c25d8a950aaa03cc7738a1f27aa071c2128c89059204949638a2e80871d5c3f6882b02424754021808a829f048c4808a951296065c524413f8246053c4804123949204fc54b8173031a05bc54884bb027e2a5c38e894b03fa06341c187a90eae2a240a391d50172016c1988177129604fc54b871d14922a240c6814701720cc4091816f152207f40ca829f00761b2454684b3073a14741b680ab02a5063609f8a9712964a943d68d190e3a0634544819f045226020cfc80502e604fc54b84bb1522128c8e1418d827e2a5c4a592a50f521d5c1ab8d190e3a07f44db91d50662016c0bbc0b501fd05ce4a58a95027e2a5c0ca81731a320c74952871f0c8a0d5ca0587ad0dde2a443ea935f0a2e0ff41f88981243a02d44b38a6c82e704fc54b871d129607f41c187a7104a1ea44158a95063a193432283570f1e100c7a1416f886e29da0b1c4ad149904fe524801b1302252c57a8a91027e10ac63a8a7514da13c4546896723b605ac04f805b03e504fe00d898115ea2a441aa813b066206240b1894b004e079c68c8365145e00b450f8311027d058e0b091c70bd22a4401d843727cd058609d815f8662069a0a9c2bf056d03be48082c501de26040af8a91087629dc0a9415f82be03bc4c0890100c20b1410091c723e22a5a0afc0ef1302) (ReplayFast.packedGroup 6 0x2d60018a268167000c49e40b180063882056c003172902ae001930a8147000c947407f800602ea03dc003017d01de00188c080eb000c478407380062322037c003122501ae00188ea8083000c4734007856a0082001c041000602cc0568006808302cc02080c11fd500ce020807b04b200cc03a804d00c302440044055944242a4065812f0571010e0208b9c805b35f46b883f91aed00a607c8f851f020f046aa40098012298c0168029000e00041ab806b1e29002601691c7001100a60148009800e00240b0402d94be0004016402994c2006c02a4007808625cc000800714be43743d68805001201e449f818f0051010e000800714be002403c850917c5001e49f800700860d0c004807900020182035c343001201e4000893f00c322b4199404394c2010c02aca63001201e48a4893e8087471c4b98007001201e400081ed14b6015416a402d80ee2f8a003c02d12e6002449f80430d1e001a021c02d12e6002403c806114c605bc01a804280c300048e385ad0dc5010e0fe800900f2000431b83572312297c0048079000236048e38a5b14c613ec03f402d86aa002403c812f0306072a014c01b14c50026000802902ca0104425893f001200b44b9802909ee2ae452f402d80de01040148a5f0012296c1038c9301fa1e8c05880ab016a2754016817102ea3364515807304c2280a016c02900de010410380fd0156002464987a3075600b407a8343014500b6014804314c60184020806f127e00b410380fd016a028c1ad89d480c300a40008164808714ac4b984f10052297c49f8723287d00a625e8a61005225cc49f84b70f16294a014c93f0012296c8e38a630d3a12f453084ff0c664d7a004c029097a00a40048a63238e25cc49f84b700d6294a004c029096e294c0048061097a24fc5308719028e0004021810701710186016893e8087298438c893f03f62234447800127c221d43d487af00c2010a014c00914be10ec014400991ee032453182530011032647b893f0e3a0d5c95287a91056028c25b84bd14a64d54530400980de297c000800917c5028e0378a5f0002049a016c1fd0e3a000435b83ff07021eb43b2880512e600b40648079014607e452f40c98a2a4ffa051c973096e294c25e806b8f162982016c09f12e6028c01688f680230a6c00880371aba4ea42a34011808203fc14d806b00222cd2059c003166902b60208d4c810f0f246c440418006010459a4085a012401a038c071004e0214043409ba49a138a042c0710109021e6828000810b00a4048804d004e000c41c400b8492002a038c5e51bd101be001802680bf2ccc02240298002009a010c0910001000e01080030052017c07f80d10ac2324c93d824f2699017e01080030052476400080ad016610dc02f927b233e41e48de80a701be015c135829910d2026c1bb9113131628d41a4832f2381017e0108003005203440008c9322262c5c52c809080b30c1402c4021804200b607980fe8043014c01d8071005200040248437016602b405a809f00be01bc7cc91db13161524010802d0622074433181a7046204ca016c35512a62aac390842c804300a402f806f23b6000421b8953016a15244c580d300e20124512802d146a044444e808500421f6c5d68c02810b135c05a8001113a069c2e685cb05224d4c3e1821880df01c402480ad01ce01bc05980b500820a6c14b88ff0afa2ca202fc029000210ac05680b512fa251c02f82630536035a02fc001005229fc105842b128e02d44be81030536017c06b4071800208fc01f804b005210dc21590c923b64afa000c00102ba000c068808501fe1584182927b00e10216000808502ba0a5c00140858002057400190af233e01c4182911280e3324c014405b84ce25e45c3400191ee016c9e88c4f02ba08040428a2b0002097c038831100a101c650d808700e2298a043c2cb068a0c8c9514001810a28ac1a2820100b6313c11f815d053e467c4408a4114360324165800112e6006c531869f25464b643d487ad105a1e543ea86f3127e0bd43de842f082d021602d93d1189e057413381351102021a02dd3d1189e057447b805b04560214133813505560ab41a181df241102160ae8c4f00b608ac47b8a6101c6298c04288032142294a042ca6111ee08040718a630c6628ac1a2869f0a7213c491787a50f364f440ae8c4f00b608ac0428cad0592372c0a290d9283225cc52d825f182e08dc15640e391ee28ac697801b12e624fc0b4812903160394626405b91ee08045308c4f047e057414f8a1b01d228ac1a282cb0a7648bc53187a90f4a006c07187950f3625cc96b87d30642016c3de825f056a3dba074c8f727a2057409a8087810e0d5c5314087810e0d9435481d303be03a49058b110db901c600d807080b70b2450d8d2f14c2057486a8355124e04d43d48a2b05b60b643ca81690fa615dc2bd8571002a045c02d8a53076209ca0a2c2c9069205a496387a10eca064209ad3d102ba05144b9813514b606040438a6314d624fa09ac14512e64f440ae816b026a055c0744135828a25cc0b593d1026a055e1b28a630a062a7449f4135899605749e88c4f24c62904133886302ae0cfc0ef82af175604d20abd20b04ce1c1419b82ad045e085c137414582ba4f449318a4106c62e1c5f588630d620f8452d813582ae5072071c01b27a2)) (q (ReplayFast.packedGroup 6 0x165414b8037053603fc03f80ab00e601d4009805900fa193c3098615000606640608c6104560266125824d0289000e3708653000501f608c804680eb2bcc136896c80e700dc044829b022901b651a840900e90166009859500d901360198047000a35340044047808e026c14d80ff00f22dc401383f91e860ba47204047853603fc023804d066222d40c4404d81fe0a6c14b8047009a1e140098117055a0cc412481a6809b011c07f80c703ce18d41c3812f00920b140394047803603fc02380d101c6026407e4047808e001c02c819d042e013414b829b01fe016c8cf84f10036011403e80a907260002054ca9111e646da03ec4b30002048c1c988f2808f006c0268297053603fc26484b3008a01f410b8059022e06748cf804700b6048c74188f308fe02e41f6905080fb035c18d80470e29016e09e805b242a08bc2c0404d80f20a6c07f804d0036004c03e8107058e02ca026c079052e03fc026919f01fa05bc05f407d852e00dc14d801b0f0a02ac613405981fe0164726807880b30a6c371829701fe01f4000829b052e00dc07f80af026202a4071919f00b20aaa054c6e312b20e1c0dc80fd09da047a03ec139043901b689a864e806301b40188a1880d317b4034832f01fe0a740ee8dfb092630e45c44069865e164c01c80ff000a0a5489f8a0900fa172c0ee8dfb092601a40d780b518721994312811280fb0a542c985cf0b4a0f4405e832f0072001450489f301fe44dc00081dd01660424249807d015102d62498c3901fe103c24f4035806a2cf204dcb3d114e052c07f8037021a392c0448f311e46006c5cd82e91ed1025618f809b00265012045c3f91d690226049807e81070ca407b4061887218d403740478126241a017c03700fd004e00d803f0dc608ec00980430162137c6fd4013808e018401f86e3003645fc1888435002603e41404013808e018401f86e309a2175400d917f04761a943548725116e0c4414184bb0ab228c4009802e80c3011c01f812a808f011c025801b097a04ec25d8007007e320434a823b1a9a025405a4047800e04ca01fc0050112011c39286e10e4a1a3c030864300361c14353808308c200fa041c68f008e035409f864301050226320808926fa088403080470c7619f40a8808b10fe1a3c2eb80c30239022633e80890116054401b800d008e21dc08e40898e4a011c00680370cfa1b8435380b680c3018433e80470e4a022407d804d019d0226030838d0d4e190433e83150e4a0c9c058844280c31c1400280610e4a0f0c92985af0111011e02386d901aa190c00d813b123a0622023c63b0c82036400d86430276037c06a812d01ce0bb428d9303008e01340d440e7803618ec32080d910fe0bb4278835516d2262c083867081bf006c8fc40d98d9a0e3206ac64300f102d602580b4811319040a74035806a039a00ac0150111031e00380de8183050c06b40b999ee491204ac46b012902d600081008153264405a4063918e01141e38062814b036c1d382e92381023e2bd8a230565020607e8633016501360938008807f005c0474029809a028a00ec6070d95003e019825c800f035c007868f0d2a00fc0258001015212e400380d904ce0a540528adb003a0b94040802881530004007804b0d1e1a540f380a90036040c31b80da8153079c007804b0d1e1a5409d8049000200f467f80db001612fc060400f801e012c44e8000814b02e4024400f807e0cbc3c380a50152168c00783a902c102a619782ad01520122007c0a5065e003c09d816d01e1003e01f81db227e164c00780c704ce0a5416f867a814b0cbc05281d725060ac2052c03f065e016c052830903a207940ed8452814b0cbc052928305590296348803f065e016c06a80a50091035623d82a70715031e0ed80c6818300a4173866a817300b41238084815300fc06b8267007a029489f800f03b60b7a052c03d007e05b414a80050cf502866fd931b03b901a626d9127091a15ec2558ca717e2118c154406380d20fec874405d800a0e9a023c0a90d1e02a402391c700861494055907700f6146c393818d0f0a343c1c486a50d2a00be031802f1826346c4b483c707920172031c0a101de25a4052806301d102a629291c7015602a483b807b021a0634393878506e619ea054c4bb0da61b348e380c9091600140304055826603e4000804504660f1c0774047a336015405c815d0dfa1bec0a3819b034a011c054831701aa08ac07b81e525c20442054c29922f60ab2023c0550172006c0ae872b03621c5c0a3803501fa02cc05f8633020a034425b8001008e0304252839701220014054415d8d2602e20abc0cb01fa02cc29d80d282ab02ec07e81bd016502e614d814700aa06c40d2855b0031011e02380b8828f01540d8814a828b00046378b6a826b02fc08380fd036602ca02ac29b00f5000e00180548267000c0b240ed800603b2065c003019504160018104824f000c47d401980060062054c0030151045e00181ba8223000c647410180060402086c0030961041e0018a208207000c51e40ff800605f207ec00318cd03e60018c7c81eb000c55640f380060432074c0031185039e0018aae81cb000c0aa40e380061ffa06fc003130d035e001838e81a7000c50e40d1800642a2064c0030f3903060018944817f000c49840bb8006244205cc003146d) (q (ReplayFast.packedGroup 6 0x56c025801b1b52005468384071b150026003800100060062003c037000a0c6c001c017000e000c00281dd1bf600348924007806600e42f2802b000202940198039005600140038295006600e42f2802b0006000400281dd00420e9c06d802705ce007c01a84f90dae1b44253400780260d941b18030800b002400580050016008c003803323d20074347800e8017005c011800701360094008802d009200f40058a7b080e306a012c023000e00da00ec687007e1a3c8e7805720f62adc5799405218e0072011c00900721a54048803900661a5400b831125f2008c01382950149008e019801700720c4497c80230d2a00a401283a68053000c0198695097a00a201cc003269900de00a9136806b0a7c0404031853e04d2009c1250025009e15a8012804b0a7c071401f853e030200dc03b0091006602180c6802300144628010802701040178019142600dc50787230036281c00f810f002605344b283430216283200fc019142600dc01a8a0e803700645098037141e006c7e689648037006400d8a12803300bc496803912ca007c00c836313fa1a7c95287a91056009450386370329009625e80251421006600f892d003212f450892a50f5220ac012c99b0049006649686b7140e00645088631140e193409680268033281c4968019025a18dc0184019940e24b435b8019025a069c0228f14803f283c496871d003e010201cc92d14d6010200fc01f001100d65088035125a1c8c95a880900361ebc4938964806b10ec02040318d1e009e00b8386804b12dc505401986ae284a00bc017092603fc0ee40179872006400b802712ee17f200bc019006e03340128019262200cc06680390276082444c80450062000400b8069001d005e0198b0d20f6005a007c03d001e012200cc03501fe03344778019018a011201acb0d01fe00cc0668029800202b4031401d803a0c7a013c027097600a2013c4bd2622028c0238027000e00d2013c695006a009c02f8000808f00d4022c0d101da02fa014c4bd005204ec98882090a9a0ecc01c837b08360524015403b80ca019c03b40278056000401b802701e6049c21c91bd233e029c93d860720f232b401d857f04d212ec25b822500d61194037807702421c6485d83930a22021a021c5bf009100de8e380370a4a010c0ee4037801201e40238037238e0e4c022813b00c2247402e8386808f01e48e3813b007e0b5425d804303ba37ec2ac804701420dd42bd8bf0808f2acc1b08045080229e2021c01500f500de8e380e50e4e00dc292851b02be02c40218b17167a37ec000844302c6024201bd1c700860772018c0390c0e037493d82fb009e221a017c03b004f00bc13f807b00a6026c2fa8053004d00be0298b3c805b00548964027804e006c079402b80123534002806900450036006800500560084099402b8da61b64016802f0a3e00fc049802b02a6066487980c9064900be01f86d90da61b34006802d0a3e43cc018924d09c2165404a864f0c3200ba018c3d7013a1994649828b053a01c401b8962805f13b40608b7519ba009c14393ca805b4cd436c803f005e49342958031005a0a72018c03f005e493429584970ade4cd400686d900f600c44b193cb00e200de0228407196500c636c80e0805f00340178647026d00be00686cd0da604dc31f803110dd003636c803f0a4a146c99a802f249a0f7c0068595053a088a018c3c3012d00be28d9335238e1b6403d802d812600bc14e402580620002008c5e51902004489b4023804a008c2f28a3a8047009458b85e519023c640118011065e164c05e82b50b920c3455e827507ba0fa2012c0331a99008e14a8082802b005414d803700064b7414b801b0192241401180ab01fe32e42b882df008d000e01180150036000c01b8089004a14941c84025853600dc00180150046085c00d808900fe02340138c930ef21f241764023802a006c14b8037053603fc05580c9120a008c05f8107019604a415c4023802a000c14b8037184e2224771401580b20134001846b006e0a6c07f80550312005459489f304920954042802d2382008c045802501d6161444d401580b2000c028801501fa02fc25e91b90175005602a804d052e00dc14d919f002a016c044811480b7000c01b829b015e2d7444c805b0245014602a8059009a085c0018297006e0a6c07f807500da01440408ef500e63e8c51190ee80db062423589f30492095404288a1005a02fc011812902b2041c0aa852704122b3425b806c80eb0c5c02a8059052e00dc14d80751dea10440498089120e137c93c815680eb01540018037053601ce77a84110a420222011c02305d63afa02ac05506ae28e202dc52108b213a202ac8b500b2013410b8003052e0a6c07f9345153604f40ba805b242a197c2c080550a4e314202ac0730066172c02a4073806e0204439811b13e6095402a406d836e023c84440598136000c01b829b013e009c453808907f2050488c85270a42067407a865f069e01b2026c04d02320a6c3c680ff00660294000404d806e000c0a581e100fe149c0994047979206140c389f680070a5c01b829b01fe011c0268003015e4b7400d8af31536501430b80590f2201cc04c828e80e703f406580d101a60d3c16581891ef211d47be4059a80a185c5798445051e03f406580e3069e0622001c04d008e) (ReplayFast.packedGroup 0 0x2f0012000c0038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30938 : (runProg 6 (evenMask 217) (s30938,get4 s30938 0) p30938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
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
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h38 h56 h76 h82 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7722,(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z5467 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1940 38),(R Z6386 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2847 127),(R Z6997 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4452,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1078,Z5833,Z1078,Z1078⟩,⟨(R Z2159 u44 44),(R (R Z6542 u98 98) u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3105 108),Z7142,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4886 u56 56) u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1371,(R Z6022 u118 118),Z1371,Z1371⟩,⟨(R u38 Z2357 38),Z6720,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3252 127),Z7458,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5175 u56 56) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6166,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6839 u98 98),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3524,(R Z7588 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R Z7748 u98 98) u104 104),Z35⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5640 u56 56) u120 120),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2024 u104 104),Z6428,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z7035,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,Z4680,Z261,Z261⟩,⟨Z1130,(R (R Z5861 u56 56) u120 120),Z1130,Z1130⟩,⟨(R Z2211 u44 44),Z6572,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7305 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R (R (R Z4934 u56 56) u76 76) u120 120),Z455,Z455⟩,⟨(R Z1468 u31 31),(R Z6056 u28 28),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2381,Z6747,Z2381,Z2381⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7509 u28 28) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z709,(R Z5270 u100 100),Z709,Z709⟩,⟨Z1788,(R Z6256 u98 98),Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R (R Z7641 u28 28) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7779 u104 104),(R u1 Z91 1)⟩,⟨Z976,(R (R (R Z5765 u56 56) u100 100) u120 120),Z976,Z976⟩,⟨Z2083,(R Z6462 u28 28),Z2083,Z2083⟩,⟨Z3002,(R (R Z7085 u88 88) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1194,Z5956,Z1194,Z1194⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6623 u118 118),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3197,(R (R Z7355 u98 98) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5030 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1499,Z6090,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6794 u28 28) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),Z5314,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z6296 u88 88),Z1828,Z1828⟩,⟨(R Z2668 u56 56),(R Z6930 u118 118),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3645,(R Z7663 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z158,(R Z4152 u100 100),(R (R Z7828 u104 104) u118 118),Z158⟩,⟨Z1025,(R (R (R Z5786 u56 56) u100 100) u120 120),Z1025,Z1025⟩,⟨Z2130,Z6500,Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R Z7117 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z356,(R (R Z4796 u56 56) u120 120),Z356,Z356⟩,⟨(R Z1287 u81 81),(R Z5984 u28 28),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2330,Z6690,Z2330,Z2330⟩,⟨(R Z3227 u118 118),(R (R Z7409 u88 88) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5081,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u26 Z1519 26),(R Z6124 u28 28),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2515 49),(R (R Z6819 u28 28) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R Z7562 u88 88) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),Z5399,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z6346,Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R Z6971 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,(R (R Z7690 u98 98) u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z7731,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z5493,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1944 38),(R (R Z6394 u88 88) u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2855 u120 120),(R Z7009 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4560 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1085,(R (R Z5840 u56 56) u120 120),Z1085,Z1085⟩,⟨(R u108 Z2166 108),(R Z6548 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3110,(R Z7155 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),Z4892,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z6028,Z1389,Z1389⟩,⟨Z2361,(R Z6729 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R (R Z7489 u28 28) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z5186,Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6238 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6844 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3547,(R Z7596 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R (R Z7753 u98 98) u104 104),(R u1 Z40 1)⟩,⟨Z941,(R (R Z5651 u56 56) u120 120),Z941,Z941⟩,⟨Z2029,Z6438,Z2029,Z2029⟩,⟨Z2966,(R Z7058 u98 98),Z2966,Z2966⟩⟩,⟨⟨Z268,Z4704,Z268,Z268⟩,⟨Z1174,(R (R Z5867 u56 56) u120 120),Z1174,Z1174⟩,⟨(R u108 Z2218 108),Z6588,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),(R Z7312 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4949 u56 56) u76 76) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1478,(R Z6064 u98 98),Z1478,Z1478⟩,⟨Z2390,Z6771,Z2390,Z2390⟩,⟨(R u127 Z3296 127),(R Z7513 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z713,(R (R Z5289 u56 56) u120 120),Z713,Z713⟩,⟨Z1809,Z6271,Z1809,Z1809⟩,⟨(R u113 Z2624 113),(R Z6881 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R (R (R Z7645 u28 28) u98 98) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,Z7795,(R u65 Z116 65)⟩,⟨(R u82 Z998 82),(R (R (R Z5771 u56 56) u100 100) u120 120),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2105,(R Z6470 u28 28),Z2105,Z2105⟩,⟨Z3012,(R Z7092 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4765 u56 56) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5966,Z1235,Z1235⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6639 u104 104),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3201,(R Z7361 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R Z5037 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1503 32),(R Z6095 u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6799 u88 88) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R Z7536 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),(R Z5342 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1837,Z6308,Z1837,Z1837⟩,⟨(R Z2673 u56 56),(R Z6939 u104 104),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3654,(R (R Z7670 u28 28) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z164,Z4172,Z7839,Z164⟩,⟨Z1052,Z5818,Z1052,Z1052⟩,⟨Z2135,Z6518,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7125,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z369,(R Z4828 u100 100),Z369,Z369⟩,⟨(R u26 Z1307 26),(R Z5991 u98 98),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2343,Z6698,Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z7431 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5128 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1546,(R Z6132 u98 98),Z1546,Z1546⟩,⟨(R u49 Z2519 49),(R Z6825 u28 28),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3460,(R (R Z7566 u88 88) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5409 u56 56) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1928 38),(R (R Z6354 u28 28) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2744 113),(R (R Z6975 u28 28) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,(R (R Z7695 u98 98) u118 118),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R (R Z7739 u98 98) u118 118),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5506 u56 56) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,(R Z6402 u28 28),Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z7015,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4580 u56 56) u100 100) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1092,(R (R Z5847 u56 56) u120 120),Z1092,Z1092⟩,⟨(R u108 Z2174 108),(R Z6559 u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3114 108),Z7160,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4898 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,Z6038,Z1429,Z1429⟩,⟨(R u38 Z2365 38),(R Z6736 u28 28),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3260 127),(R Z7497 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,Z5193,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6849 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3566,(R Z7630 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z7758 u98 98),(R u65 Z63 65)⟩,⟨Z951,Z5692,Z951,Z951⟩,⟨Z2035,(R Z6450 u28 28),Z2035,Z2035⟩,⟨Z2977,(R Z7066 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z284,(R (R Z4724 u56 56) u120 120),Z284,Z284⟩,⟨(R Z1180 u88 88),Z5875,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2225 108),Z6600,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),(R Z7319 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z481,(R (R (R Z4988 u56 56) u76 76) u120 120),Z481,Z481⟩,⟨Z1482,Z6071,Z1482,Z1482⟩,⟨Z2397,Z6778,Z2397,Z2397⟩,⟨Z3319,(R (R Z7520 u88 88) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z717,Z5297,Z717,Z717⟩,⟨(R Z1814 u100 100),Z6283,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6889 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R Z7802 u104 104),(R u65 Z127 65)⟩,⟨Z1005,(R Z5775 u100 100),Z1005,Z1005⟩,⟨Z2110,(R Z6483 u28 28),Z2110,Z2110⟩,⟨(R Z3016 u90 90),(R Z7100 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4781 u56 56) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,Z5971,Z1273,Z1273⟩,⟨Z2312,(R (R Z6648 u104 104) u118 118),Z2312,Z2312⟩,⟨Z3213,Z7392,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5048 u56 56) u76 76) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z6108,Z1510,Z1510⟩,⟨(R Z2477 u44 44),(R Z6805 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3420,(R (R Z7546 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5374 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1874 38),Z6316,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2695 u120 120),(R Z6948 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3683,(R Z7677 u28 28),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4244 u56 56) u120 120),(R Z7852 u118 118),Z179⟩,⟨Z1063,Z5823,Z1063,Z1063⟩,⟨Z2143,(R Z6528 u118 118),Z2143,Z2143⟩,⟨Z3082,(R Z7129 u98 98),Z3082,Z3082⟩⟩,⟨⟨Z377,(R (R Z4846 u56 56) u120 120),Z377,Z377⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),Z6000,(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨Z2348,(R Z6704 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z7440,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5151 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6143 u104 104),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6829 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R (R Z7571 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z758,(R (R Z5416 u56 56) u120 120),Z758,Z758⟩,⟨(R u38 Z1932 38),(R (R Z6362 u88 88) u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2763 38),(R Z6981 u28 28),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3722,(R Z7705 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7744 u98 98),(R u65 Z28 65)⟩,⟨(R u82 Z906 82),(R Z5611 u100 100),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2015,(R Z6411 u98 98),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4656,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1110,Z5853,Z1110,Z1110⟩,⟨(R Z2187 u98 98),(R (R Z6564 u98 98) u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3125 63),(R Z7170 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4911 u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6046 u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2375,(R Z6741 u104 104),Z2375,Z2375⟩,⟨(R u63 Z3265 63),(R (R Z7503 u28 28) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z5212 u100 100),Z704,Z704⟩,⟨Z1770,Z6251,Z1770,Z1770⟩,⟨(R u49 Z2595 49),(R Z6856 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,(R Z7635 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3874,(R (R Z7766 u98 98) u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z966 u81 81),(R (R Z5706 u56 56) u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2043 38),(R (R Z6456 u28 28) u98 98),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2986,(R Z7072 u98 98),Z2986,Z2986⟩⟩,⟨⟨Z294,(R Z4733 u76 76),Z294,Z294⟩,⟨Z1185,Z5931,Z1185,Z1185⟩,⟨(R u108 Z2271 108),Z6616,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3188,(R Z7346 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5015 u76 76) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1494,Z6079,Z1494,Z1494⟩,⟨Z2401,Z6784,Z2401,Z2401⟩,⟨Z3327,(R (R (R Z7524 u88 88) u98 98) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z721,(R (R Z5304 u56 56) u120 120),Z721,Z721⟩,⟨Z1821,(R Z6288 u118 118),Z1821,Z1821⟩,⟨Z2655,Z6897,Z2655,Z2655⟩,⟨Z3639,(R Z7654 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R Z4092 u76 76),(R Z7817 u118 118),Z139⟩,⟨(R u82 Z1012 82),(R Z5779 u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2116,(R Z6492 u28 28),Z2116,Z2116⟩,⟨(R u63 Z3025 63),(R (R Z7111 u28 28) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4789 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5978,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2319,(R Z6667 u118 118),Z2319,Z2319⟩,⟨Z3222,(R (R Z7399 u28 28) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z576,(R (R (R Z5055 u56 56) u76 76) u120 120),Z576,Z576⟩,⟨(R u32 Z1514 32),(R Z6115 u88 88),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u108 Z2493 108),(R Z6811 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3436,(R (R Z7551 u88 88) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z745 79),(R Z5381 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),Z6338,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6955 u88 88),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3690,(R Z7686 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4360 u56 56) u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1072 u81 81),Z5827,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2153,(R Z6536 u98 98),Z2153,Z2153⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7134 u98 98),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z390,Z4879,Z390,Z390⟩,⟨(R (R Z1364 u28 28) u31 31),Z6008,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u38 Z2353 38),(R Z6712 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),(R (R Z7446 u98 98) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5166,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1620 32),Z6159,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u113 Z2532 113),Z6835,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,(R Z7578 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z762 15),Z5449,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1936 38),(R Z6372 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2806,(R Z6990 u118 118),Z2806,Z2806⟩,⟨Z3739,(R Z7714 u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7727,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5470 u56 56) u100 100) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1941 38),(R Z6388 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2849 127),(R Z6998 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4456,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1079,Z5834,Z1079,Z1079⟩,⟨(R Z2162 u44 44),(R (R Z6543 u98 98) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3107 108),(R Z7145 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4888,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1375,(R Z6023 u118 118),Z1375,Z1375⟩,⟨Z2358,(R Z6721 u98 98),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z7471 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z6168,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨Z2541,(R Z6840 u98 98),Z2541,Z2541⟩,⟨Z3525,(R (R Z7590 u98 98) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R (R Z7750 u98 98) u104 104),(R u1 Z36 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5644 u56 56) u120 120),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R Z2025 u104 104),Z6434,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7036 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4684 u56 56) u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1167,(R (R Z5863 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z2212 u44 44),(R Z6575 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R Z7307 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4936 u76 76),Z459,Z459⟩,⟨(R Z1469 u31 31),Z6060,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2384,Z6764,Z2384,Z2384⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7510 u28 28) u88 88) u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z710,(R Z5272 u100 100),Z710,Z710⟩,⟨Z1789,Z6260,Z1789,Z1789⟩,⟨(R u113 Z2621 113),(R Z6868 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7642 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R (R Z7780 u104 104) u118 118),(R u1 Z92 1)⟩,⟨Z977,(R Z5768 u100 100),Z977,Z977⟩,⟨Z2084,(R Z6464 u28 28),Z2084,Z2084⟩,⟨Z3003,(R (R Z7088 u88 88) u104 104),Z3003,Z3003⟩⟩,⟨⟨(R Z299 u102 102),Z4761,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u32 Z1196 32),Z5958,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6624 u118 118),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3198,(R Z7356 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z5031 u76 76),Z512,Z512⟩,⟨Z1500,Z6091,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6795 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,(R (R Z7530 u88 88) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z5315,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1830,Z6298,Z1830,Z1830⟩,⟨(R Z2669 u56 56),Z6931,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3647,(R (R Z7665 u28 28) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z159,Z4160,(R (R Z7830 u104 104) u118 118),Z159⟩,⟨Z1046,(R (R (R Z5787 u56 56) u100 100) u120 120),Z1046,Z1046⟩,⟨Z2131,Z6504,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z7118 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z359,Z4797,Z359,Z359⟩,⟨(R u26 Z1294 26),Z5986,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2338,Z6691,Z2338,Z2338⟩,⟨(R Z3228 u118 118),(R Z7423 u28 28),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5085 u56 56) u120 120),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1534,Z6126,Z1534,Z1534⟩,⟨(R u49 Z2516 49),(R Z6820 u28 28),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3454,(R Z7563 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5400 u56 56) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1925 38),Z6348,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2738 113),(R (R Z6972 u28 28) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,(R Z7691 u98 98),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R Z7732 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R (R Z5496 u56 56) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R (R Z6396 u88 88) u118 118),Z1977,Z1977⟩,⟨Z2912,Z7010,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4568 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,Z5843,Z1086,Z1086⟩,⟨Z2168,(R Z6555 u98 98),Z2168,Z2168⟩,⟨(R u108 Z3111 108),(R (R Z7156 u104 104) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4893,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R u38 Z2362 38),Z6730,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3257 127),(R Z7490 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R (R Z5187 u56 56) u120 120),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6240 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6845 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3551,Z7602,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z7755 u98 98),(R u1 Z42 1)⟩,⟨Z948,(R (R (R Z5669 u56 56) u100 100) u120 120),Z948,Z948⟩,⟨(R u38 Z2031 38),(R Z6442 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2968,(R Z7061 u104 104),Z2968,Z2968⟩⟩,⟨⟨Z275,(R (R Z4709 u56 56) u120 120),Z275,Z275⟩,⟨(R Z1176 u88 88),(R (R Z5869 u56 56) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2219 108),Z6591,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4951 u76 76),Z472,Z472⟩,⟨Z1479,Z6067,Z1479,Z1479⟩,⟨Z2393,Z6773,Z2393,Z2393⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7515 u88 88) u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z714,Z5293,Z714,Z714⟩,⟨Z1810,Z6272,Z1810,Z1810⟩,⟨(R u113 Z2632 113),Z6882,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R (R Z7646 u28 28) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7799 u104 104),(R u65 Z117 65)⟩,⟨(R u82 Z999 82),(R Z5772 u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2107,(R Z6478 u28 28),Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R (R Z7093 u88 88) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4768,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),Z5967,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2295,(R Z6642 u104 104),Z2295,Z2295⟩,⟨Z3203,(R Z7380 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5039 u56 56) u76 76) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1504 32),(R Z6096 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2454,(R Z6802 u88 88),Z2454,Z2454⟩,⟨Z3395,(R (R Z7539 u88 88) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5349 u56 56) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1840 u44 44),(R Z6310 u98 98),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2682,(R Z6944 u118 118),Z2682,Z2682⟩,⟨Z3656,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4180 u56 56) u120 120),Z7841,Z165⟩,⟨Z1053,Z5819,Z1053,Z1053⟩,⟨Z2136,Z6520,Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R Z7126 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z372,(R (R Z4835 u56 56) u120 120),Z372,Z372⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),(R Z5992 u98 98),(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨Z2344,Z6700,Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R (R Z7432 u28 28) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5135 u56 56) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6136,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6826 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R Z7567 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5412 u56 56) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1929 38),(R (R Z6356 u28 28) u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),(R Z6978 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,(R Z7696 u98 98),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7740 u98 98),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5507 u56 56) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1998,(R Z6404 u28 28),Z1998,Z1998⟩,⟨(R u113 Z2940 113),(R Z7016 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4624,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z5849,Z1096,Z1096⟩,⟨(R u108 Z2175 108),(R Z6560 u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3116 108),Z7162,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4901 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6040,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z6737,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3261 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,Z5204,Z696,Z696⟩,⟨(R u38 Z1723 38),(R Z6246 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6853,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3572,(R Z7632 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3866,(R Z7763 u98 98),(R u82 (R u65 Z64 65) 82)⟩,⟨Z960,(R (R Z5699 u56 56) u120 120),Z960,Z960⟩,⟨Z2037,(R Z6452 u28 28),Z2037,Z2037⟩,⟨(R u26 Z2978 26),Z7067,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z285,(R (R Z4725 u56 56) u120 120),Z285,Z285⟩,⟨Z1181,Z5879,Z1181,Z1181⟩,⟨Z2229,(R Z6603 u104 104),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z7332 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z492,(R Z4995 u76 76),Z492,Z492⟩,⟨Z1483,Z6072,Z1483,Z1483⟩,⟨(R Z2398 u102 102),(R Z6781 u28 28),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,(R Z7521 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z718,Z5298,Z718,Z718⟩,⟨(R Z1815 u100 100),Z6284,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6891 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R (R Z7651 u28 28) u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4040 u56 56) u120 120),Z7807,(R u65 Z128 65)⟩,⟨Z1006,(R (R (R Z5776 u56 56) u100 100) u120 120),Z1006,Z1006⟩,⟨Z2112,(R (R Z6486 u28 28) u118 118),Z2112,Z2112⟩,⟨(R Z3017 u90 90),(R Z7107 u28 28),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4783,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,Z5972,Z1274,Z1274⟩,⟨Z2313,(R Z6651 u104 104),Z2313,Z2313⟩,⟨Z3215,(R Z7395 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5051 u56 56) u76 76) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z6110,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2478,Z6807,Z2478,Z2478⟩,⟨Z3432,(R (R Z7548 u88 88) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R Z5378 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z6327,Z1886,Z1886⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6949 u88 88) u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3684,(R (R Z7683 u28 28) u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4301 u56 56) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1064,Z5824,Z1064,Z1064⟩,⟨Z2144,Z6530,Z2144,Z2144⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7130 u98 98) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z378,(R Z4861 u100 100),Z378,Z378⟩,⟨Z1341,(R Z6003 u104 104),Z1341,Z1341⟩,⟨(R u38 Z2350 38),Z6706,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),Z7441,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5154 u56 56) u100 100) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6830,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7574 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z759 15),(R Z5433 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1933 38),(R (R Z6363 u88 88) u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2770 38),(R Z6982 u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3724,Z7708,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R Z7745 u98 98),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R (R Z5614 u56 56) u100 100) u120 120),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2016,(R Z6412 u98 98),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z7026,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4664 u56 56) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1119 82),(R (R Z5854 u56 56) u120 120),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2189,(R Z6566 u98 98),Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z7171,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4914 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6048 u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2377,Z6742,Z2377,Z2377⟩,⟨(R u63 Z3267 63),(R (R Z7504 u28 28) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z705,(R (R Z5219 u56 56) u120 120),Z705,Z705⟩,⟨Z1783,Z6252,Z1783,Z1783⟩,⟨(R u49 Z2596 49),(R Z6861 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3589,(R (R Z7636 u28 28) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7767 u98 98),Z88⟩,⟨(R Z967 u81 81),(R Z5761 u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z2045 38),(R Z6458 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2992,(R Z7082 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z295 u102 102),(R Z4734 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1187 32),Z5943,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2274 108),Z6619,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3194,Z7349,Z3194,Z3194⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5016 u76 76) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1495,Z6080,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6786 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,(R (R Z7525 u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z722,(R (R Z5307 u56 56) u120 120),Z722,Z722⟩,⟨Z1822,Z6290,Z1822,Z1822⟩,⟨Z2656,Z6900,Z2656,Z2656⟩,⟨Z3641,(R Z7657 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z4104 u76 76),(R (R Z7821 u104 104) u118 118),Z141⟩,⟨Z1016,(R (R (R Z5780 u56 56) u100 100) u120 120),Z1016,Z1016⟩,⟨Z2121,(R Z6494 u98 98),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z7112 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4791,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5980,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2326,(R Z6668 u118 118),Z2326,Z2326⟩,⟨(R Z3224 u118 118),(R Z7400 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z5070 u56 56) u120 120),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u32 Z1515 32),(R Z6116 u88 88),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2504 u104 104),Z6815,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3437,(R Z7553 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z746 79),Z5393,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),Z6339,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,(R (R Z6957 u88 88) u118 118),Z2700,Z2700⟩,⟨Z3691,(R (R Z7687 u28 28) u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4432 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1074 u81 81),Z5828,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2154,(R Z6538 u98 98),Z2154,Z2154⟩,⟨Z3099,(R (R Z7135 u98 98) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4880 u56 56) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6014,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2354,Z6715,Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7450 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5167,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1621 32),(R Z6162 u118 118),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2534 113),Z6836,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R Z7581 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z763 15),Z5450,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1937 38),(R (R Z6376 u88 88) u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2820 63),(R Z6993 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3756,(R Z7715 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R Z7728 u118 118),(R u1 Z8 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z5485 u56 56) u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1942 38),(R Z6390 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2850 127),(R (R Z6999 u98 98) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4460 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1080,(R (R Z5835 u56 56) u120 120),Z1080,Z1080⟩,⟨(R u108 Z2163 108),(R (R Z6544 u98 98) u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3108,Z7148,Z3108,Z3108⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4890,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1381,(R Z6024 u118 118),Z1381,Z1381⟩,⟨(R u38 Z2359 38),(R Z6724 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3254 127),(R (R Z7472 u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R (R Z5180 u56 56) u120 120),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6235,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z6841 u98 98) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3545,(R Z7594 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R (R Z7751 u98 98) u104 104),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5647 u56 56) u120 120),Z917,Z917⟩,⟨(R Z2027 u104 104),Z6435,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z7054 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z263 38),Z4688,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1168,Z5864,Z1168,Z1168⟩,⟨(R Z2214 u44 44),(R Z6576 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R Z7309 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4942 u76 76) u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1470 u31 31),(R Z6062 u98 98),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2386,Z6768,Z2386,Z2386⟩,⟨(R u127 Z3291 127),(R (R Z7511 u28 28) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z711,(R (R (R Z5274 u56 56) u100 100) u120 120),Z711,Z711⟩,⟨Z1791,Z6264,Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6873,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R (R Z7643 u28 28) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R Z7781 u104 104),(R u1 Z104 1)⟩,⟨Z980,(R Z5769 u100 100),Z980,Z980⟩,⟨Z2096,(R (R Z6466 u28 28) u104 104),Z2096,Z2096⟩,⟨Z3005,(R Z7089 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z302 15),Z4762,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u32 Z1199 32),Z5959,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6628,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3199,(R Z7359 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),(R Z5032 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z6092,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6796 u88 88) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,(R (R Z7532 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5324 u56 56) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1831,(R Z6302 u28 28),Z1831,Z1831⟩,⟨(R Z2670 u56 56),(R Z6932 u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3649,(R Z7666 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z160,Z4164,(R Z7831 u104 104),Z160⟩,⟨Z1048,(R Z5788 u100 100),Z1048,Z1048⟩,⟨Z2133,(R Z6507 u104 104),Z2133,Z2133⟩,⟨(R u127 Z3056 127),Z7120,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z365,Z4798,Z365,Z365⟩,⟨(R u26 Z1295 26),Z5987,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2339,(R Z6695 u118 118),Z2339,Z2339⟩,⟨(R Z3229 u118 118),(R (R Z7424 u28 28) u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z5099 u56 56) u120 120),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1535,Z6128,Z1535,Z1535⟩,⟨(R u49 Z2517 49),(R (R Z6822 u28 28) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3456,(R (R Z7564 u88 88) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),Z5402,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1926 38),(R Z6350 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2739 113),(R Z6973 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3706,(R Z7693 u98 98),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R (R Z7734 u98 98) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5500 u56 56) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1978,(R Z6398 u88 88),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z7012,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4577 u56 56) u100 100) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1090,(R (R Z5844 u56 56) u120 120),Z1090,Z1090⟩,⟨Z2169,(R Z6556 u98 98),Z2169,Z2169⟩,⟨Z3112,(R Z7157 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),Z4894,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,Z6031,Z1392,Z1392⟩,⟨(R u38 Z2363 38),Z6732,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3258 127),(R (R Z7491 u88 88) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R (R Z5190 u56 56) u120 120),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z6846 u98 98) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3563,(R Z7615 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7756 u98 98),(R u1 Z44 1)⟩,⟨Z949,(R Z5671 u100 100),Z949,Z949⟩,⟨(R u38 Z2032 38),(R Z6444 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u26 Z2969 26),Z7062,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z276,(R (R Z4712 u56 56) u120 120),Z276,Z276⟩,⟨(R Z1177 u88 88),(R (R Z5870 u56 56) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6595 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),(R Z7316 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4963 u56 56) u76 76) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1480,Z6068,Z1480,Z1480⟩,⟨(R Z2395 u102 102),Z6775,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3317,(R Z7518 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z715,Z5294,Z715,Z715⟩,⟨(R Z1812 u100 100),Z6278,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6883 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R (R Z7648 u28 28) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R Z7800 u104 104),(R u65 Z118 65)⟩,⟨(R u82 Z1000 82),(R Z5773 u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2108,(R Z6480 u28 28),Z2108,Z2108⟩,⟨(R Z3014 u90 90),(R Z7094 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4769,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1238 26),Z5968,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2300,(R Z6643 u104 104),Z2300,Z2300⟩,⟨Z3209,(R (R Z7381 u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5044 u56 56) u76 76) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),Z6100,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2475 u44 44),(R Z6803 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3397,(R Z7542 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),Z5356,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R Z6311 u98 98),Z1871,Z1871⟩,⟨Z2688,(R Z6946 u88 88),Z2688,Z2688⟩,⟨Z3680,(R (R Z7672 u28 28) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z167,Z4184,(R Z7842 u118 118),Z167⟩,⟨Z1057,(R (R Z5820 u56 56) u120 120),Z1057,Z1057⟩,⟨Z2141,Z6522,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z7127,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z375,(R Z4839 u100 100),Z375,Z375⟩,⟨(R (R u26 Z1311 26) u28 28),Z5994,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2345,(R Z6702 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7434 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z633 15),Z5137,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6139,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z6827 u28 28) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R (R Z7568 u28 28) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),Z5414,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1930 38),(R Z6358 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2750 u118 118),(R Z6979 u28 28),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3719,(R Z7698 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R (R Z7741 u98 98) u104 104),(R u65 Z25 65)⟩,⟨(R u82 Z902 82),(R (R Z5595 u56 56) u120 120),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2001,Z6408,Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R Z7018 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1107 82),(R (R Z5850 u56 56) u120 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u108 Z2178 108),(R (R Z6562 u98 98) u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3117 108),(R Z7168 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4902 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6042,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2367,(R Z6738 u98 98),Z2367,Z2367⟩,⟨(R u127 Z3263 127),(R (R Z7501 u28 28) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,(R (R Z5205 u56 56) u120 120),Z697,Z697⟩,⟨Z1736,(R Z6248 u28 28),Z1736,Z1736⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6854 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3575,(R (R Z7633 u28 28) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R (R Z7764 u98 98) u118 118),(R u65 Z66 65)⟩,⟨(R Z964 u81 81),(R (R Z5702 u56 56) u120 120),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2039,(R (R Z6454 u28 28) u98 98),Z2039,Z2039⟩,⟨(R u26 Z2981 26),(R Z7070 u28 28),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z287,(R (R Z4727 u56 56) u120 120),Z287,Z287⟩,⟨Z1183,(R Z5907 u28 28),Z1183,Z1183⟩,⟨Z2241,Z6607,Z2241,Z2241⟩,⟨Z3175,(R Z7343 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z503,(R (R (R Z4999 u56 56) u76 76) u120 120),Z503,Z503⟩,⟨Z1490,(R Z6075 u104 104),Z1490,Z1490⟩,⟨(R Z2399 u102 102),Z6782,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3324,(R (R Z7522 u88 88) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z719,(R (R Z5300 u56 56) u120 120),Z719,Z719⟩,⟨Z1817,(R Z6286 u118 118),Z1817,Z1817⟩,⟨Z2645,(R Z6894 u104 104),Z2645,Z2645⟩,⟨Z3633,(R Z7652 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4052 u76 76),(R Z7813 u118 118),(R u65 Z129 65)⟩,⟨(R u82 Z1010 82),(R Z5777 u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2113,(R (R Z6488 u28 28) u118 118),Z2113,Z2113⟩,⟨Z3018,(R (R Z7108 u28 28) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4784,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R Z5975 u88 88),Z1277,Z1277⟩,⟨Z2314,Z6660,Z2314,Z2314⟩,⟨Z3216,Z7396,Z3216,Z3216⟩⟩,⟨⟨(R Z562 u76 76),(R Z5052 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z6112,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2479 u44 44),(R Z6808 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3433,(R (R Z7549 u88 88) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5379 u56 56) u100 100) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z6334,Z1911,Z1911⟩,⟨(R Z2697 u100 100),(R Z6951 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3686,(R Z7684 u28 28),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4303 u56 56) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1070 u81 81),(R (R Z5825 u56 56) u120 120),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2145,Z6532,Z2145,Z2145⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7131 u98 98),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z379,(R Z4862 u100 100),Z379,Z379⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6004 u104 104),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2351,(R Z6710 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3242 63),(R Z7442 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5156 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6155,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6831,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3501,(R (R Z7576 u28 28) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5440 u56 56) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1934 38),(R (R Z6364 u88 88) u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2773 38),(R Z6985 u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3733,(R Z7710 u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3814,(R (R Z7746 u98 98) u118 118),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5629 u56 56) u120 120),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2019,Z6416,Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z7032 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4668,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5857 u56 56) u120 120),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2203,(R Z6567 u98 98),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7172 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4918 u56 56) u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z6052,Z1447,Z1447⟩,⟨Z2378,Z6745,Z2378,Z2378⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7505 u28 28) u88 88) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z706,Z5253,Z706,Z706⟩,⟨Z1786,(R Z6254 u98 98),Z1786,Z1786⟩,⟨(R u49 Z2597 49),(R Z6865 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,(R Z7639 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R (R Z7768 u98 98) u118 118),(R u1 Z89 1)⟩,⟨(R Z969 u81 81),(R Z5762 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2048,(R Z6459 u28 28),Z2048,Z2048⟩,⟨Z2994,(R (R Z7083 u28 28) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z296 u102 102),(R Z4746 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 Z1190 32),(R Z5947 u118 118),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2280 108),Z6620,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3195,Z7350,Z3195,Z3195⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5017 u76 76) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,Z6087,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6790,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R (R Z7527 u88 88) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z723,(R (R Z5310 u56 56) u120 120),Z723,Z723⟩,⟨Z1824,Z6292,Z1824,Z1824⟩,⟨Z2661,(R Z6918 u88 88),Z2661,Z2661⟩,⟨Z3642,(R (R Z7658 u28 28) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4112 u56 56) u76 76) u120 120),(R Z7822 u104 104),Z146⟩,⟨(R Z1021 u88 88),(R Z5781 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,(R Z6495 u98 98),Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z7114 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4794,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5982 u28 28),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2327,Z6670,Z2327,Z2327⟩,⟨(R Z3225 u118 118),(R Z7402 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z587 u44 44),Z5076,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1516 32),Z6120,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2509 49),(R Z6816 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3439,(R Z7556 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5394 u56 56) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R Z6342 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6958 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3697,(R Z7688 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4440,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),Z5830,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2155,(R Z6539 u98 98),Z2155,Z2155⟩,⟨(R u108 Z3100 108),(R Z7136 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z401 u104 104),Z4883,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1369,Z6016,Z1369,Z1369⟩,⟨Z2355,(R Z6717 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5169 u56 56) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z6163 u118 118),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u113 Z2535 113),(R Z6837 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,Z7582,Z3519,Z3519⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5451 u56 56) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1938 38),(R Z6379 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2826 63),(R (R Z6994 u98 98) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R (R Z7716 u104 104) u118 118),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7730 u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z5491 u56 56) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1943 38),(R Z6391 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2852 127),(R Z7000 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4504 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1084,(R (R Z5836 u56 56) u120 120),Z1084,Z1084⟩,⟨(R u108 Z2165 108),(R Z6547 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3109 108),(R Z7150 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z406,(R (R Z4891 u56 56) u120 120),Z406,Z406⟩,⟨Z1382,Z6026,Z1382,Z1382⟩,⟨Z2360,Z6728,Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R Z7486 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,(R (R Z5184 u56 56) u120 120),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6842 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3546,(R (R Z7595 u98 98) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R (R Z7752 u98 98) u104 104) u118 118),(R u1 Z39 1)⟩,⟨Z940,(R (R Z5650 u56 56) u120 120),Z940,Z940⟩,⟨(R Z2028 u104 104),Z6436,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z7057,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4700 u56 56) u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1171,(R (R Z5866 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u108 Z2217 108),Z6580,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4945 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1471 u31 31),(R Z6063 u98 98),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2387,(R Z6769 u98 98),Z2387,Z2387⟩,⟨(R u127 Z3293 127),(R (R Z7512 u88 88) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z712,(R Z5276 u100 100),Z712,Z712⟩,⟨Z1808,(R Z6267 u104 104),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6878,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,(R (R Z7644 u28 28) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R Z7794 u118 118),(R u65 Z115 65)⟩,⟨Z989,(R Z5770 u100 100),Z989,Z989⟩,⟨Z2104,(R (R Z6467 u28 28) u104 104),Z2104,Z2104⟩,⟨Z3008,(R Z7091 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z308 15),Z4763,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1205 u56 56),Z5960,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6631 u104 104),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3200,(R (R Z7360 u98 98) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5033 u56 56) u76 76) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1502 32),(R Z6094 u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6797 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,(R Z7533 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),Z5326,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,Z6306,Z1834,Z1834⟩,⟨Z2671,Z6935,Z2671,Z2671⟩,⟨Z3651,(R (R Z7669 u28 28) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,Z4168,(R (R Z7832 u104 104) u118 118),Z161⟩,⟨Z1051,Z5817,Z1051,Z1051⟩,⟨Z2134,Z6512,Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R Z7121 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,(R (R Z4810 u56 56) u120 120),Z366,Z366⟩,⟨(R u26 Z1298 26),Z5988,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2342,(R Z6696 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R Z7427 u28 28) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,(R (R Z5124 u56 56) u120 120),Z618,Z618⟩,⟨Z1536,(R Z6131 u98 98),Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R Z6823 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R Z7565 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5405 u56 56) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1927 38),(R Z6352 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2743 113),(R Z6974 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3708,(R Z7694 u98 98),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R Z7738 u98 98),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5503 u56 56) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,(R Z6400 u88 88),Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z7014 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4579 u56 56) u100 100) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1091,Z5845,Z1091,Z1091⟩,⟨Z2172,(R Z6558 u98 98),Z2172,Z2172⟩,⟨(R u108 Z3113 108),Z7159,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4895 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z6032,Z1393,Z1393⟩,⟨Z2364,(R Z6734 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R (R Z5191 u56 56) u120 120),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6243,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6847 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3564,(R Z7617 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R (R Z7757 u98 98) u118 118),(R u65 Z62 65)⟩,⟨Z950,(R (R Z5690 u56 56) u120 120),Z950,Z950⟩,⟨(R u38 Z2034 38),Z6448,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u26 Z2972 26),Z7065,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z281,Z4716,Z281,Z281⟩,⟨(R Z1179 u88 88),(R (R Z5872 u56 56) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2224 108),(R Z6596 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4981 u76 76) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1481,Z6070,Z1481,Z1481⟩,⟨(R Z2396 u102 102),(R Z6777 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,(R Z7519 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z716,(R (R Z5295 u56 56) u120 120),Z716,Z716⟩,⟨(R Z1813 u100 100),Z6280,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6887 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R (R Z7649 u28 28) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R (R Z7801 u104 104) u118 118),(R u65 Z126 65)⟩,⟨Z1004,(R Z5774 u100 100),Z1004,Z1004⟩,⟨Z2109,(R Z6482 u28 28),Z2109,Z2109⟩,⟨(R Z3015 u90 90),(R Z7095 u28 28),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4779,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1254,Z5970,Z1254,Z1254⟩,⟨Z2302,(R (R Z6647 u104 104) u118 118),Z2302,Z2302⟩,⟨Z3210,Z7387,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),(R Z5047 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),Z6106,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2476 u44 44),(R (R Z6804 u88 88) u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3412,(R (R Z7544 u88 88) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5360 u56 56) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1873 38),(R Z6312 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6947 u28 28) u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3682,(R Z7674 u28 28),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z173,Z4188,(R Z7851 u118 118),Z173⟩,⟨Z1058,Z5822,Z1058,Z1058⟩,⟨Z2142,(R Z6527 u118 118),Z2142,Z2142⟩,⟨Z3071,(R Z7128 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z376,Z4842,Z376,Z376⟩,⟨(R (R u26 (R Z1312 u18 18) 26) u28 28),Z5996,(R (R u26 (R Z1312 u18 18) 26) u28 28),(R (R u26 (R Z1312 u18 18) 26) u28 28)⟩,⟨Z2347,(R Z6703 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7437 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5150 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6140,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R Z6828 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R Z7569 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5415 u56 56) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1931 38),(R Z6360 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2761 38),(R (R Z6980 u28 28) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3721,Z7702,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7742 u98 98),(R u65 Z27 65)⟩,⟨(R u82 Z903 82),(R Z5610 u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2002,(R Z6410 u98 98),Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R Z7019 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4640 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1108 82),(R (R Z5851 u56 56) u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2181,(R (R Z6563 u98 98) u118 118),Z2181,Z2181⟩,⟨Z3119,Z7169,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z446 65),(R Z4905 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6044,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z6739,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3264,(R (R (R Z7502 u28 28) u88 88) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z702,Z5207,Z702,Z702⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨Z2594,Z6855,Z2594,Z2594⟩,⟨Z3578,(R Z7634 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3873,(R Z7765 u98 98),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z965 u81 81),(R (R Z5705 u56 56) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z2041 38),(R (R Z6455 u28 28) u98 98),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u26 Z2984 26),Z7071,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z290,(R (R Z4728 u56 56) u120 120),Z290,Z290⟩,⟨(R u32 Z1184 32),(R Z5915 u98 98),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2269 108),Z6615,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3177,Z7345,Z3177,Z3177⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5014 u76 76) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1492,(R Z6076 u104 104),Z1492,Z1492⟩,⟨(R Z2400 u102 102),(R Z6783 u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3325,(R (R Z7523 u88 88) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z720,Z5303,Z720,Z720⟩,⟨Z1819,(R Z6287 u118 118),Z1819,Z1819⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨Z3637,(R (R Z7653 u28 28) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4084 u76 76) u100 100),Z7814,(R u65 Z130 65)⟩,⟨(R u82 Z1011 82),(R Z5778 u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2115,(R Z6490 u28 28),Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R Z7109 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4787,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,(R Z5976 u88 88),Z1280,Z1280⟩,⟨Z2318,Z6663,Z2318,Z2318⟩,⟨Z3219,(R Z7397 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z567,(R (R (R Z5054 u56 56) u76 76) u120 120),Z567,Z567⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z6114 u88 88),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u108 Z2492 108),Z6809,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3434,(R (R (R Z7550 u88 88) u104 104) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),(R Z5380 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z6336,Z1912,Z1912⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6952 u88 88) u104 104),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3688,(R (R Z7685 u28 28) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4304 u56 56) u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1071 u81 81),Z5826,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2146,(R Z6535 u98 98),Z2146,Z2146⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7133 u98 98),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z380,(R (R (R Z4865 u56 56) u100 100) u120 120),Z380,Z380⟩,⟨(R (R Z1363 u28 28) u31 31),Z6007,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2352,(R Z6711 u118 118),Z2352,Z2352⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7444 u98 98),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5165,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6156,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6832 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R Z7577 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5444 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1935 38),(R Z6368 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2775 u56 56),Z6989,(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3735,Z7711,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3823,(R Z7747 u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5635 u56 56) u120 120),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2022,(R Z6423 u104 104),Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z7034 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨Z1129,(R (R Z5860 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2204,(R Z6568 u98 98),Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z7296,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4932 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R Z6054 u28 28),Z1452,Z1452⟩,⟨Z2380,(R Z6746 u118 118),Z2380,Z2380⟩,⟨(R u63 Z3270 63),(R (R Z7508 u28 28) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z708,(R (R Z5255 u56 56) u120 120),Z708,Z708⟩,⟨Z1787,(R Z6255 u98 98),Z1787,Z1787⟩,⟨(R u49 Z2598 49),(R Z6866 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,(R Z7640 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z7769 u104 104),(R u1 Z90 1)⟩,⟨Z970,(R Z5764 u100 100),Z970,Z970⟩,⟨(R Z2055 u56 56),(R Z6460 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2997,(R Z7084 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z297 u102 102),(R Z4747 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u32 Z1193 32),Z5954,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6622 u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3196,(R Z7351 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R (R Z5018 u56 56) u76 76) u100 100) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1497,Z6088,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,(R (R Z7528 u88 88) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5311 u56 56) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1825,(R Z6294 u88 88),Z1825,Z1825⟩,⟨Z2667,Z6929,Z2667,Z2667⟩,⟨Z3644,(R (R Z7660 u28 28) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z149,Z4140,(R Z7827 u104 104),Z149⟩,⟨Z1023,(R (R (R Z5783 u56 56) u100 100) u120 120),Z1023,Z1023⟩,⟨Z2128,(R Z6496 u98 98),Z2128,Z2128⟩,⟨(R u127 Z3049 127),(R (R Z7116 u28 28) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4795,Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5983 u28 28),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2329,Z6672,Z2329,Z2329⟩,⟨Z3226,(R (R Z7404 u88 88) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5078 u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u26 Z1517 26),(R Z6122 u28 28),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2511 49),(R Z6818 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R Z7561 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),Z5398,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R Z6344 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6959 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3699,(R Z7689 u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z194,Z4448,Z194,Z194⟩,⟨Z1076,(R (R Z5832 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2156,(R Z6540 u98 98),Z2156,Z2156⟩,⟨Z3101,(R Z7138 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4884,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1370,Z6019,Z1370,Z1370⟩,⟨(R u38 Z2356 38),(R Z6719 u28 28),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3251 127),(R Z7452 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5174,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z6164 u118 118),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u113 Z2537 113),Z6838,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,(R Z7586 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z765 15),Z5453,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1939 38),(R Z6380 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2846 127),(R Z6995 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7717 u104 104),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30938 ok30938)
