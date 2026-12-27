import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s21078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043708267617806041160) (lf 57349) (lf 57349)) (node (lf 7852171285) (lf 9002812830075578630164) (lf 7852171285) (lf 7852171285)) (lf 1827031) (lf 3326247)) (node (node (lf 5301985295) (lf 860288695038050342) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311925) (lf 8707691958588081111082) (lf 68723839311925) (lf 68723839311925)) (lf 13429788193594314408012) (lf 3424633)) (node (node (lf 10537361547) (lf 1062957277017636932) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173263995018) (lf 14496366652) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 8121147479) (lf 8043699236229295472668)) (node (node (lf 1342130966965346314) (lf 74773770584072) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 7852499027) (lf 14093889000144529899582) (lf 138550545711156))) (node (node (node (lf 1409392645) (lf 122604673400840) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 81370840268820) (lf 135802102669479) (lf 135802102669479)) (lf 1876069) (lf 3440961)) (node (node (lf 1204243) (lf 828755794152849450) (lf 1204243) (lf 1204243)) (node (lf 17248559289) (lf 828760194950823986) (lf 17248559289) (lf 17248559289)) (lf 7449927727) (lf 100065222246416)) (node (node (lf 121506572230805) (lf 1099000918181838922) (lf 121506572230805) (lf 121506572230805)) (node (lf 7315628109) (lf 990910678431400004) (lf 7315628109) (lf 7315628109)) (lf 136905775554745) (lf 1966192)) (node (node (lf 11745419407) (lf 990883183660941324) (lf 11745419407) (lf 11745419407)) (lf 1108007568621101266) (lf 8658067577) (lf 136352327729216))) (node (node (node (lf 11208302727) (lf 105015708942348) (lf 11208302727) (lf 11208302727)) (node (lf 4362543157) (lf 1098997066267262996) (lf 4362543157) (lf 4362543157)) (lf 7047274567) (lf 3244363)) (node (node (lf 3557007381) (lf 1004423675128807474) (lf 3557007381) (lf 3557007381)) (node (lf 7047028807) (lf 972885284000137272) (lf 7047028807) (lf 7047028807)) (lf 17248952557) (lf 7600923328666862616592)) (node (node (lf 1269903) (lf 666607512983797768) (lf 1269903) (lf 1269903)) (node (lf 129757137707204) (lf 990910679370924114) (lf 129757137707204) (lf 129757137707204)) (lf 16980599027) (lf 136351656640566)) (node (node (lf 63225878454323) (lf 115454224334860) (lf 63225878454323) (lf 63225878454323)) (lf 121510733439131) (lf 3187075) (lf 131956025983066))) (node (node (node (lf 5033271307) (lf 1004400583371014164) (lf 5033271307) (lf 5033271307)) (node (lf 102816351084699) (lf 118758396362790) (lf 102816351084699) (lf 102816351084699)) (lf 7315742763) (lf 3539297)) (node (node (lf 5838921751) (lf 122609103093820) (lf 5838921751) (lf 5838921751)) (node (lf 58829979623499) (lf 118759604682808) (lf 58829979623499) (lf 58829979623499)) (lf 2007157) (lf 131951865233436)) (node (node (lf 160535408967684) (lf 828737102253850632) (lf 160535408967684) (lf 160535408967684)) (lf 630801) (lf 114852675792889672658288700) (lf 119860592590926)) (node (node (lf 3825639475) (lf 118761349333004) (lf 3825639475) (lf 3825639475)) (lf 6241869853) (lf 3244301) (lf 8855364995867386429492)))) (node (node (node (node (lf 1161938600137375748) (lf 9150666034429723279432) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702322573461) (lf 7453313349478921994260) (lf 134702322573461) (lf 134702322573461)) (lf 876645) (lf 3359023)) (node (node (lf 13892722831) (lf 105014501097510) (lf 13892722831) (lf 13892722831)) (node (lf 516155) (lf 882798992432857130) (lf 516155) (lf 516155)) (lf 132507057873101) (lf 3219847)) (node (node (lf 14698111123) (lf 122609103093830) (lf 14698111123) (lf 14698111123)) (node (lf 6241755211) (lf 1099008059235991612) (lf 6241755211) (lf 6241755211)) (lf 16712130803) (lf 8855419025868775440412)) (node (node (lf 129205167022219) (lf 118756383457288) (lf 129205167022219) (lf 129205167022219)) (lf 7852417045) (lf 2105567) (lf 117659958689846))) (node (node (node (lf 565253) (lf 122604673875976) (lf 565253) (lf 565253)) (node (lf 7010591510958326464662) (lf 972885281584218132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 860261) (lf 3178821)) (node (node (lf 10134659219) (lf 1004410480452206634) (lf 10134659219) (lf 10134659219)) (node (lf 125907840344261) (lf 990910677223440434) (lf 125907840344261) (lf 125907840344261)) (lf 16175194319) (lf 113259361976336)) (node (node (lf 990879889489084564) (lf 1062972121699680338) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 51132458639373) (lf 990899677141106756) (lf 51132458639373) (lf 51132458639373)) (lf 136905641107641) (lf 105565196386356)) (node (node (lf 16174817455) (lf 97860561813516) (lf 16174817455) (lf 16174817455)) (lf 136903762043081) (lf 8658034753) (lf 131954818023496))) (node (node (node (lf 9740205138888510980100) (lf 14965850124) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 136901614297269) (lf 6789167522324991524902) (lf 136901614297269) (lf 136901614297269)) (lf 16577781927) (lf 3244369)) (node (node (lf 3557007381) (lf 882810542673657912) (lf 3557007381) (lf 3557007381)) (node (lf 4899512329) (lf 9002893914660080746552) (lf 4899512329) (lf 4899512329)) (lf 7852679219) (lf 9298059812248247402512)) (node (node (lf 1826967) (lf 990866690986311688) (lf 1826967) (lf 1826967)) (node (lf 122059683872910) (lf 1098993765584797778) (lf 122059683872910) (lf 122059683872910)) (lf 16846315739) (lf 109964048269376)) (node (node (lf 11289920815357093109778) (lf 909834881834975244) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 138003407855819) (lf 3252619) (lf 138555109113976))) (node (node (node (lf 11476885643) (lf 1004410478975811604) (lf 11476885643) (lf 11476885643)) (node (lf 855786745484361882) (lf 8117450189224807006246) (lf 855786745484361882) (lf 855786745484361882)) (lf 15906726091) (lf 3342691)) (node (node (lf 14429642887) (lf 14966128700) (lf 14429642887) (lf 14429642887)) (node (lf 12175328519691929477130) (lf 1062950674377801784) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 112434676557187077582389300) (lf 105563585773596)) (node (node (lf 1324114368627269638) (lf 828737105206640648) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 925713) (lf 139105067180253) (lf 98967723868206)) (node (node (lf 33538661834773) (lf 120953259130892) (lf 33538661834773) (lf 33538661834773)) (lf 761885) (lf 3490073) (lf 7527136375461634375738)))) (node (node (node (node (lf 1138823) (lf 8855419052257054507084) (lf 1138823) (lf 1138823)) (node (lf 134152566751380) (lf 8707691946493453205524) (lf 134152566751380) (lf 134152566751380)) (lf 1594336947366314084) (lf 3227955)) (node (node (lf 13892706439) (lf 118760074952742) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 972888581595545642) (lf 1564859) (lf 1564859)) (lf 139104396091597) (lf 3359103)) (node (node (lf 8043618171440365453450) (lf 14966128710) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59928551710789) (lf 972888583340376132) (lf 59928551710789) (lf 59928551710789)) (lf 16577880279) (lf 1490998)) (node (node (lf 128655344099466) (lf 81367887151116) (lf 128655344099466) (lf 128655344099466)) (lf 7852302357) (lf 2056415) (lf 131953878499386))) (node (node (node (lf 1105927) (lf 1004423672310235144) (lf 1105927) (lf 1105927)) (node (lf 9076653868811560468630) (lf 1062930883168223252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564549) (lf 3342661)) (node (node (lf 12013723795) (lf 1062972119015325738) (lf 12013723795) (lf 12013723795)) (node (lf 1026932878649892996) (lf 945857082320977976) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040911055) (lf 109960827043856)) (node (node (lf 221207) (lf 129757339123820) (lf 221207) (lf 221207)) (node (lf 130305886871749) (lf 120960775323718) (lf 130305886871749) (lf 130305886871749)) (lf 9445854497302812229816) (lf 117659824472116)) (node (node (lf 16107700398) (lf 909828284765110284) (lf 16107700398) (lf 16107700398)) (lf 136354006221000) (lf 17249050873) (lf 119860458373196))) (node (node (node (lf 900799099506311300) (lf 14967046156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136351858475188) (lf 7231952430489609371686) (lf 136351858475188) (lf 136351858475188)) (lf 108807751488355205487820872) (lf 3359067)) (node (node (lf 85771907383428) (lf 118760075100216) (lf 85771907383428) (lf 85771907383428)) (node (lf 14497161412) (lf 1098979471933358136) (lf 14497161412) (lf 14497161412)) (lf 16443662547) (lf 8043708236831480463376)) (node (node (lf 10805813393) (lf 666607515668217864) (lf 10805813393) (lf 10805813393)) (lf 647245) (lf 16846119099) (lf 136352327729216)) (node (node (lf 102816485367955) (lf 120952453644300) (lf 102816485367955) (lf 102816485367955)) (lf 9224371956933029675210) (lf 3326211) (lf 9150449850652492824628))) (node (node (node (lf 42333143965709) (lf 122610043224084) (lf 42333143965709) (lf 42333143965709)) (node (lf 9224227823600260169882) (lf 990883184466690086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250187) (lf 3342697)) (node (node (lf 153933104447496) (lf 909834889686761540) (lf 153933104447496) (lf 153933104447496)) (node (lf 120410282221707) (lf 118760409694268) (lf 120410282221707) (lf 120410282221707)) (lf 139104933028069) (lf 131951865233436)) (node (node (lf 100067236438150) (lf 118756383096840) (lf 100067236438150) (lf 100067236438150)) (lf 7718199315) (lf 139104664527069) (lf 102266661453876)) (node (node (lf 64324987412501) (lf 7748380189865518874644) (lf 64324987412501) (lf 64324987412501)) (lf 139103053766813) (lf 3490079) (lf 8855337980866691924032)))) (node (node (node (node (lf 872488965) (lf 8855419053356566134862) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 909808493555843092) (lf 101717107957927) (lf 101717107957927)) (lf 1925351) (lf 3359035)) (node (node (lf 1140957193) (lf 1062972118746890278) (lf 1140957193) (lf 1140957193)) (node (lf 11806492703664705601592) (lf 828760191998033970) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1080994218402152652) (lf 7895909104260166680592)) (node (node (lf 51131384569877) (lf 122610043666506) (lf 51131384569877) (lf 51131384569877)) (node (lf 59928551710733) (lf 972892981386952772) (lf 59928551710733) (lf 59928551710733)) (lf 16577650871) (lf 1671244)) (node (node (lf 11142328850567594819598) (lf 81370839941132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1540295949585891350) (lf 2023615) (lf 113262583201856))) (node (node (node (lf 4764917767) (lf 105013292728332) (lf 4764917767) (lf 4764917767)) (node (lf 66524279136309) (lf 945837292588253204) (lf 66524279136309) (lf 66524279136309)) (lf 15906676933) (lf 3293511)) (node (node (lf 14161436819) (lf 122607492366386) (lf 14161436819) (lf 14161436819)) (node (lf 12027736550504451858438) (lf 1098979471933276216) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1974385) (lf 7084360451406527102992)) (node (node (lf 1319055) (lf 1099000919389798492) (lf 1319055) (lf 1319055)) (node (lf 120960038027460) (lf 118760812642378) (lf 120960038027460) (lf 120960038027460)) (lf 2056315) (lf 105565330604086)) (node (node (lf 16107700368) (lf 1062950674377408524) (lf 16107700368) (lf 16107700368)) (lf 51133398278219) (lf 17249018049) (lf 119860592590926))) (node (node (node (lf 1138699) (lf 134153237331980) (lf 1138699) (lf 1138699)) (node (lf 33539064487979) (lf 8117396146029278461990) (lf 33539064487979) (lf 33539064487979)) (lf 1925227) (lf 3408225)) (node (node (lf 98966516703364) (lf 1062972119954849848) (lf 98966516703364) (lf 98966516703364)) (node (lf 118760746287240) (lf 972892980581646392) (lf 118760746287240) (lf 118760746287240)) (lf 16846315731) (lf 102265050841116)) (node (node (lf 19596214276) (lf 8707529810309797806088) (lf 19596214276) (lf 19596214276)) (lf 647185) (lf 68727329366077) (lf 131954818023496)) (node (node (lf 1089971177462849682) (lf 118760812396556) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 9224371956382669815962) (lf 3293449) (lf 8043699249423435006004))) (node (node (node (lf 9887797112474236461066) (lf 1099000914557960212) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33539064504349) (lf 828755794622611498) (lf 33539064504349) (lf 33539064504349)) (lf 1941613) (lf 3342701)) (node (node (lf 3959660571) (lf 122610043617348) (lf 3959660571) (lf 3959660571)) (node (lf 129207314768011) (lf 120952453644348) (lf 129207314768011) (lf 129207314768011)) (lf 1135043461982863588) (lf 7527136358968959959068)) (node (node (lf 1035927981531652230) (lf 882780298453483528) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 133055269986450) (lf 1153060609606910172) (lf 117659824472116)) (node (node (lf 64325255864341) (lf 7453250299084138692628) (lf 64325255864341) (lf 64325255864341)) (lf 138553297944732) (lf 3260709) (lf 8855365002464456196160))))) (node (node (node (node (node (lf 90117) (lf 8855365006862502707272) (lf 90117) (lf 90117)) (node (lf 93091568025198314593337364) (lf 828743699323617300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827023) (lf 3162411)) (node (node (lf 9731956875) (lf 105014501015590) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311901) (lf 93463186473002) (lf 68723839311901) (lf 68723839311901)) (lf 13429788191944845590604) (lf 3449251)) (node (node (lf 12550643867) (lf 1062972120760156228) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173398212746) (lf 129756868476988) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8121147447) (lf 9298077833243826683932)) (node (node (lf 102816082649227) (lf 1098953083654291464) (lf 102816082649227) (lf 102816082649227)) (lf 6241804309) (lf 2105595) (lf 105565330604086))) (node (node (node (lf 106501) (lf 1004384089891045384) (lf 106501) (lf 106501)) (node (lf 100617327796375) (lf 1062930883168141332) (lf 100617327796375) (lf 100617327796375)) (lf 7315726437) (lf 3506497)) (node (node (lf 3422724115) (lf 860288695306485802) (lf 3422724115) (lf 3422724115)) (node (lf 1153027620231119008) (lf 9002839868166017318962) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7449731119) (lf 105562780467216)) (node (node (lf 121506840682645) (lf 122610043732050) (lf 121506840682645) (lf 121506840682645)) (node (lf 6241755149) (lf 118760409989188) (lf 6241755149) (lf 6241755149)) (lf 136905775325369) (lf 2031736)) (node (node (lf 16040452263) (lf 828755793682972684) (lf 16040452263) (lf 16040452263)) (lf 999917878962176150) (lf 1056893) (lf 138551351017536))) (node (node (node (lf 11208351879) (lf 14965768204) (lf 11208351879) (lf 11208351879)) (node (lf 8120639541) (lf 9003001981259928535060) (lf 8120639541) (lf 8120639541)) (lf 7047274535) (lf 3293515)) (node (node (lf 237589) (lf 1062972119552196658) (lf 237589) (lf 237589)) (node (lf 4899528713) (lf 8117450199120411656248) (lf 4899528713) (lf 4899528713)) (lf 140753663541484) (lf 7527172381168909221904)) (node (node (lf 1564827) (lf 828737101985054728) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 1062968273408983122) (lf 1695823) (lf 1695823)) (lf 16980599019) (lf 112162668904506)) (node (node (lf 32439284424723) (lf 120952453562380) (lf 32439284424723) (lf 32439284424723)) (lf 138003542139083) (lf 3195139) (lf 138553095848026))) (node (node (node (lf 5033517067) (lf 1004403881905946644) (lf 5033517067) (lf 5033517067)) (node (lf 138001260109995) (lf 990883183661121574) (lf 138001260109995) (lf 138001260109995)) (lf 7181262891) (lf 3162467)) (node (node (lf 12282159251) (lf 122609640030268) (lf 12282159251) (lf 12282159251)) (node (lf 58829174300683) (lf 1062968271664152632) (lf 58829174300683) (lf 58829174300683)) (lf 8389599349) (lf 138548935098396)) (node (node (lf 1368103) (lf 7231952413996934955016) (lf 1368103) (lf 1368103)) (lf 925769) (lf 114852675792889672121417788) (lf 131955220676686)) (node (node (lf 31339638579221) (lf 120960775323660) (lf 31339638579221) (lf 31339638579221)) (lf 6241869853) (lf 3293453) (lf 9150449851752004452406)))) (node (node (node (node (lf 1106053) (lf 8043708269816829296716) (lf 1106053) (lf 1106053)) (node (lf 134702591025301) (lf 7748461254658811691028) (lf 134702591025301) (lf 134702591025301)) (lf 876647) (lf 3440943)) (node (node (lf 11745222795) (lf 122606687141926) (lf 11745222795) (lf 11745222795)) (node (lf 516151) (lf 909820588183830570) (lf 516151) (lf 516151)) (lf 139104127639757) (lf 3391869)) (node (node (lf 12550627467) (lf 122609640030278) (lf 12550627467) (lf 12550627467)) (node (lf 7315497035) (lf 118760409710660) (lf 7315497035) (lf 7315497035)) (lf 16712130791) (lf 9298140883638609985564)) (node (node (lf 102266259726474) (lf 990866691792273416) (lf 102266259726474) (lf 102266259726474)) (lf 7852499013) (lf 2105535) (lf 105565599039546))) (node (node (node (lf 10000343173) (lf 1004413776705437704) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 8117450179329202356244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852630117) (lf 3195205)) (node (node (lf 10403094675) (lf 122606955577386) (lf 10403094675) (lf 10403094675)) (node (lf 112713432342661) (lf 9003001997752602951730) (lf 112713432342661) (lf 112713432342661)) (lf 16175194287) (lf 131951059927056)) (node (node (lf 120957017759898) (lf 1099000918718709842) (lf 120957017759898) (lf 120957017759898)) (node (lf 59928551661581) (lf 8707854102468317904964) (lf 59928551661581) (lf 59928551661581)) (lf 141303956054201) (lf 109963242962996)) (node (node (lf 16174669969) (lf 101159096745996) (lf 16174669969) (lf 16174669969)) (lf 136354006221000) (lf 1056881) (lf 138551887888456))) (node (node (node (lf 110510650499207) (lf 122609103093772) (lf 110510650499207) (lf 110510650499207)) (node (lf 136902151184567) (lf 7453250308979743342630) (lf 136902151184567) (lf 136902151184567)) (lf 135255904018598) (lf 3424597)) (node (node (lf 99516339626131) (lf 1004410481391730744) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729259970569) (lf 118759604404280) (lf 57729259970569) (lf 57729259970569)) (lf 7718199347) (lf 7600977371862391160848)) (node (node (lf 1564815) (lf 74773770108936) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 120960775422044) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315707) (lf 112163071557696)) (node (node (lf 102816619602099) (lf 118760409694220) (lf 102816619602099) (lf 102816619602099)) (lf 120410684874907) (lf 3285391) (lf 7084369478396991160372))) (node (node (node (lf 13624369291) (lf 122605479182356) (lf 13624369291) (lf 13624369291)) (node (lf 1126004372998078634) (lf 9002893904764476096550) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906726059) (lf 3178857)) (node (node (lf 14429905047) (lf 129757338239036) (lf 14429905047) (lf 14429905047)) (node (lf 120410416455883) (lf 1098979471933636664) (lf 120410416455883) (lf 120410416455883)) (lf 139104933028083) (lf 109961632350236)) (node (node (lf 1324114369164140550) (lf 9002839845076273135624) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 12396716463577138528272) (lf 141304224719085) (lf 100067235512366)) (node (node (lf 64325524299827) (lf 1062970465587003404) (lf 64325524299827) (lf 64325524299827)) (lf 8389369885) (lf 3391773) (lf 9298077849736501100602)))) (node (node (node (node (lf 1204359) (lf 9298140910026889052236) (lf 1204359) (lf 1204359)) (node (lf 134152768102548) (lf 9002839851673342902292) (lf 134152768102548) (lf 134152768102548)) (lf 1892581) (lf 3277107)) (node (node (lf 13892968591) (lf 990896932522786854) (lf 13892968591) (lf 13892968591)) (node (lf 1564855) (lf 909820590197129258) (lf 1564855) (lf 1564855)) (lf 139104127590605) (lf 3383707)) (node (node (lf 1286173) (lf 129757338239046) (lf 1286173) (lf 1286173)) (node (lf 42336231399437) (lf 8117477227315245695044) (lf 42336231399437) (lf 42336231399437)) (lf 16577880247) (lf 1523770)) (node (node (lf 1053944579064422538) (lf 882786895388639244) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1531287651155066948) (lf 2056383) (lf 138550948364346))) (node (node (node (lf 2617319431) (lf 122604674154504) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 8117477200926966628372) (lf 1515577) (lf 1515577)) (lf 958565) (lf 3162439)) (node (node (lf 14161207443) (lf 1099000916034355242) (lf 14161207443) (lf 14161207443)) (node (lf 125357748953220) (lf 118759604322360) (lf 125357748953220) (lf 125357748953220)) (lf 16040911023) (lf 112159850332176)) (node (node (lf 1288063580033433614) (lf 134155385634932) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 130306960629963) (lf 14496366662) (lf 130306960629963) (lf 130306960629963)) (lf 1121531563521802424) (lf 131953475846196)) (node (node (lf 16107552912) (lf 118759604289548) (lf 16107552912) (lf 16107552912)) (lf 136354006221000) (lf 17249050865) (lf 131955086458956))) (node (node (node (lf 109960357789828) (lf 122610311200780) (lf 109960357789828) (lf 109960357789828)) (node (lf 136352328261814) (lf 828753595599355942) (lf 136352328261814) (lf 136352328261814)) (lf 13282160193960349040712) (lf 3391835)) (node (node (lf 98966516703378) (lf 122610043519032) (lf 98966516703378) (lf 98966516703378)) (node (lf 13490487432) (lf 972888582535069752) (lf 13490487432) (lf 13490487432)) (lf 16443662515) (lf 8855364976076177129488)) (node (node (lf 12953329821) (lf 7231790284410349322248) (lf 12953329821) (lf 12953329821)) (lf 7583948877) (lf 9298289549712696230074) (lf 138551351017536)) (node (node (lf 133603213615283) (lf 6979895308) (lf 133603213615283) (lf 133603213615283)) (lf 8191345281055680184474) (lf 3350935) (lf 7600959377255090946100))) (node (node (node (lf 9887580933094851559428) (lf 1004423673115541524) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35738222026805) (lf 6789203553321033809962) (lf 35738222026805) (lf 35738222026805)) (lf 16846250155) (lf 3178861)) (node (node (lf 153935386165268) (lf 1004413780731969604) (lf 153935386165268) (lf 153935386165268)) (node (lf 129206375243915) (lf 990899676335603772) (lf 129206375243915) (lf 129206375243915)) (lf 139104933028021) (lf 138548935098396)) (node (node (lf 126456052433063) (lf 990866690986704904) (lf 126456052433063) (lf 126456052433063)) (lf 63228026216531) (lf 9445872513900345131228) (lf 105565196386356)) (node (node (lf 4094107701) (lf 9002758786880050085908) (lf 4094107701) (lf 4094107701)) (lf 139103053652125) (lf 3178789) (lf 7600977398250670227520)))) (node (node (node (node (lf 1409359877) (lf 9298140911126400680014) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957911) (lf 945837291111677972) (lf 101717107957911) (lf 101717107957911)) (lf 1990887) (lf 3440955)) (node (node (lf 9731956873) (lf 1098983323579875366) (lf 9731956873) (lf 9731956873)) (node (lf 1441222253865320508) (lf 7231952437086679138354) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1135039063399416012) (lf 8043483056850111528976)) (node (node (lf 51131384569869) (lf 1004423676739420234) (lf 51131384569869) (lf 51131384569869)) (node (lf 6241755205) (lf 8117513256112264724548) (lf 6241755205) (lf 6241755205)) (lf 2039929) (lf 1687630)) (node (node (lf 11745452199) (lf 828753594659684364) (lf 11745452199) (lf 11745452199)) (lf 135804250415315) (lf 1958111) (lf 117660629778496))) (node (node (node (lf 4765048839) (lf 122605478772748) (lf 4765048839) (lf 4765048839)) (node (lf 4362543159) (lf 9002956945263654748180) (lf 4362543159) (lf 4362543159)) (lf 16443547845) (lf 3342663)) (node (node (lf 1220629) (lf 882810542271004722) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 882806686732550200) (lf 1646665) (lf 1646665)) (lf 7584194665) (lf 7527082309176361648144)) (node (node (lf 1564833) (lf 129757338239080) (lf 1564833) (lf 1564833)) (node (lf 129756131049668) (lf 1062968272872112202) (lf 129756131049668) (lf 129756131049668)) (lf 8389615707) (lf 112162400469046)) (node (node (lf 1466419) (lf 1098979471933243404) (lf 1466419) (lf 1466419)) (lf 12765696388745191374874) (lf 17248952513) (lf 131955220676686))) (node (node (node (lf 1006739467) (lf 134155384815628) (lf 1006739467) (lf 1006739467)) (node (lf 33539064422427) (lf 828753597881057318) (lf 33539064422427) (lf 33539064422427)) (lf 7449976939) (lf 3440993)) (node (node (lf 1237015) (lf 107764957872188) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 8117513249515194957880) (lf 1663051) (lf 1663051)) (lf 16846315699) (lf 105563585773596)) (node (node (lf 19596607540) (lf 6789149491433807593480) (lf 19596607540) (lf 19596607540)) (lf 7583948817) (lf 68726792364093) (lf 113263388508236)) (node (node (lf 1089973376486105234) (lf 990902974870536204) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1810525) (lf 3326217) (lf 8855355988668131672116))) (node (node (node (lf 9887797112474035109892) (lf 860280998456541222) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 68723570860085) (lf 7453313361573549899818) (lf 68723570860085) (lf 68723570860085)) (lf 68727060930637) (lf 3285391)) (node (node (lf 6107144219) (lf 1004423676336767044) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173398221003) (lf 6979895356) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9298276040563618513076) (lf 8855301932278463594524)) (node (node (lf 1400875) (lf 8117450172732132589576) (lf 1400875) (lf 1400875)) (lf 133055538421906) (lf 1139548161054703836) (lf 119858847760436)) (node (node (lf 4094074901) (lf 765693307493105684) (lf 4094074901) (lf 4094074901)) (lf 1135028616763637916) (lf 3309861) (lf 9298239982621621616704))))) (node (node (node (node (node (lf 155653) (lf 9150512912042392404040) (lf 155653) (lf 155653)) (node (lf 101716973740181) (lf 7231952420594004721684) (lf 101716973740181) (lf 101716973740181)) (lf 23623368796) (lf 3244331)) (node (node (lf 9731956871) (lf 882810541465698342) (lf 9731956871) (lf 9731956871)) (node (lf 68723570810909) (lf 909820588183748650) (lf 68723570810909) (lf 68723570810909)) (lf 13429788193594314358860) (lf 3506553)) (node (node (lf 14698127515) (lf 1098986074036666436) (lf 14698127515) (lf 14698127515)) (node (lf 1679437) (lf 120953259130940) (lf 1679437) (lf 1679437)) (lf 7986798647) (lf 8043708243428550230044)) (node (node (lf 129205167055019) (lf 909801898499457032) (lf 129205167055019) (lf 129205167055019)) (lf 7852417093) (lf 2105591) (lf 112162400469046))) (node (node (node (lf 4630618117) (lf 860278797419986952) (lf 4630618117) (lf 4630618117)) (node (lf 135801968418983) (lf 1098959680723976212) (lf 135801968418983) (lf 135801968418983)) (lf 7852597349) (lf 3522881)) (node (node (lf 5570207763) (lf 122606955495466) (lf 5570207763) (lf 5570207763)) (node (lf 1613893) (lf 990889780730888242) (lf 1613893) (lf 1613893)) (lf 16175194347) (lf 109960827043856)) (node (node (lf 87971467575444) (lf 1004423677276291154) (lf 87971467575444) (lf 87971467575444)) (node (lf 7315496973) (lf 1062968272469459012) (lf 7315496973) (lf 7315496973)) (lf 141303956283609) (lf 2064508)) (node (node (lf 8781505959233624260750) (lf 909820588183601164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1108007568621101206) (lf 8658067521) (lf 112163608428616))) (node (node (node (lf 11208417415) (lf 107764957872140) (lf 11208417415) (lf 11208417415)) (node (lf 8120705081) (lf 1062930883168501780) (lf 8120705081) (lf 8120705081)) (lf 6912794663) (lf 3342667)) (node (node (lf 172037) (lf 1099000916571226162) (lf 172037) (lf 172037)) (node (lf 57729259986953) (lf 882806689014251576) (lf 57729259986953) (lf 57729259986953)) (lf 1990771) (lf 7600959357463881646096)) (node (node (lf 1826971) (lf 74770817318920) (lf 1826971) (lf 1826971)) (node (lf 5302214727) (lf 1098997070428012626) (lf 5302214727) (lf 5302214727)) (lf 16980599003) (lf 113262180548666)) (node (node (lf 63225878470707) (lf 6979813388) (lf 63225878470707) (lf 63225878470707)) (lf 121510733373595) (lf 3219847) (lf 136355548954736))) (node (node (node (lf 11476787339) (lf 122605479100436) (lf 11476787339) (lf 11476787339)) (node (lf 138001260109979) (lf 1062940778772791334) (lf 138001260109979) (lf 138001260109979)) (lf 16040960235) (lf 3260771)) (node (node (lf 14429642899) (lf 14967046204) (lf 14429642899) (lf 14429642899)) (node (lf 12175256455500821782538) (lf 1098997068683182136) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 8121131061) (lf 98966515908636)) (node (node (lf 30239724199943) (lf 828737102924939272) (lf 30239724199943) (lf 30239724199943)) (lf 598033) (lf 139105067245805) (lf 136355548954736)) (node (node (lf 64325255864371) (lf 14496366604) (lf 64325255864371) (lf 64325255864371)) (lf 761933) (lf 3326221) (lf 7896107283534492270646)))) (node (node (node (node (lf 1138821) (lf 8855365009061525962828) (lf 1138821) (lf 1138821)) (node (lf 101167217918100) (lf 972878684514353172) (lf 101167217918100) (lf 101167217918100)) (lf 942183) (lf 3506479)) (node (node (lf 13892706443) (lf 909832139229970470) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 990885382684459050) (lf 516143) (lf 516143)) (lf 139104396091621) (lf 3416479)) (node (node (lf 14698111115) (lf 14967046214) (lf 14698111115) (lf 14698111115)) (node (lf 5167996941) (lf 107759119417412) (lf 5167996941) (lf 5167996941)) (lf 16712130775) (lf 1425454)) (node (node (lf 128655344124075) (lf 1062924286098735112) (lf 128655344124075) (lf 128655344124075)) (lf 6241689621) (lf 2056439) (lf 112162668904506))) (node (node (node (lf 13221568645) (lf 1004418174752014344) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 882786897804951572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 3227973)) (node (node (lf 12013707411) (lf 122610043404330) (lf 12013707411) (lf 12013707411)) (node (lf 125358017413317) (lf 882806686598266936) (lf 125358017413317) (lf 125358017413317)) (lf 16040943823) (lf 98965710602256)) (node (node (lf 120956816408724) (lf 122610312216668) (lf 120956816408724) (lf 120956816408724)) (node (lf 59929625468941) (lf 9003002007648207601732) (lf 59929625468941) (lf 59929625468941)) (lf 1153058410315284696) (lf 112162266251316)) (node (node (lf 16174817425) (lf 882806686598234124) (lf 16174817425) (lf 16174817425)) (lf 14564376776) (lf 8657969217) (lf 113263388508236))) (node (node (node (lf 110510650499205) (lf 115461539381260) (lf 110510650499205) (lf 110510650499205)) (node (lf 136902151184565) (lf 6789203551122010554406) (lf 136902151184565) (lf 136902151184565)) (lf 66528037642341) (lf 3408215)) (node (node (lf 99516339626117) (lf 122607895101496) (lf 99516339626117) (lf 99516339626117)) (node (lf 7047028745) (lf 990893079265853496) (lf 7047028745) (lf 7047028745)) (lf 16577896691) (lf 8855355968876922372112)) (node (node (lf 1826959) (lf 1062924286097981448) (lf 1826959) (lf 1826959)) (node (lf 130856783569038) (lf 129756868477032) (lf 130856783569038) (lf 130856783569038)) (lf 16846250203) (lf 113262583201856)) (node (node (lf 100617462112403) (lf 990899676335603724) (lf 100617462112403) (lf 100617462112403)) (lf 138003407855771) (lf 3293443) (lf 9150404814656219037748))) (node (node (node (lf 13624500363) (lf 1004413777510744084) (lf 13624500363) (lf 13624500363)) (node (lf 1126004372998078618) (lf 9002956955159259398182) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040943819) (lf 3211625)) (node (node (lf 963870385950048390) (lf 134155384815676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 113813212455051) (lf 107756837699644) (lf 113813212455051) (lf 113813212455051)) (lf 136905641320629) (lf 112160655638556)) (node (node (lf 127005875364007) (lf 882780298319200264) (lf 127005875364007) (lf 127005875364007)) (lf 1728595) (lf 141304224719069) (lf 105564793733166)) (node (node (lf 3557187605) (lf 129749620686860) (lf 3557187605) (lf 3557187605)) (lf 139103053766861) (lf 3522845) (lf 7527172407557188288576)))) (node (node (node (node (lf 1204363) (lf 9298239989218691383372) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 882786895388966932) (lf 1499191) (lf 1499191)) (lf 1925349) (lf 3309875)) (node (node (lf 7600842263877932630150) (lf 105014501376038) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564847) (lf 9002920928561263624234) (lf 1564847) (lf 1564847)) (lf 9298240007368016167116) (lf 3506559)) (node (node (lf 33537050976269) (lf 134155384815686) (lf 33537050976269) (lf 33537050976269)) (node (lf 59929625469003) (lf 909834883848290372) (lf 59929625469003) (lf 59929625469003)) (lf 16577781975) (lf 1572928)) (node (node (lf 1433647) (lf 945837291111350284) (lf 1433647) (lf 1433647)) (lf 1531287651155066900) (lf 2023663) (lf 109964048269376))) (node (node (node (lf 4764803079) (lf 1062972116733624328) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558581) (lf 972892978165727252) (lf 35737953558581) (lf 35737953558581)) (lf 827461) (lf 3211591)) (node (node (lf 12013756563) (lf 860288695843356722) (lf 12013756563) (lf 12013756563)) (node (lf 125358017388676) (lf 990893079265771576) (lf 125358017388676) (lf 125358017388676)) (lf 16040714415) (lf 113259361976336)) (node (node (lf 1319067) (lf 122610311299164) (lf 1319067) (lf 1319067)) (node (lf 130306960629957) (lf 134148204068934) (lf 130306960629957) (lf 130306960629957)) (lf 1153058410315055288) (lf 138550545711156)) (node (node (lf 131954281660560) (lf 990893079265738764) (lf 131954281660560) (lf 131954281660560)) (lf 16644776136) (lf 17249050817) (lf 136353133035596))) (node (node (node (lf 109960827576454) (lf 14966128652) (lf 109960827576454) (lf 109960827576454)) (node (lf 136352328261812) (lf 7453313359374526644262) (lf 136352328261812) (lf 136352328261812)) (lf 13282196222757368004680) (lf 3318163)) (node (node (lf 98966046916740) (lf 1004423675531460664) (lf 98966046916740) (lf 98966046916740)) (node (lf 118760746287240) (lf 909828286778523704) (lf 118760746287240) (lf 118760746287240)) (lf 16577880275) (lf 9298086833846011674640)) (node (node (lf 12953329809) (lf 8117233999950018412552) (lf 12953329809) (lf 12953329809)) (lf 647241) (lf 2072701) (lf 112163608428616)) (node (node (lf 837769598330101906) (lf 129749620408332) (lf 837769598330101906) (lf 837769598330101906)) (lf 9224371956933029675162) (lf 3178761) (lf 8855337974269622157364))) (node (node (node (lf 81000833945388945089052676) (lf 122605479460884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738222026781) (lf 828755793951522858) (lf 35738222026781) (lf 35738222026781)) (lf 15772246187) (lf 3244397)) (node (node (lf 153935386165256) (lf 945863686705791044) (lf 153935386165256) (lf 153935386165256)) (node (lf 120410416439435) (lf 107759119401020) (lf 120410416439435) (lf 120410416439435)) (lf 136905641205941) (lf 7084360458003596869660)) (node (node (lf 126455515504774) (lf 74773770502152) (lf 126455515504774) (lf 126455515504774)) (lf 133055538446547) (lf 1153060609606975724) (lf 112162266251316)) (node (node (lf 3825639445) (lf 6789167512429386874900) (lf 3825639445) (lf 3825639445)) (lf 138553297944780) (lf 3195173) (lf 8855355995265201438784)))) (node (node (node (node (lf 73733) (lf 9150666037728258162766) (lf 73733) (lf 73733)) (node (lf 135802102669491) (lf 118757188403220) (lf 135802102669491) (lf 135802102669491)) (lf 1990891) (lf 3350935)) (node (node (lf 10805715081) (lf 1099000915765919782) (lf 10805715081) (lf 10805715081)) (node (lf 1441222253865320504) (lf 7453313365971596410930) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1135037413930598604) (lf 1179664)) (node (node (lf 10478164998020038606868) (lf 122609103339594) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7315497029) (lf 945863680867319876) (lf 7315497029) (lf 7315497029)) (lf 13872528070710259515448) (lf 1753174)) (node (node (lf 11745452175) (lf 91263491948556) (lf 11745452175) (lf 11745452175)) (lf 119311441748119) (lf 1958079) (lf 119859653066816))) (node (node (node (lf 9597689991) (lf 105014500835340) (lf 9597689991) (lf 9597689991)) (node (lf 66524816023607) (lf 990910675210174484) (lf 66524816023607) (lf 66524816023607)) (lf 134156258156740) (lf 3162443)) (node (node (lf 172051) (lf 1004410480989077554) (lf 172051) (lf 172051)) (node (lf 4899528773) (lf 7453367412465659838520) (lf 4899528773) (lf 4899528773)) (lf 8657969257) (lf 7379562399781945344016)) (node (node (lf 1826977) (lf 134155384815720) (lf 1826977) (lf 1826977)) (node (lf 129757137707210) (lf 990902975675990090) (lf 129757137707210) (lf 129757137707210)) (lf 8389615675) (lf 113261912113206)) (node (node (lf 32439284441139) (lf 107756703416332) (lf 32439284441139) (lf 32439284441139)) (lf 121510733439179) (lf 1157563659344281792) (lf 138552290541646))) (node (node (node (lf 1812045835) (lf 860278798225293332) (lf 1812045835) (lf 1812045835)) (node (lf 94905178124558541550665754) (lf 9002839861568947552294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8255283307) (lf 3490145)) (node (node (lf 450583) (lf 122608700391484) (lf 450583) (lf 450583)) (node (lf 50033081294923) (lf 9002956965054864048184) (lf 50033081294923) (lf 50033081294923)) (lf 16309182643) (lf 113260167282716)) (node (node (lf 19596607492) (lf 7453250292487068925960) (lf 19596607492) (lf 19596607492)) (lf 630857) (lf 114852675792889672658419804) (lf 131955086458956)) (node (node (lf 1089973376620322962) (lf 1062960569982205964) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 761947) (lf 3178765) (lf 9298077846437966217268))) (node (node (node (lf 9887797112474236461060) (lf 860285396503117862) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 68723570860061) (lf 972878685990748202) (lf 68723570860061) (lf 68723570860061)) (lf 13429788193594314408036) (lf 3277173)) (node (node (lf 6107389979) (lf 107764958167108) (lf 6107389979) (lf 6107389979)) (node (lf 981897982156300426) (lf 118761349333052) (lf 981897982156300426) (lf 981897982156300426)) (lf 1117027414004498612) (lf 7600959364060951412764)) (node (node (lf 58827831894059) (lf 882780300735184904) (lf 58827831894059) (lf 58827831894059)) (lf 1089990970954113170) (lf 1153060609204256988) (lf 131953475846196)) (node (node (lf 7852236853) (lf 6789203541226405904404) (lf 7852236853) (lf 7852236853)) (lf 138553297830044) (lf 3326245) (lf 7600977402648716738632))))) (node (node (node (node (node (lf 90119) (lf 9298086864632337252424) (lf 90119) (lf 90119)) (node (lf 134702591025331) (lf 828743699994705940) (lf 134702591025331) (lf 134702591025331)) (lf 843877) (lf 3309867)) (node (node (lf 11745239183) (lf 1004410480183771174) (lf 11745239183) (lf 11745239183)) (node (lf 532543) (lf 7453367404769078444074) (lf 532543) (lf 532543)) (lf 139104396091627) (lf 3187075)) (node (node (lf 12550627475) (lf 1099000917779185732) (lf 12550627475) (lf 12550627475)) (node (lf 5167996997) (lf 1098999263142838332) (lf 5167996997) (lf 5167996997)) (lf 7986667575) (lf 8855364982673246896156)) (node (node (lf 129204361715851) (lf 9002920909869565952008) (lf 129204361715851) (lf 129204361715851)) (lf 5570600981) (lf 2105583) (lf 113261912113206))) (node (node (node (lf 172037) (lf 1004410478170505224) (lf 172037) (lf 172037)) (node (lf 135801968320663) (lf 7748515297854340235284) (lf 135801968320663) (lf 135801968320663)) (lf 7047258181) (lf 3547567)) (node (node (lf 5570453523) (lf 882810541734133802) (lf 5570453523) (lf 5570453523)) (node (lf 11953940561512800755716) (lf 1098976173398392882) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16175194343) (lf 112159850332176)) (node (node (lf 990879889489084564) (lf 122609640210514) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 59929625468997) (lf 1098997069488488516) (lf 59929625468997) (lf 59929625468997)) (lf 141303956283577) (lf 100067638165556)) (node (node (lf 12953444497) (lf 828760191729549324) (lf 12953444497) (lf 12953444497)) (lf 1108007568553951382) (lf 1056889) (lf 113263120072776))) (node (node (node (lf 1122313) (lf 122608700391436) (lf 1122313) (lf 1122313)) (node (lf 106115288719541) (lf 1098959680724336660) (lf 106115288719541) (lf 106115288719541)) (lf 16040911015) (lf 3211601)) (node (node (lf 434197) (lf 122607895019576) (lf 434197) (lf 434197)) (node (lf 7047028805) (lf 8707746009480191049784) (lf 7047028805) (lf 7047028805)) (lf 7852679251) (lf 8855337954478412857360)) (node (node (lf 1237135) (lf 882780298318807048) (lf 1237135) (lf 1237135)) (node (lf 130856783569098) (lf 9003002015344788996178) (lf 130856783569098) (lf 130856783569098)) (lf 16980598971) (lf 131953878499386)) (node (node (lf 11289920813158069854226) (lf 129749620326412) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 138003542139035) (lf 3227907) (lf 138554572243056))) (node (node (node (lf 13624270987) (lf 882810540257738772) (lf 13624270987) (lf 13624270987)) (node (lf 138001260044443) (lf 7748515307749944885286) (lf 138001260044443) (lf 138001260044443)) (lf 16846266603) (lf 3309923)) (node (node (lf 12282159239) (lf 122610311200828) (lf 12282159239) (lf 12282159239)) (node (lf 12175328513094859710474) (lf 9003002001051137835064) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 8389566517) (lf 102265050841116)) (node (node (lf 56628540203047) (lf 972878683709046792) (lf 56628540203047) (lf 56628540203047)) (lf 7583899665) (lf 139105067245789) (lf 138554572243056)) (node (node (lf 4094074931) (lf 129756868476940) (lf 4094074931) (lf 4094074931)) (lf 1024093) (lf 3424537) (lf 8855401025763917086774)))) (node (node (node (node (lf 1204357) (lf 8855401037858544992332) (lf 1204357) (lf 1204357)) (node (lf 134152768102578) (lf 828743702276407316) (lf 134152768102578) (lf 134152768102578)) (lf 942187) (lf 3162419)) (node (node (lf 11745222791) (lf 945860936248999974) (lf 11745222791) (lf 11745222791)) (node (lf 1581247) (lf 93465468256298) (lf 1581247) (lf 1581247)) (lf 132507057823949) (lf 3539325)) (node (node (lf 14698373275) (lf 122610311200838) (lf 14698373275) (lf 14698373275)) (node (lf 51132458688581) (lf 1098986069003124804) (lf 51132458688581) (lf 51132458688581)) (lf 16712130743) (lf 1474612)) (node (node (lf 128654538793098) (lf 828743699054886924) (lf 128654538793098) (lf 128654538793098)) (lf 7852498965) (lf 2056431) (lf 119859250413626))) (node (node (node (lf 13221666949) (lf 122610043125768) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 9002893894868871446548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 893029) (lf 3293509)) (node (node (lf 14161191059) (lf 1004423674591936554) (lf 14161191059) (lf 14161191059)) (node (lf 112163609419908) (lf 909828284765143096) (lf 112163609419908) (lf 112163609419908)) (lf 16040943791) (lf 105562780467216)) (node (node (lf 120957017759892) (lf 14967046248) (lf 120957017759892) (lf 120957017759892)) (node (lf 121509793849541) (lf 1098986069003403332) (lf 121509793849541) (lf 121509793849541)) (lf 1153058410315284664) (lf 113261777895476)) (node (node (lf 12886327440) (lf 101159767834636) (lf 12886327440) (lf 12886327440)) (lf 16644776150) (lf 1056833) (lf 117661435084876))) (node (node (node (lf 79174032212100) (lf 122609640030220) (lf 79174032212100) (lf 79174032212100)) (node (lf 105565532897460) (lf 828753594928267302) (lf 105565532897460) (lf 105565532897460)) (lf 66528037642313) (lf 3424599)) (node (node (lf 810733704834072708) (lf 1004418177973239864) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 119310502109321) (lf 101162049650744) (lf 119310502109321) (lf 119310502109321)) (lf 16846332147) (lf 7896134284241535614992)) (node (node (lf 8191210140627507527822) (lf 6789068426640514777096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1071978770998050958) (lf 16846250171) (lf 119859653066816)) (node (node (lf 133602945179827) (lf 1062957271447273484) (lf 133602945179827) (lf 133602945179827)) (lf 138003407790235) (lf 3318163) (lf 7527136372163099492404))) (node (node (node (lf 909820593553129611) (lf 1004418175557320724) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1126004372998013082) (lf 990910676418134054) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040943787) (lf 3309929)) (node (node (lf 3825377289) (lf 122608700407876) (lf 3825377289) (lf 3825377289)) (node (lf 129207314784459) (lf 945863679390810172) (lf 129207314784459) (lf 129207314784459)) (lf 139104664576181) (lf 119857237147676)) (node (node (lf 127005338427527) (lf 74771488800776) (lf 127005338427527) (lf 127005338427527)) (lf 6107619411) (lf 141304224653533) (lf 100067638165556)) (node (node (lf 7852171315) (lf 7231871355800711905300) (lf 7852171315) (lf 7852171315)) (lf 121510733389981) (lf 3359007) (lf 7600959383852160712768)))) (node (node (node (node (lf 80273610948740) (lf 9298276018015710412876) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339772796967) (lf 81368558567444) (lf 31339772796967) (lf 31339772796967)) (lf 1990885) (lf 3424565)) (node (node (lf 1187857) (lf 1062954526560845862) (lf 1187857) (lf 1187857)) (node (lf 1441187619047702584) (lf 990910676686569514) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1135039063399416036) (lf 7379400270195359711248)) (node (node (lf 51129237020685) (lf 1004418179181199434) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132458688525) (lf 8707773037675025088580) (lf 51132458688525) (lf 51132458688525)) (lf 16577781943) (lf 1638472)) (node (node (lf 11142328850567594852366) (lf 118757188075532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1761367) (lf 2023647) (lf 112163071557696))) (node (node (node (lf 4764852231) (lf 1099000913752653832) (lf 4764852231) (lf 4764852231)) (node (lf 3825655861) (lf 8117513229723985657876) (lf 3825655861) (lf 3825655861)) (lf 16443613413) (lf 3227975)) (node (node (lf 14161240211) (lf 1004403883919212594) (lf 14161240211) (lf 14161240211)) (node (lf 12027736546106405347334) (lf 101162049568824) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8855513644349823500462) (lf 131951059927056)) (node (node (lf 1319063) (lf 1062972122370768988) (lf 1319063) (lf 1319063)) (node (lf 1062970472097464516) (lf 990910678834053194) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1153058410180837560) (lf 102266795671606)) (node (node (lf 131954281660560) (lf 101162049536012) (lf 131954281660560) (lf 131954281660560)) (lf 1794139) (lf 17249018097) (lf 138552156323916))) (node (node (node (lf 109960827576452) (lf 129757338238988) (lf 109960827576452) (lf 109960827576452)) (node (lf 1531963) (lf 972878685722312742) (lf 1531963) (lf 1531963)) (lf 13282196226605860028488) (lf 3375457)) (node (node (lf 810733704834072708) (lf 122607895380024) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 14497161352) (lf 9002920936257845018680) (lf 14497161352) (lf 14497161352)) (lf 16577880243) (lf 1277980)) (node (node (lf 105563922071696) (lf 666607518621007880) (lf 105563922071696) (lf 105563922071696)) (lf 925775) (lf 68727329366109) (lf 113263120072776)) (node (node (lf 1089973376620331187) (lf 134148203790348) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 9224371956933029609626) (lf 3211529) (lf 7600977391653600460852))) (node (node (node (lf 9887797105876965343236) (lf 1062972117538930708) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723839311931) (lf 7231952432688632627242) (lf 68723839311931) (lf 68723839311931)) (lf 9224444023324234301610) (lf 3309933)) (node (node (lf 153935386148872) (lf 1004418178778546244) (lf 153935386148872) (lf 153935386148872)) (node (lf 129206509461643) (lf 1062957271447273532) (lf 129206509461643) (lf 129206509461643)) (lf 139104664461493) (lf 7527109337371195686940)) (node (node (lf 126456052375686) (lf 1062924286098374664) (lf 126456052375686) (lf 126456052375686)) (lf 119861130453138) (lf 1153060609606975708) (lf 113261777895476)) (node (node (lf 7852204085) (lf 765693304540315668) (lf 7852204085) (lf 7852204085)) (lf 121510666272924) (lf 3227941) (lf 9298077853035035983936)))) (node (node (node (node (lf 4630585349) (lf 122608700391487) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 990873288056471572) (lf 101717107859607) (lf 101717107859607)) (lf 133056612319460) (lf 3375425)) (node (node (lf 87970662170760) (lf 1004400584847409194) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953526433) (lf 972878686527619122) (lf 12953526433) (lf 12953526433)) (lf 1135039063399366860) (lf 98965710602256)) (node (node (lf 10478164998020038606860) (lf 1062972121162809418) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5167947789) (lf 9002956971651933814852) (lf 5167947789) (lf 5167947789)) (lf 136905775554777) (lf 1785946)) (node (node (lf 16040452267) (lf 91264163037196) (lf 16040452267) (lf 16040452267)) (lf 135804250415255) (lf 9445859000902036996286) (lf 131954281152576))) (node (node (node (lf 10134560903) (lf 122606686879756) (lf 10134560903) (lf 10134560903)) (node (lf 8120639543) (lf 1062968269248233492) (lf 8120639543) (lf 8120639543)) (lf 1892455) (lf 3195211)) (node (node (lf 29139004465171) (lf 122607492448306) (lf 29139004465171) (lf 29139004465171)) (node (lf 57729259987013) (lf 7748515317645549535288) (lf 57729259987013) (lf 57729259987013)) (lf 16175194349) (lf 7527136352371890192400)) (node (node (lf 1269911) (lf 1099008066416705644) (lf 1269911) (lf 1269911)) (node (lf 1062970472097464516) (lf 8707854105766852788298) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8255135803) (lf 131953610063926)) (node (node (lf 30240126951443) (lf 4698112012) (lf 30240126951443) (lf 30240126951443)) (lf 138003542139091) (lf 3162371) (lf 131955757547606))) (node (node (node (lf 2885787659) (lf 1004396185324437524) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550600218) (lf 91264163217446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315742795) (lf 3514795)) (node (node (lf 712727) (lf 14965850172) (lf 712727) (lf 712727)) (node (lf 58829174317131) (lf 990910677626093624) (lf 58829174317131) (lf 58829174317131)) (lf 9224480056519836713138) (lf 119857237147676)) (node (node (lf 160535408967684) (lf 765686710423339016) (lf 160535408967684) (lf 160535408967684)) (lf 925773) (lf 114852675792889672658419772) (lf 136353133035596)) (node (node (lf 1482805) (lf 1098989367538040844) (lf 1482805) (lf 1482805)) (lf 8389369947) (lf 3195149) (lf 8043708256622689763380))) (node (node (node (lf 3154255887) (lf 828753595129593894) (lf 3154255887) (lf 3154255887)) (node (lf 35738221977629) (lf 828755796904312874) (lf 35738221977629) (lf 35738221977629)) (lf 13429734148749317144652) (lf 3252619)) (node (node (lf 10537361555) (lf 122608700686404) (lf 10537361555) (lf 10537361555)) (node (lf 1053955576194228362) (lf 120960775323708) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1135041812513980596) (lf 8855337961075482624028)) (node (node (lf 1342130966160039946) (lf 118756383178760) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 6241804357) (lf 1007735) (lf 136351522422836)) (node (node (lf 64325524299797) (lf 801722101559345172) (lf 64325524299797) (lf 64325524299797)) (lf 1827035) (lf 3162407) (lf 8855355999663247949896))))))
set_option maxRecDepth 524288 in
private def p21078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ec0a5809e8bd71a342f5466b8a8619762a0841e8c7b15141f88578869f100c049834e8c07188c2ffc65f0cb9175e148854f094a167a2e7c3ff052215442cf412f89ba02e40ec412d825a04d409745c98852057a2e2c44500760ae22abc107002d14de0ae847d809217d4174c6890bad035e57080d712ce0074210853708722b8c0ae85f70b9219d41748ad317462b945d7845f097611f229bc0d712ce00745d18ae508422e4c06b896715820b2c00e82e915a610842fd85cf0c5e0a9c18989b28a6717cc335815f09ca1152207c5470b3d0ede29b85850a650ba617480d712ce2e8c5728421082a0edc560843915c6155c17f89b3068605742fa85c50c8e0b34192840e8aaf0c141978adf0aae12ec0ae84810b832eac2fb43b785d2035c4b38ba315ca0b2c1db862f0b9e17ec5d4440f813212ec1b543b788421054153830507160e145cb830085d3035c4b38ba315ca108400a82e915820b2c1db8b83141a19b456f43b781ae259c4d9801917410ba606b89671366006402c842108722b8c0ae85f70b9217840adc019064a026403b40d797462b9420b815b002a016406b840d081e132454f863d158210e457182e915a601b453e89b300462e542f985c10bfe180c0c08b9904ae295c0ee8215177a05aa174c15b0c7a2b0421c8ae317462b9406b84c715b2103c02c80150842105c1bd83b7061612ec1748b6d08fd18f65d18ae50c7a0e2c56f463d97462b940ad80150c7a19b4569463d860e056c5d18ae501ae131c56c840f00b20054210841717162e0c31485c10c7a0ba41db837a941b0ca44d940d79366035c5c28ae308720c7c560466d882e0e145c740d7970a2b8c4d9842117462b940ad843915822e2c5c1862f0b9e17ec31685c90bc219b402c8015001a01ec34281610226035c5064b8788c22e225c2c47902b62e8c21e8b85170d198e20886730d0e198a5c2c45f06162e125c3cba315ca2b4c4d98023170e295c5cc86030b8217cc5ca4b9982b62b4c0368a7d08c20164008841302fe06540ba4b8782b626cc011806d14fa1184210844302ba17cc319c5c10cc610420adcba315ca108420a863317662b0421c802d15c6005c0ad8a0d004e2edc5c38a5708862e942f985c10cc60e3c56f8b9908be10425c3cba315ca18cc5d98ac1005a005c5db8b8697332b4c1978b98976f131c2648ad901722a7a5c3c15b141a009c5d18ae50c662edc210815f0be617043318bb3158210e45718b8714fa1184208844115952e665cc8300970f18cc2098b8682b718cc5d18ae5176e2ecc560802d002e02842108415015a2a7c264815b0be6170430781c904ae2eec53e8193177e066c52b4bbf882a2e8c5728633176e2ecc560802d002e02b454f80a1099210840ad85f30b82183c0e48257177629f40c981950bfe110c0b48bbd80762b2a5ddcba315ca18cc5db8bb3158200b400b80ad153e1324050842108722b8c0ad85f30b82183c0e382150cc6104c2308411088605dc52b4bb9804605825dbc20103de283454f802b015a005a5d9cba315ca2ecc015839114192ece3198ba315ca2ecc00b4bb583fa05825d9c391141a0e140578ad89763118423f46338c662aca336c43900522b02319c63317462b94210802903fa2b0421c8ae30cda056a319c63317512ebe2ac8ab2975b18b45d5c67f0ce92ea65d18b9515c918ce0098031159618cc560843915c617cc2e086630c0617fc0208a5708822e8c5728421082e05ac10a8ba914fa118420884c9153e077412b818100be26ca319c5f30b8218cc2208ba315ca105c15f82b9072e0e141bc8ad897532b2c220804114ae17cc2e085ff006205a40ca8415031d19b65658421058217d42e2866d159611045d3c4bb08a52e96210815c974710ec5608029086e2b8c2108b9d17462e2c1534ba388762b040148ba188422e7e31785cf0bf605725cec32b13652e6e5c58ac097330e3c1c48b9795be0ef456c4b9588422e4e0b081fd15652e4628c80eb04592e3e56c8b8d877a0dea5c5c2c715c12e2625d847e970f066c0ba4b8588722b8c570842100b212ec5c2847f16da0b9a5c2c34515952e0e153802513652e0626d855103b51a16219820102c117be09984050bde1a4c32b46018c7a1a1c2ee40d98bd2197c34240d38a8a0f5202bc0d9001e034a02ac05700160152242c30b0c011206242840909012dfe5b780ce96fb11d403682fe96ef153c1354b6f815602a40a7457d96ee17fa1a7c4b5069d15ee2bd85830af92d8e1048b628c03000c5b7434b88060d2a2e9c5d30c0118e632a863896f71a1c31e4b798b8218ca5bbc6870cd52dd6343860281af077c06b463f8c6a18fa000c00116e7110415b4b71866a0ad2309c5c50cd9172e2e586128c6b171431a4b6f88be0b9a303c2e70c86181a5b6c63d0d0e19ca5b5c43b0569190e2e786428c231a1c2ff46058c2219fc302449f81ca03a400b449b893e105424d4b6981ce038c00b4b678a8a04141ea429b850e0a6a3f1c243048208dc3f1478f96ce09cc1ee878e96cf0f743ce4b6595820dfc56c4b63815a2d8626981d896bf04dc09f812a96bb0404082830096b704e40a0812a96b307f45734b5787160dfc56e4b5596ae2d540fb81e1154d2d5e0f98b5696ab2d545abc1fd03ce2a8a5aaca9903de2ae25a9c3690d852d461b086c6969f007401380231281) (ReplayFast.packedGroup 6 0x2cfa059c0b70166053a62ac12b175204040c84c0b8b56302a629c2910206053a628c0910d15313e081826e903b0f9c5e9480990120d5440e4c4d896a024c1a64c4b81da053a617cc2f054d3126235818e988f0d441b0835d0d8931160818bbc9887134c27e4c41806605aa61fc0e3045130f61f38560987702b40ea469181d60e922b0c4050d22158261cc2f1021a0f5a61bc109029d30d601282a7186701dc618c5e50c6130be22a8c2d8c2618aa615c12d16b604ac04f802b00963052614c0890d15309e5b780d4984b00ac3468016984700ac610c68d009d307e3488404983b00b41574c0b8186302c4a44c1b8922130a60cc02b01a9305e20a841d09f9305607f8101002d304e082812a9823134450d4c0f829e088c0d24c0d82062eba605cbef01ed302621d84fc980f16142c68578980b120c2f2867889af14442cf44a389ae167a0cbc4a3032d300e0a98ba897f7115433fc6130be919962a7826e8caf0a0c5fd411d84fa04722f5c58f04dd04be097826c8a0b11ac0c644a18bfa18c2144c2870bd203d212fcb69045d047e2a883d8823b14f407c828907d6168c32b86590c3217ac334825f04ba047408f85630ac219fc02f84610992028c038847f0ce62dd4307863302fe071c28284a10cc93006020817497ff10e41564bfd81be03d25fdc5a505352f8e08283d69733050404f4b6d97ea17042414b2785d60d3a50ec10f0aa20f5a4efc595074926562d6829a8ea312ac2614695899a13f22f4c5e90c45066625181988d2710142b186918cd21962346c03d007e053a2c0c1330b011a2e254834c8d1312a426146878b460fac2024685817213740ed467f8ac210ac2b145338cfe2872218c4310a651a0e14989de8cff0e344ca4537803a14da33eca29164d19ee2d384048cbf0a545f1465586322e62303c0630c0d189e4a287508c4b118c5b64299804e1a120cbc28d032d06661468198850f0a1c14c4297850e0a5a30ec6270c4904ce32f81328bd3197c2f440098c3a00222fec61d0bf9179630e85e48bb718742ed45cd8caa17322f1c6550bc5192e341864a8c2f1a0c30b464f8d06193a334c68d0d15194e34686528ccb1a4c33246198d261862333c67b0cf9192633f86488c8319fc32045e18cfe1782323c6890c8d16fe34385be8b031a542c046658d221602208c665082117c633484108ba3199c20841338be204ca004c5d1001117362e680088b8f171c00445c38b8600222dfc5bf00112fe61a08300976b10ac5da4bf7805e0ad212ec28904b9097e144825e81a70ffc0694be585222f925ddc28f17752ef61488bbc82df16bc14e408f811e05ba56cc4dd15b12fd62178bb896ef0a445bb4b6787e22d9a0d2c29503490f461ff83d08693100c1a4434788060d1a1a6c403069908ae149822a845f0a4c1174231852608c2138c29104e109ae148826a84d30a4413443a788020e9a1d2c401074908a61498228845b0a4c11643a188020e821d1c40107450a8e14782a287b30ffc1ec43d587fe0f521e9c3ff07a50f5e1ff83d697230a4c5c84bf3805e2daa5f8c0f317df196c2f3c6830bcd27ce1e0814e92b3040c092494d92b204544a649ef93de27ca5f6c19d17d701940c74b7188722dc25f4c487091a107a069c10d01a52f9e2a3854103b92c76047808b002d2c6e2d784048c130d7c3044b1994da0ebc5144a6797ba130a51ac2750cc128a651a8389070a28a251aca3507222c624f8c54507e215da4f7c9ef13e20e4453349ef87120e144f7466187d22f4a328c389163517b61c88389163914fe2d380fd0ca21a4c32b84048777169c1f489490cc2047431385ec81fb03f429f836f07752f962a3826a97c706141354be1805a0aca5efc40107552f7625384a5083d255632d86818d061a024a4c3e908092516122823f0e7125064a289490232046c4a0494992aa04544a4494592a2251408b897297b701045ebc02b009d2d1e0cd818c965b290c5968387168d29b626e8bd694d7100428a83a493e727cc536838714d52f6643c892b070e241a5ebc0b906f12f565df841e938327044c8838713792f4e2d784050c060a6a136c29104d92f4619782b48ea31d4411d8740979f02bc1bd4bcd977e2f0a5e5c02b01a22f26009804e978f10041d74bc583ba005c0c1810b04dd2f0e020817697830ffc2008374977f1124223859e943702bc1bc499586fe286c08d8994943b287408d8993059e265a50eca15059e28725dec54704d92eee2da82a2976f19bc2ecc6550bb1277e11780e700a5275e4eb834513bd2ece0a883f3175109be148826e975f0a442a3826e9753040c0954ba588ea01b40c847cd8f9a1f8a5d1c42708a92e8625984af083d1f8e02f8180862b1f8c18a89cd062227aa18ac7e3062a0c3c4e74315862a1f8e4ee89db064e27223e8c323063e0c3458947cd96ea17723e5c7e30fa21f2c12287cc8fa308ec11f87d0972f16342c185348c0f118c3038b9697330c5c1898b2a972f018c0c0462f8caa18ba5cac4190836154a5c9c5930b1e16340b68231028e06920b7c5930b1e05bc0d24b8f863a10b41534b8b885e118402f8bb902fe2e165ba85f2970719ac2d8859e96db018c0bf460f8d0e183a572c089013d2b6605c837c941b0ba4315429d850e0a7233ac01f054d19b6082810105f918261b483570d95052e34986088277)) (q (ReplayFast.packedGroup 6 0x3406007837699ff10041ff840305fa0bec00a841d06f933f61ff840319f701b423a830299f3134c0ed4cf7865e336267ac55507f133ce675892699e30ffc1fa431192760c4447f8cd9123a0c6442a4cd987fe100c17e82fb001a105415a431199b20c4448e4cef88020ffc56c4ced815a0352672c13d028a04aa0cbc081032d336666e8855065624ea337c66f10a12e8e10c824e8cdf19bc674883a8cdf339442a8ced005233642138401027a05141ff8057075e04ac28d857117460fd433783050c5e0a9a676cceb109e0e1442d4ceb88020ffc6704ce58052339442a4ce987220e1c42d884f19cf13445e04ce583be109c200815f0bea184c6648ba299c704941fb4ce1815e0dda66fc529075d33761ff840319b711a417d4cd9857e21225d1cba3109125562a8810f04dd1c1e1f384e30cf6255428e46ff8e0e1bfc37e4cd78b6e14d2207c5b3081d30b66168452973304d45cc4cd5807605a2448c06108be2242669c41d032133466318302999f16dc2968ccd8b2a130a331c6631711332e23584989993146c1d74cc788520572662c46905fd330e0c7841902e9330623a8300997f108c2428cbd8cfe05725c4c325171132ee030831900ed32e61da8cb30b6e167a65bc3f5020a0ff265ac10507b132ce1da850d075921ee22f84bb10f532c62f9815c9953018422f8ca8995f11041628035056d32b62a385749883110c6204cab88820b1422a4ba7859a2e9a654c31905cd329e10c81d8994b13dc2ba4ca380d601b41374b3f8a322cfa650c02902c1251e011801d128d327605381e7039232740b04c438412310a64fc4330992057c0e38c9d8c1e17ca2f8c43709fd059e09d8291052a059c0b285f10b7e116402c819299371dc43b982750dc93266234849c8f270a0c3c94c97877a0bf264ac0af01a1324e20a8c87883a13e242cc61102d105f60b3817d0c65213620b841d093920e66438293108a20e45b1884d070a216241cc839108a321c1c3884c836f0a5414781b6904b0b1c153463f85960a9a242c44109760b04229415b80922edc229400584b20012000c345090a18fc000413b82b61b1c09d8824992311042294c8f8c7e0b9a646c4d106f1322e0af84a1054d220e02f8061114e220c4784c7f8c72174263dc419093923f6214843511f9319e209841909312fee1488293113702b40ee489781b203ca44ac4370ae213e2394c7290e4d2236014888d02bd13ee20e84fa9127002c447c01301a922362fa8613174522261488293120a31fc45d488580be01da441c291052a220623a806d032521f600e81ef0b9121ee185847e90bb19fc229483d88c218ca2ecc00b0569156e2148bfb0b9104ce0408132884317342fd415b82b6217421088930bb22214017883d0ab60c8444b881588720ad22adc15b10ba1764442883d005e0ad40ad885d0bb2221441e8bf30842164c2ce858b0872225426188970ae612ec2ad8814907b21ec011883c90f70c142ec888505220a5443e8897066220f44468c8b11021164231818d10f5220603085f316f60b9c1a2888890fb0c1443e883c8ab710842ad889290fb31ec21784211126319c0ef8bf50bee2eac241855b8ab6220a412c295051e06ba2ecc42111260c6c440442198ce077c2108885086a00a40b085fb0c5e20942108885063e20f2210c15b10ba00bc5b888970bb2056c42e802f16e2225c4478895097631ec5f9889b10fa2fdc210847f0ce618cc2208888911f056c42e8c6703be0c144478885005e2dc41978897111a20f42178c7b00462fd403088918be617ec2fb8b7b0bc62eac173807706b611fa447c3051103319c0ef8435005205842fd862f104b0a9c15e888882b7220444d8391110a056c21c889718f6323444a85f7175610cc25d847f0bb30c9441e415b9102226c1c88885191a17ec2ec8891004e31ac41e882502b60ab415d8889006a0264024415b9102226c1c88885112231ac412838f112620f464685fb0bc60cbc19a888d112e01840ad488191222204149828f0a52094a440c0bb18ce22040778825112231c44428387111e321c1064c8d804e322e64584291129322e63381df02c1322613e878a9907134427c487d8992320c43e4c8785220a4c642c0b909ba0772158c02d0561320e1488293098a131c0ee80b9111d31ee2308c7b10f518160ac81818bc201da002c003000a060430281c899030a4414a850498ff134c0eb4c7d80be01ea63dc291052a116422f819300da223263cc25918ef11843f145e18bc217da63ac2c5088200d415c4ba3857e11045d14c73815e0352638c43b18d70b3c5f04c69805610ec16782b298cf31a443e8c6718d531a6149828f18d231ae149876f05260a3c1278c6b051e1ca44404c6f89a22f3a394c23b0e5131b6149828f049d31ae633887d05260a3c634c1e1049e2202633c2910526075c61d84d310ba080444d46c785260a54362c04102e1136e26d836906ae1b1226dc6c706b2200a251c4db0945158e29e856298cb05440954c63821e15441ea45618b461582630c083010a005a62fc0f90a7a097262ec5170461316e06f8501073120265b48017039a08b2402c80906c60d5c402470786c60d5438346ff86ae1bfa62ccc570f860f843794c5787be0fac3774b3f81d60e9a589c5010a391e2606e80df0f1103fe07f8124816f0c5432a8b130656) (q (ReplayFast.packedGroup 6 0x208e67e83ff08060bf417d8059082a01ec5fb832b1151202e0538cdd060a008c0628429104618c4412880a90470ffc053840308d20c0c00a8059001a33741828699004603142f285fd00f621d40ef8113019e235a405c3ff014e100c2348303002a01640068cdd06621a64062886911f6202c2f185fb10ea077c06a480b860a008c03d811b11b91b3e1ff83e10f8115661a28d028773108c48a81c990f60d143398b7b1951029e1dc86cf0392029c2ac831908be018401180c50846202c31fc3ff0bf617dc2f1863e901f00ac5e480d49017029c06284230da3008c0ae45598046031405384230ab2057406285fb0c5e1b44415880b11e631c448c480b88460cac41246d18bea184c4938423174d1566062892111c233ac48b84c7084615645da81fd0bf2199c274851b126918fe5d5807b0906044c67a4169888600cc0b44217884620ac43d86730cee2dec2f18ca906b232ea053c023018a029c3688630814f085c41a891f014e03142148cb11016018421485bf014203540178903062618fa10bc91f0056029c44780c5005601840278053012e0c3403b85e50c62085c48184271049085e1678930814f01846758929018a077c10b82051186008c43a80a70be617ec2df85e30062202c41a802b009e025c1868076901700d4489421783be33ac49480c50292165c46c880b041223ac11688c30852008c43a80a7099632742f985bf04b2183c01888b1038e085c4888898901716242cb852f178e24c2000c2c1000107261dc81c90d9d0b76235819083930b746838ceb018a0ffc2148023039215c41fa83f9060a044c4058631104a23cc45e88dd00c2079c03d85e110e9202e01186d18852202a0e4c023018a10a468381c9120e2e7c368480b8bfa05720e4c023018a10a416e8d0703921b4431885fd10ea07f40f788b88393008c062842905ba341c47988f7123a22f403080a7099607bc43a85f30c1e16fc31981c908b2118c12b88a9168e221c01d88ee8da31b4448b838512411b462c484010b2e0c4c36882a70a5a0aec1d646d186260a9c40786d085bb33bc16e80c490031c54377c5af053a180c58d46d191f224cc1c2892285bb10041ff871f0e3a0b741b7891685bb10a4011815d0bf6178c1ff871f08061c6c03082dd06b201da367c40310da21ac34dc3450e35170e09e814507fe338a1dcc69b0d9e21cc43683b90b8518d6220886a8b8721e4439838b10d10ee606288710b8621bc1dc863510d60ffc20182c1068a200231ac14d027a0ffc20182cf10d6208c04f8d088b87018420083ff17820ddc20b80a118d6208c4358019068a00d42e18635195d1b3e34d814d027a0ffc20186ef101633ac4978bb919160b3c04f86cf121620b41a2809907ba1b42367c69b0dde202c4978bb919160e043674c8b88020eb2367c14d027a0b3c48a809f0d9e20da5dccceb12660e04491493588020ebc48c492f99d6245c1c08920924f1104484480b8dde1a6c4058ceb124e0e2c49549278dde0dfc405cceb11e623dc18b83b91015247622088ee901723cc1ff840311de0ce41a2880a9223066c0b848e98256033a40cc02b1023010402946ef8d361bba407c40105760eca377c93919d6249448d86ef101e34141c288fa901f33ac49280c50b36162420083ff126e0c6426184bb10220dbc40746ef867a33ac492891b029a04f437788fb087224b4635809f11d11bbe15283388d37031434d86ef1032244447d83390626339c492840107fe1ec41b787ae922320640308317067224442138025058e0a9c31885e507d201ea488c31719ce04f40a283ff11ee0ee41f4812b0e01206e23584969033339c48b891b06fe23ca377cbf3067a1bbc48c892d19ce248c5f983ff08060ee4488890d068a0f9c1b4881b09222062488c06117e60c14486834500460b941f486450bca01d247fc34512191bbe47f86ef123523fe0a6813d18e2027c67386ef124a23a641886cf121d1bbe1ee813d028a0ffc1f4812b0ddd1a6e673814d027a05141ff887310da049c43783b911ae0dfc434887118e2208c04f80990d35235e439811b10c921d62148bb890ab134c056820903b520ce21a8ca08d330ccc66e40c5818a24ba188c13d028a0ffc5f98ce2818b031418888ff0876339c493814d027a31c446b8833122221d40178699126a2f4442a809f123a1b3e04c83450d9d1a661ed831111fe0314638883311d2339c493814d080204f40a283ff10aa04ac04f809902361a641b7869a91af0c4447f80c5080231c41d788330a5203bc46b431191d210d401480c5125e10041d7852911ae33cc0f98c8b02c217ec31782a7060a0c42645c43500520314673892706fe24d467983ff0ae20fd41828c8a9a0700ec22282b699e7100415d83ad125d24f65e084170569031667980c511fd24ee20082cf0759171e1ff8403068a0ee438240c5927a10041ff8d0d10ea03141c4838f017a249c497893517820ddc1d68d03082e003c167893b17a221544888833123a00d403083450b8e343e3208ca89a1b24f40a68401027a33ac4938381126a24bc1d682cf10aa027c488883301321b3c1a28cf712391b3e20083ff08061b3c1b786d099e733cc49e4d0b81be168c5f8840499e70e441c28cf310e931ee2098c7a9a1302641a286d09a0f0cd4682c43917ed340e20083ff07220e2447f892716e2) (ReplayFast.packedGroup 6 0xb8a1bec33505c70e0c41842df82f2028405382e110ae00a465f42bf86ae1b7214cc1f502bd02f610380bc84af07b40fd88b8817b16440a284d3043207640eb80130179085e05080a7107d072619a85c2838f0a645c28624817b05c40cd826e814302f405081c703f607d40e488cb0cee23e20e4cce7070e238a0e3c0a1017a071c10b81c911f1085e6738401070e248c66f8216838f0284673842902f210040e383871246332444641c78142339c0138429017a05e400d81490802165c44388f7070623ec47c867702be17d430982bf0a360eac12b82bb045a114c26984bb038d0afe2fa86130852006c160845484af010400d840107560aec22981770976106c0e3c895120502860138429017a05e400d840107fe100c12b8887120e08041c488f715b20ddc5e088bd01420054009841b098a107418188f305be209c5e1821502ea071c2e584110336118c4544257804e10a405e80bb02f2006c20083ff08060e4415f8bd9113a2b641bb8bc1118a028400a80130836131420e81ed0606248412b81c7042a05da16fc429006a057c2f98b790b7e18cc1718cae84af18542e5862f08220a9c10882de842f233c077882c8393100416983ac817b05e405e8417178210ec307843919ee085c1c48256817b05e405e8c6b005a0df45b88cf70391095e490885b077224fa0e4c429123221440e48930842f10a44278917039224a205ec0bb02f210041ff825719ee2d3c10b8ce706ee003c15a8b71060a02f405d8b4f104220ac41b88350852224414c421781762d3c67b8457105a20841c4883706220cd410b883488af02ec5a78cf7017b00d416284290036031c05e815f0be617d42df861308aa146c5e3891900c2214212bc37d08ae183c12b8383105a03bc33b88ce8c6b0cc466c425786fa183c33b82568c1f183c49c83891249183e1c783831255115e20083ff08062b6467383771782005420e83030c1e0e3c41b88c5124210a400e81ed068a115c0af460f927220c448d88c1068a21f422bccaf081b18e42fd437d86fa339c496838f12650df649683831245095e46a80ef106105e622b825710520074214817912160e241c38383122a23bc487831119ee0c1419a88491212244c0ae806108be18fa0bcc37d08020ffc56c8ce706ee2f0445f8915001e004c20d81ef071e327c1c8890f042a23bc445817916e221240ca819b12262e2c455437d814a028c1be890b09ba22fa12bc84904ae029c673890b070e23bc48686770fbd0df620083ff014202941be890a84af115c4458915072223bc12b890c83830d543b1401b803611040e0891503fa237a0e0c441121a19dc22088cd003611040f988de80371104221890d0382247444582571052006c22b4257859e00b4408401b8882110c31a8915087e222c12b8407081a10041ff801b02be17cc30787c10712242c3f183768c6b1104486867704ad070622081c107220e1c31a89148fc7004c0bb47c1842a086445f80a3038d0706220890d04ae0704675867712160e1448a463599ce242a22bc0a71091095e12b84411219095e22088cd08ae20a407782570381115e22b8cef0882242c12b87c10c691f7e16785890b2e31c42978bde8f8311041c38389123a31c448a44578882233412b86350292165c116845701de20a222bc4430882222c21f8bc284af110405d84010f822f1c1d6851b05c2095c22b8029003a2474634882888af0aec203815f0bea184c25d84568f83162420085970a5e0eba367c6110ba917060e080a70b82214a33bc529178d19be33781e103e622e2337c8c703ce22da2e3c5db0c750b860e08ceb014e213c17081c1014e04f40a285c11092211c4298bf30662212c09583e90b8d0b86053866e85bf0ffc20182e105be1f7a331cb790b8917063378d07108d14de211883c86e717a414341c1814e20ea089c015001a0342053c0a7018a202c2e0811310ee095c0e08ceb1251095e220891283830ffc201842906e6095c22c82fb060a0704011815d0bf617d42f18613110a0da42294373804610a4658425796ea18cc3f184cb098e095c4618855127d070616089128227170440580c5085211840898635038221bc062859b0b12130c1b94483806614da0e0c1130b82029c40580c50b361624200813d028a0ffc56c8cff10c20c140e08869065e21cc09384bb09861b3c37841c18c6a008c21481c1054e0afc43541c188c218a43188b750c6617f463b81c117e90dce20083ff0976198c3df83730f81044e2e080a710460ffc20182fd002a0034062832508c210a408985f717562e22089c461004610a409e814517ea077c08984830aaa33c447441138cee178c63e8113019d208e2e084610046031421483051046044c4124823860a17042308023018a10a4411882598fa179433c8b889047029c40585c11046118401180c5085216442c483ff104a15e4473885f07c21f0a412c305065e23745c48bad1049217e1ff8c56904703142cd85890986208c25d86f0904711842148b890ce619e45ba85fd18ee09e45fa45c1814e33f440580c50b3616442c4814510be22c4411886d04de229426184bb0de21e4413e8279090217045fa486d87fe0c1419683f7115d208e0898023085233f42c8813d028a04ac13788a5104617ec5fa8bb503ce22cc42a889e904733f42f1862f10460c1419788251151)))) (q (q (ReplayFast.packedGroup 6 0x11f62c385950a61057e00e847d02bd267e01a8033133d301626e80b88c0b017c30249f3886a238a4afc46100be301403b494b8846171c20388e317ea21dc54544078906267a174c2e90572257c4f9894a85d32a3c4f989d2857300d402485d505d22de42fa82b9080e057a67fc58f0b0e15d446c831499eb13dc21e47f58b1e161c2bc47ed8fea0d7c1b187ec99e7052c0cb4b8b81962e2a678c2c705822aea671c2750f1927ce21788e28f2316742cd80eb13e62cfa1bbc59d0b3602cc1bb46f18f221bc2474c59d0b3623a251bca37070a28aa3f8c7f90fdf1fbc3f847f986c61fe266ac42911c516b62d6829c921310d44844cc986ae1ff2658c0ad01a11fbe1ab87ee8c2b0fcc5cc8c648187030c30a47f58fea0d743f84caf8aee082c0964ca58b0e1654650c4f30a5d14c627985308f2309d43c84bd997ca2f645de4c9f826e051c04f465598d2077230bc1dd04210c562778ba08407185c10140b7862a02dc32a832d06522c5a589c3590fdd05ae01d816a81b3037c06c8b1294d729ac20f4c9d89de0842334ca0303da2a622aec6690ab931f66348016817302e41bd46c3988e1bd43614c2b839630ac13646d586aa1b5263bc1cf09bd158e1f58562914b040c452826c98eb13bc0e7820e98d316742cd80b112391fae1da80d68def1fac38182770ded1fae49782750fd5317e21c82d298af02241a44989803a11f40ac497f93120b34160897e931326241618b328fcf140428187e6987b00540ed4aa3882630f20f4c1e9154507c655c8a0303e22a623f2c0df01ba1f9261ec415096d0e6623682fe86a30e6435483510d4d30de237818e985b01a40a74c2b827e08b25e6c4a5031a063c0348bcc912f08fc44b45ef87c203ec2f74c1f88de063244bc5a10186138c44b4337859e0cda1ddc0c307752fde606871297e30d9435a4be392aa0fda4c6c3e713192f7e20d841d096d225e06e8503112d1dc6120877e8dcf1b9c37282750ee11b9e13f82730dcd039e116822b01ce05d243dc26b10f609b25ecc10b031d2f362c7826d03a62f725e0c5a701ba2b625dcc7e306752ede5f78404976b119424b4ba78206072c1364b9f8b1e161c2ba4b9d854a0b525c5c59d0b3604840668c61029d2e2623284988b9712c42e54b8583a609b23e3c6f105061f1a5b3c59d0b362dbc0684b35850a1ba258dcae3173a2b02587c4dd083d2b660618bf1129128f62278720925b04141bd481787da0f5a35ac6b506aa1ac23eec3a5125a0e821ecc37907b1139640b84e50fb90a2606f8288941b139c3bf4563983e158a4c6c2810c0521b6436835d06aa1eb24c2c24504861dca31fc63f165e0b04587486d8f4e0d443d2457f8e0e138c2bf886c93030fcc2bc497d87e22f8a44bc8970a3925e60e58b90928f03ac118439986c220ea070c0e1073124fe06180c70dc924f6125852e8b8f00d463a85c7009124d62d183e7080924be1f582830c0524b6072837a8d5b005408086ac9257072c5de492787ae0f440848378924317a407948ab806a22ac648491f96de03b21b9c0c104fe0dcc07b491d816a053a06cc0d901e924564c689850632252a489c10f020e0dea430c01d10c20b1401a847c922303ac117485990b217ca484c02911cd23ae2228cd491d302cc1bd48e7973e20f2471c02311c6221203cc02300f2238e2f0815c91c30d443ae48df804e057246cc58f0b0e329246bc33f0e3123562d48288919f1aac1ab86a88ae70fb42b947f986aa1fe2369c033113d15f622181690afa114a366c6d306a21b32466c5d5009123160c788c3801a004402948bf8a5210f245cc041007e08c2459c2410e2922c6121870e915f1c4411f87228c072c6c301829691572edc024407d8a520ed203cc07d000601e2452c2050249227e00f889e8f770d643dd489f8092283433a479986ae1e6244ec7150e4a09dc389489984ee1e5a3e4c4e709ca1f22448c0b103b1223e00f82cb006605a4367c6cf009122360a88124911730b415348878e4a1b5c141871490fb00440c7487b80d2063a43cc4cb193921de185889090e3008c65f47078b421c1a437c423171121b62d18c3c90d71b1c5e64299804e0a62207c291081d21a61058c6c890b108c242428d884621ea099c28d026520f621a883c90c30074663485f8052251a424c27d18bd197e2a7865e907f0ffc5b3483d80520a9a41dc3590eb520c624f83a490530f7458d482582a230aa411c2ed011a0d22348c5190d211f7e269820709f9136e3ef84da901704141ea47e388da0c0a3efc36506c60d5436947c187de0dea37ac35d06ca0d5436546dd86ca0d8c1ae86cc8d5b0354093463382a202140a746258c661ab431282c112f91ab63568633859218ca356c62512f118fe15e82c7166918e635683590eed18ce16682c31619189616382bd130118561f48a3c8c1f030c06386f4840706f410145cb895a107a22bc4d309f110462d8852c87730ffc61b43ab82a60a8a171c30b068a203216fc40107fe340449e40bd817a02840538850842f0d5c3d340bd85be0b8c05e890301420b8205ec2df05c602f40538846817b0b7c171842902f2121433885fd042e009c14c85c9119607b405e88bc85c7028405382e110ae0b8c2118179090a19c42fe801d02b90b8e63882e306fb029c41042e399ce31c44168179004e32fc41a837d0622) (ReplayFast.packedGroup 6 0x12d45cd8d168a6713dc0418a8289ef13dc0418d391a3633fa174c2e90a65198e3148a790cc6292232ac655063a0c944d64655958e0c7c4dc43139642278c1898b3689ef12fc0418ca50caa020c27b84ef1a7234aa32ac58f0b0e19543fc85768ddb1654313822b039e2e8236fc9b314fa181601186048cab01f40418d390b1e161c2ca809b013a111c367820f0aee084c1d787ef12220fcc6068655082e2e22298c00f0026014a041c0831a3612fc041c0830dbe13dc29840838dbe13dc376807d17c2020c3fa88c310da0fb45dc46ed81061fd403e804d06da1bb462b86df09ee2f42376c08319ea1b7c298836c8dbf161c0418d248c7f1eb41ab87b28bd31e5c67186ec8a6714cc186831f162d14ce4e7830713b912c61b1835d06aa2032041c58f0b0e12c4249808318ae0ccc2bb853189de172a1bbc3630e41020e03e8377096214cc24985950106344c29881a702aa2f7c04d8be10fde17a42b883ed04221f7468b8b190c7d17a606186fe8a670fcc5c545318b2a020c68982530d9e1f9451a44b186ee119403e85871712105c27b84b1034e05541238aa31186026c624853113e20c0462b453180fa1fbc4a044b1971213dc1bb858f0b0e15dc1ed82330fd90dde041807d012e012c02685e9034e055404d83770ff212c4232858f0b0e15dc27b84ef083d0dde232858f0b0e2a8c5ef8499060a0b446998577171614c4103820b06ee2f6460f88010dbe265c08b85329003278c5a58cd5152d17a62f480830ff334cc16845e98b0e163c2bb84f709de34aa041c0831a3a17a23f6c6ef0fd917a62f48083076a09340d847ef80562d9a2f4c083096a069c2c785870aee0f6c11987f90bd11e4615e82c715f517a637787ee8b8f10e45f0439381ea17a414b4315808234a2041c07d04660b3c0418155049a026c18a84f709de15c45c48b8b06720ebc1c9859d0b360e7447483cb029d0e4e2ca83a701b61b5c5478722862b01f4041809b048e05542c785870aee0c541f9871906be1c8218ac58f0b0e15dc03e804d009611941b683490666126420b831516ce084218ac58f18fa328c32a40b996920e1c523408380fa012c2ca808309e6200418a8d28810701f404e809b009a012c2238d370106081405c888d020231f205cc08318d216742cd80b904a60ea4076814f146a042c63e40b98492073c05c40838b3a166c2ca821116de020c5b383a90492048462543778b3a163c2cd8377016630e400b42b987260d7c15c431589ee0c5203ec07d097e346a05cc2530b2a020c2e383af0f2202e2400c20701051f960e58be48b8f094c1d2cb3f075d020e1298947075d01f62e3807d09e6163c2c383a50ae901f6041880102aa0e9403e87f5048e163c2c3857509de08cc2ca8ae512fe21b41f687dd0fc91d2e21482c5006a057a39dc74b04761cea46cc715048a1c8a367c19f0361020e04185c79a7206c425a836d86da1c82203c0190d9d0e4e470876286db0d5c38d42e986160c9418e89c885730d5c3ad408381060b5a152c32506162762041c3a50b1e161c04184f30ae9020e2238b99193e0e943fa83db0576077c04b858f0b0e165446c857512fe13842778207041634ac5de81a702aa307c04f8ae5075e020c1cb82d3054a0e9c1b685c7169e25341c9864b0cb60ae420384bb122a0ba2203c7650dc2169c4a442b9880e0ba415c832513a5171e1978398880f252c21185c7064a101a4a6cb4f0dbe259c4bb894d0b8e27b408a8a4492ef275408a8a3092cf29944bb803313110e964df83a51a7216544e88d13088e2a344b382cd15c126fe1d28d39137d0e962ca89d11a2625fc1d24b8b8b1e161c657497f82a2327c5cc888d171604aa1d2c2331002055412383a48a63163c2ca883118721f721d2c9d10a62165464f8ae5074a1f964bf88050dfe1f94547c5a715b12006119858f0b0e165464f844704a608c4103857707b62002546cc9f1a3d274629889d1150732941da49e195462e224e8c9d1049a14c41da49d1836212d411985310b1e161c4df8d1d0aee0f6c3fcc6ef0ff126fe0d884b50a62345a4cfccc90ffd14c629882d6932f27844f18383132d1bc6378879e81a7034c66249418b1e161c2bb82111a620fda298c2bb08ca077c04b858f1732111c69a84f709de13cc2b8849918ca0c14695815517760b4c572809f075e082c1988bed072e0f5c29889410dbf0afc3704531969e14c45a782b9151e18144e9453193a2171c4df853102360f7436f4531933e14c24dfca8319aa26fa4e8c5c713a218145464d3982aa2eea69bc58f0b0e15da69ac58f0b0e15dc1698d33866a344621c8b88888f111c68881a302aa06c2696cd2d04a51d7e3af82450e95282e5028a13070a282a250c833094220f2658c2131962083a698c9550ca934be1098d2d8432084251ac7150dae28d43894d2b974206c2694c44702e9349e014855a9a4b163c2ba4d23888e068c0ba4d218886156a56ecd2107220e1c56e4d2195920e2455f4d1f845e189a241c4290905347627983b499ff33fc0d84d1b8b1e161c2ba88d909de2f7268ccbd30e2901f62c78587177601f42ba4d17842e1d6268ac75506be1d62689c4f3082134460d181b102e6091c5dd4d0d8c4a1d5e3ac875706a61d52684ca2d0592255a4b6cd0912ea0b1c4b64d09859a0b2457a4d018066057a298c42902bd)) (q (ReplayFast.packedGroup 6 0x1962506c1450b3d276610580d49397143c11543178c2205aa189c2bd058e2cca187c313061e2c4418b89ca888b168c2f7430f861e0ca44ec416b888a05aa505ca41070e2d1245dc3ad19660e9a0f6c8bb03d92806110817693e304d415149ed82a62eea4f5c4a9068d259e1d4896693a710dc24c49cf9446080458443c98b3e0f24464498d8ade15a42cf498186660d2a316c62d06d5252e0e58254928f01ac1814739848208dc39c494588ca119c2cf49398416095249bc5b10a6924961de83f889f7105427d491f8482263248ec5950b0e14d217bc08d05ed246e27584f1083d243e0c7818b120b11cc136490180da0cea47ec31f004a0a9a22bc457041923ee18f89b68bbb0094204c4270886222a17bc2f7069505fe012805f00ee17742f28b750c6205fc20482a6892b15c424a48f58112274a478c519128d236e1de8c0488eb01b423a818e919313541bd48c189a22e3245dc1ef03fa08044ff41ed917607b40fd8aa6917728940f38a00914f16d44c04881831602344404889882a107427f488398f2079c5ba85f317e921f620e837a90ef06f454c4873817a066226bc40109ad21a625181dc90cf054409448598a2608bc11881cf04a9214e2a58b84909316e4422c15505451dae0c5818d002a1daa41cc17302e2106443e47918b720eaa1f8c10507e204aa3b7c18b00ca30b20e6c42f03991db656e8a0a89d31e44274476b883210740ed80e689c7138c39a44e591a21392333cc05167d19161678c1c8c6b081412a432186460c844e7461b8b2a0c5411745f988d20c02274caf505822bb2262c91f029d10ce21989ad060e26c2219c31f061a2af2210c31f004a0a9c618807486330ce44008340854b0c7430d423d886a10a45624073804605842f08072839b008c43b41c5854a279c1868b3a83870a4c071891d02fb143c1164167839a08a20b2cc1502490566149863502b22114441802302fa219c0b288bb11120804424876e82cb04ec14981ed02ce05943b7417d908a008c44181590c6a04ec1488293187622ec0b381650ede07bc0f0890510d223220b2c1c3037a0594210416785260a543b481bd0ed5056642281df0046056447e816082b30a3c14981670f060a543b581df0c6a0a442f985f716f62eac0ac88a7174a32040c688f11202116418c842f19522db423f819704ee19120acc159117618d412c88da82cf056445d81df11b618d40e281c305220a541478259114e32040c68901108a116418c842f17ea008c5b685f30bfa09dc0b3876c82b3077c31a813b05220a5414788390046214c433820517f6082446488db098a1074482818d0866056445385f30bf2199c42c823d02fa1db211ec277047a13a242cc1df05260a3c3c18277128a13a2429c29303be1c44424c2930522321447a813b1072008c44180a5052a05642f985bf02ca1c3231ac2910e250c661488ba511e20c64422461b863e0c6c4f545cd96de3062242ca3f164a0e1c5a140a38022252a050c8530c3623ec48780a1123618d449b84470bea184c24280c48143028421480c48143214c030890f004605742fd80a70146173401d80a10189186e429861b1272339c4928387014d186e1c883850c3621ca33acc330ce9194e16380c48c3733ac49240a3814a028c4608cef124915862b889c2840721640ae40c9837a212406482030c350fae1f585608c9b194c326461d852a12cc2cf4109821a04222afc61d0abd125621b84948d1f043c2a8826c8c3b1a3c30e829a932b265416849e385a60ed24eec1370249275609080d092ff10dc4bf4995932a0ad2084c109002d21de43b8bf4823f043c08f454d8a92153420f49d389520d2a4e8c089069926fe01782b2932f327c1d34995805a0b5a4bfc469083d1926324863692fb12fc2cf49778b6e130a4b3c5b7129b14342964013802603424a5c00d009d1ff629880d08d871b0c62383590ff9220660f88810695252627584f10b952506149850f0b3d24560368cc091a7143429748d189c6283226ac4d909aa167a288c5110b3e13641d3462d8c9218b20ccc4cf099a167a040c08103311a0646988d1029d193e2858509083d18062dc824d075514762db8be90a1213ac297450199761804654438981be14042d4829d0c42179c327868101e6316c1c4851c922315142a0858d07521f72474c24502dd23860a8809e901b13ac208437384820dca400c46906051fe619e83390fdf10e4159444f889e1cca3f6c437190e125a3d6c4d106e902e605c8b2e8ebf104c20c849680a3014401e834c8e13119c24b46ed8b1e160c26146458296187c4ca40bd817a0312210c42102b10dc617386450c8600241b885d08db309dc36c46cf996e22341fe46838db632243a9453f87d20f74384453399e22b1415e8ace89ef0f7429f447d803a1722223c42f0da10fb62a2897c873314644884083852a303a03ec0830a6611f427b8d3900fa16541cc802d00a60104341862701ae2f821ccc07d09ee020c2238d390732230c1a0833b07da1b7c3f1439980fa13dc46180830a6611f42238d39012e1b7c1cc82e90ebe1b3a36fc4b5095206c2367c55501ae2b844d98b1b15822b8c21184bb004a257c1638a7d0ffe067c5e644478a66020c27b807d1a72025c25f81b10d9e111c25a8ca50dbe1bb424984b11a291b7e0ef87ad08720ac418286de8f5b) (q (ReplayFast.packedGroup 6 0x282267c50f12790fae29e827d07d5131e3d487a508f61eaa262c2ff05fa11c41ea44a38142305405e447d886e17c444484cd099e10ac24b445f8a1a0ea429a401b80363082215c01b12f9103e00d8a8c8817006c4a243c980360f22201c01b1191100600d898c87ff006c26243e38036309a1c3c01b0edd0df600d886886e3006c30e4329803617320e1c01b03850c9e00d85108623006c26a419980360662185c01b12810b9e00d863285c7006c20742e1803632e216fc01b09450ace00d8c528167006c0594299803630920afc01b1845020e00d8082829f006c346414d80362efa0a2c01b10d504f600d8b82818b006c2eb40bd80362dfa053c01b16dd029600d859e8143006c0a7407b803615942b5848b17a9006e03d80a7003501ce20582e6803701cc0a2840110a22f1c1d6851b0576031400d8d2680f701cc329814500e620cc2fd862f086a23f46744073827a0b840508073005a2dc4052807305c2028403d832f02990296039893b027901ee039807b018a006c2cd8589098602941ff840305be24cc48689231262131c25d82e3123233f417d88ad10a2116414c407b8c8a04f2039c2e102be211c05e80a5120e051406285c1084a01ec04b807311b906060c0887480e70454039407b80f623bc15988f3068a100c3b183690d5101ee0af82e10142170405d85c311de057c06282c1108e008c15988f3061a02f41a2881f028a0ffc201849110ea1ee43de85f30bf6168c5bc85e316e601ec01c80370bdd057e47782b311e60d1405289070652240c215830b0b36162420180c509860b040af430b8616117c1a282bb018a006c2e88b170c86001c17342b3814a241c19482e1014233f434c88a91206211c23080c500360a6629b867310dd07265fa80230301057e25d8802814b057c42380a502be23e2052c15f017a029c01080a4817b018402f8326814b339c0af88f7014a23bc05e803b0cee232c06285bf0be60a620afc2e10142339c09e8c71005a10ec1888b7105662f4418282bb018a02f400d8851014e00840af890d1262246401d845f084601841a2837082bf242c48b89290ab20d146878636829b05144988919039a214209ec15f003a04f40a280c500362f1c0a68c8a82bf051417080a110420df405d815f104e33dc41581c9039a20d20e4c2e1039202820afc37d07220e1c41b8ce71059053615d851b0ab504f60a6813d013e057c5ce88f9105e00740a282e101420ffc20183e310a2026423e89190d320cbc17e893100b201dc2f08bf488fb02641f1814505c2028420181cd12620cd447f86ca87c7214417080a107fe100c192830d12622c4448c41798bea184c648415f905e0f8c06281450806006c0bc847d0852057c2fa80970c26114c25c84da87c70f8c062459786b21d3212bc32b1211051612b81450b2e029c33b88508b2f095c0a2840103f6337c472425784ae23b40fd80a710b5095e0fe82010e91052600a8190828b095c2cb85890a5e19bc200814d029204f40a283af0d01095e3378257116e05242cb80bd02c608bc5b1870a84af079c0dd82570e93029c421466f8cde07dc0f988ec8cdf02f433782330e1519be11985970292058c11785890cde14bc5e382330b2e05240b1822f0e9219be1198b630cdd1d260fb89328e171c2c43181f310c91c2e0fa81fb118d16461208748819f00ac067400584b200121f1c2c112190c9e4798cfd11510b862c8870b0b120f6c2bc881307c622f4673832705c2212c47b8331122e0d14485484b917a339c170838d10950b861c182e1117b16242c883db0aee1c2e40983dd07fe0fa41f3870a87c722f41f183ff08060fa438248bd87fe100c1ee870490af009c2ad484f801a005406a484b814e213a3e1c3e707ba1f0a409c3db19c90c9e1ff832707ba1ec2380c3e707ba204a264c3e907ba1c02196c41d082e1262193c32706120cb2193ccdd064d0cb6191884a82f300cc01a81788653131c26488f719de22f2193ccd9064e240c1968846864f0c9c194885693e3091c4f88c2b045a160c520497d898225f25a4c489091e107a5a2c48b0926193a5a1c4f509da107a599c0ad04120352592c95503b915ce2a2857290cf0fbc082886684db043c2a88c6314da09b2093cc15024d2c6e0ed8b549633024400b4b1798fe0ada490c5450ae903f62ca85870a5d031e063824101be248414b40e181fa0382588c33319b521de43b833a961314341d48cd6941b050c50649d9875e0b5a4c0c02b13b121ce04489808deb04ec43946c38dea1b0a40bc545102d0a66214829882cf038c0b3480d8a12203217bc4ad05ed158e2d18562886300a421848d585762fc243cc24511a921de1a083ef060515ee182812d02562d7405b8bf30af5132e044834a846b09cc11a8876800b132c002887895eb054c6094aed91e20eba56ec5b3183519360a381a481fb193407e4aa5960e07bc5524ac1895e0692283c507076e143c12749f18b1a16144f8826c953316dc5334a8f833606c2546c51f0a4a167a541c44308521152514c5950b0e14b2505c50b089519f65148a0b0cf925961ed86ee8a0f16dc29642bd92c60af44b240e18a0e0382532c5710939291e2d88ca0948304dc1514a358a1e08ba383c5a30809140e281823f0e0d03861b780e08cf72fbc33d4a318802053c1cf859e8cb316ec1d5455d8aba) (ReplayFast.packedGroup 6 0x2ea415988f50e3a02ec1ed80db0e360dbc0cb860b0bce192c079839504661384107423b8e2203740d68715047616bc0b786230c3e052c1ae825b15b21b5a12dc1ab0e1a0204614871b032e04cc0bd825b17ed0d7638881ad0e2a08ec0d687150e4a05bc31185ff12690d560bd8cf2858709d43c9429b85061b92143c5450149097628e86c8837701045054131828628340818850818f0a0413f86f2810306b438a80c70e4616a409881bb012e091414d8961156e1d2430f814b0102120c52740c78b6e0a1c0d6871502622c2468c871d018e0f9440e870f0e321c943ca8adc826306ec09882c30e2d04c60d6823304ba09540ef81310e2a0a5c30f814b0102025c15d88ad131109762db825d050f1c5c0dd896d06aa0d7438d871911ea0cc4344425d835a1c5411982970c3e052c04086210bce06ec04b82bb04ba0ea438e892f115a031c4c4425d92e22c042418a60837706ec12e8722837706ec02381ad0e2a09142d482870512241c30f871d0e22052c040839884bb06b438a81bb0356025c2db825d048208ec38787110f2a20d4287830b09861c94297853908f21694270855e84bb011c4d58ab7120e1fe43888aad0a1e14d20ddc0470262221438b8c2906aa1c6a098c1ad0e2a08cc14b861f0296020430c872304a609542d4887905260a2406d81310e3a1464478822f0376081c389825d0a7214f421588690e4922160d6871504660a5c31085e7008e24bc1d48691110924be5fe871c910b08cc38a89070e211fe6163831f004a109c47e86310bca01dc442806114ea11d455742878b520a1a18ec31d064a26f21e5c7730f0224bc37243c187960f043fc494b8856102c21b8565093902060d5870d02c60204614871a928b008c0c04941848a0e2638a872307121c723fec02b0ff91eae38a823b0e21147628e850b148d1e5625284a7168603f20a6c13b02991bae3d58795125e1baa3cbc7b7103a1e5a2bfc7a10afe1e8a49ec331193124ee3e889cc926704ac096802b18290f5e0a183d6878f098c2824107883604341e38017020e2e52498c13f00de2da2494cc1507fd24960e582689207148448146a9891a121c260864f0e1615942154553886e13e2264c4c907221aa2086c10d0216154a491c29316d2005c05080b50461246621b88f6922f04242c447cf88661f3a486c0151989242e108895903b91a4e2d18692920f03741c9490388162d0a184c32306120c6c4e448ff814e0342329c14f0ca523e61f483e70dc513261f284c891ef066427c431386262c2c1608b2291e70c9c53548ef8a2a112a476c31b063e26d2158c439056123961fc83188b170a4405042c98b161674261415b8852056a15ec2bd059a0b2456248dd8b0a3332117c22f129608c20dfc16b037e172246ac0290811232e03e82548a6b14bc6388534915710a400e88aa9193104c20d84f8918f0c0c1e28340917b01ac08483028da70b24369462d863a18b45c748b783be1282369c4350da5192618282b488c715641a2864880c7118c0318345191e1562456c0350066297a3e7c6ef0f9d22a60c580ed070d222e131875884cf0a4c07585190142099c052486b852603ac29b8b9090d316cc2ba486583320b7c10848138d9a08c23eac069032109c6138854b0fa9031614880a5018a204a431c64f0a590c1e18389da90b7102c24b46fb81ea179c32d86870df52146205855285df0cec1a082ef07f1212e1cf82d089f710dc27d8496908f124c24586cc81db0044076484386220de2267c2ed069513162dc84ce816f131405b48378d9a029241ac50f0492291a419c5b1061520be25582950b6e193c05246a184761a82416c14d02ed20ae052814d0d9a05da413c221014920861c68510872314441c88b2c903f119c409c54b083d135e26b8515083d201e1da88d307591fce1ac87f2900712ac14a848d0c851f8648d80fc8fab153c20f47d3877a33ea3e6c0b306f11ee61fe892506751b3628b8513083d182630486cc8f4f16c42908371123511c623880a48d9b0d84366476f8a42149c052476388d6107a076c01501d91d66291852b01491d3603e8bb48cbb197424e42c385861d344ba42c38e9a0b0c57d474d85820b344b74749956e0b344b0470b8c9e14ba36ac5770b1a112c33546cb96fa0ba2364c6a50d83163452346bd8892280235ac16302760b7c112840b083d1aa65798a1507062bba352c4f30b6215d234cc177182a2da4050468d86aa1b02094c141027204a2340c58d0b0614ba33bc2e30b9e0fd2337cd2d04a91926324836a8ca703b40504645886e2992100cab90402280a321c64f027918ce2b581988c3b066420f45f3884e222a0adc0330886056a2f8ccd7076e10dc32745e38f9a22122f0c54d0b85164e2c986b48baf127c1d343d582120f521e8c54d07a1174605880ec8b2723541ac87a687af164c1eb45cd85be07622cdc59b06aa166c1b187e0879f0f3c2e1c47106050f361e68a0c8b832c4c35e45bf8b7e0d9436a45bf8d920d64403459f8a9a0f5a280c3450a010bc608482f100dd166e3ea83570fa5155e08585568b1301ac180405193a2014210bc58906c61a944e882168b131d64355835513a21d8a2adc1cb13e1011658e81a48087011402180a08a6f098405045118a2214dc51d838b144d14de1bf8381145d144651b8a4289b7024c34544d580d2))))) (q (q (q (ReplayFast.packedGroup 6 0x94c28c88c708562cfc43c863509821a4425f840307920d1c1df82cf018a0a742d242a9811e21e44b381b884db0c8459583251399023e047811b84660e22062c4c1097e094c051848f0912182c36687a104be0e5469781a50896139a047c879018a231c2db808f035e215c255861914162f6c108408f918e16dc062808f10f218d40518233035e215c4268c4d0956331443e8379059e148c1088bcb115a037c1e9829d035e31342d787010ddd031612488790c6a03143528be7118e121c246882f035d0316463808f018a0b3c43e8cce818b21e4124808f040a231c536835d0c6a028c65b83fd07ea049409c868b018a2df43a640c5996a047c2a481dc811f21e404780c5005a0b3c0278a290082282c0dc85b7199e0b7c5a440c5818a023c12488790c6a028c46385b7035e3134255837d04da0c62062c879018a233c0dc40c5811e081418282490a36077c43c863501460aec168852b0a4606e425c81af10ae065425583330856123c1be8395018a10fc250811b004f10a4228867f004d023e4588879014608445eb88c70b6e023c16782a9199e1224431408f98a20b441a083190672148c215848f04da2e940d7808f0a9922c643c88b0919f0b3c19a8cce918f21e40dc48b184222f2c456c02b0246048400d48ab8a1a01f42d88911014922661d486908f2f1e343db88990f2d225e20c8bc315812216040849a90fb0b4421c899490f320dc626886781020db242dc3cd0279215e0d787510371214654c81b8907701340b280a713011c0e1fc87030d9d20de04081b08d731bbc35c47db83da1f6a0e3c1b10f4a216a0b0c0b11789046e5978b151512071c51641198236273408c89928237046c08a8a2a804f009c0b048298ad615943d04821843234bc21b8821193a01ea410c5bd10b5203648a834e8c7f05bc174863e900704fc4ee4517898210dc432894b11ee145c5f447fb8a1e248a3fcc4f513291c9e62781dc87a31dfc11f8726816302c41e847f7873a0b423f1c65109351446040874909350e3e477866a87072d24253844a86bb0d74288838f07051cae21b840b0aca125a1e6c16d14150d561e683548b1702d4058858b03ad113e3bf844f0e551d7614b83008e8308dc3a0475b91621c8a238c5b10a5d0a1e2da828688db2f7c0cc429788da11c213fc87d060503de2e187e3061503063f8859b0606219c37f827f052e18842f380c101ed1aae1b0835f0d550d6e3ad875d06b61a9a258c4b1133d1f6e3eb83570fb51fce5db80f68e672a0c2148cbc8e5f1cbc1ab87328fd320cc12747e5861620b23d2c80d174206aa379c6f30f491f761a786b28fa722e412747d188e611bc3b747c58ae213ea149c2930a1e102a3dfc9df11e51be637c8474804f00a4013470b8b621c2a3ddc5b10aed1e8614988368f27313429e4771860a0ff414e474d85fe0bf420e8b248e9301f420042458de2091238ec49b05261af43288d2e8e070f0c19d46fb875e2e4446d8b3e8df331345be439588e60e540c846f78fba194a013c023004e264a1c8c10307211a965f386a48de70d8c3d9452d8b1a160c29644df8b2a163c26f85ca8dc71ee41a046db8dde1e7a122c79f0f8a09143df46d986761f4c1a04079885201e20ddc04f0376107a0d5c5b103551b2e29389028d93105c24b46bf8e4a1c8c38888970dad090636b872504821c4a359c8cf0f760da446746838b960d3233ac75d06d21a9a328c4370ad6102c24c464b972a05320c0c021030116a61c986fb0ff509162d482448c6b003c5e4425f97b6097a30fc1fd0941139e0a388591691097e051802b009e097c31a88b880f7124c03d428988462e1a122c2450511032627380c8858b0b1445541ad8b0a06b230cc4871005152e040874c83a7152c0e9414d82c60532305c081035d180e00f8674819309f406445af8fe61afa2d2c83b0d65164622188568aff2a5c5988a6f00c62cda2bcc9b3061a2b4a2b1c8fb1589157e0fd81fd1425153e04a80a08a7b0c14365451d84ce2aca26ec8c706750c6e45c892286130c8c18d89bc853b0c2414e43838706208458f44d7883200440ba44838b221caa1f5c4dd12261a121f3c8ed07ce0c8c4d643d1816a02820e9c1d304d50dbe37b836e85870b0c1e843e791da2b0a161c2c30d050f4637186d90db50e56131821086230c441e84307860e180a1c8c06903250dbe3f486f904fa1fda1aecb2d07221944288430787ca0c1a1aac0b308050c1e1f383e90e050a7649d87d1060d0a6e37483eb0f150a0e286893685030a043924277930a1dc43d042758e2a1c9448f870e84e7135c0524267818e0f2a12dc78105361dca063c0c7166a1e8a120c27d0ac508ee2d98578835b163436681448357193c4318565014905be03582fc8297010c0ba41318c0615fa06fc1050261020611d81ad0e2a020413b87250b66037c36b827504fe1c4c38787e50a8e24ac03e8135028220cc13389410e45037e13b8725035a1c540d5870d010230a438d80df0e1e09cc120871302de30341aa861e81bf06b438a82770e4a16bc06f829d11d208cc12e872281bf09dc392807d0b6606b438a823b0526188c30f85ff0296096c06f871d0a3202942a288290e3d09de11d81ad0e2a06ac386808105020a0c13b870f0dae1c4c0a88103174e072c2c1858f0aa2153c134871f17da05ec23a826712b2) (ReplayFast.packedGroup 6 0x28217fc7990f3d024e25a8093034906360cd82ef0182156c0c684d703150bbe0cd88388027002c00942af90920302154c0c10372021c0d242a5884e10b4574429b81620772149c437065a13f213fc0c104eb0544043809e8487090c3a04267830a030212fc1a5036509160cf8c36846f172c265422f81020dda07ac28f01e9073611b8710838f021c5f541bb816a09ba0d8c44f15c106be05881da830322cc387414f8b960d1a08dc977037103de18f8af68003000407ac295018320dc0d7408f8a1e0602000c08f00aa027429888c30466030401682af002e20440a7800104a603d4348838881eb0ec44788b3f07823012000c08f00aa02744618531018200b400b814f17c210ec20a8081036231343f782af000216c42b98947067a0fcc65681108003023c02a809d118614c4060802d002e053c01f8be10876105c20a8811010206c462687ef012e08cc07a850f049208c460c81db04c209944aa8c4f128e099c1e589cf127e28645108a171322000428040f5811e015404e88c30a6203040168017029e2f8421d8415102202040d8809b049e03d4514852d034a064413088a50ffa084207ac08f00aa02744618531018200b400b814f007e2f8420b82af0a4603d41d383c106f503d604783ac8183023c06083b500aa02040d88c4d0626345a060c08f00aa02040d885311186030407a824f183214a429380f70a4231343488313191a121408d84eb09e206065d0885a823708cc44484c710ee1baa07bc43705261e9423e40f5811e015406085290a4e148404081b1118613d410584f309da071c5d0876f0102313407a86cf04da12c207ac34106760f0c2e140c1811e14c40c08c19049e015404081b11186046c0608c4d0b6215d449085410a8e03dc0ed833b05d21f6a060c11b011e14c40c0824f00aa02040d8809b118630640408047189a03043c984b106820cec36c8cfb167e0fbc1d680f481833134436808104660cec0dd8ac1018106ee10c81cc82370604127808f00aa02040d8809d0136046c2d8850f08220eb40758b3f01420fac1aa81a30461046e04780550102041c24d8531030230640d888c3189a06ec472822f02360b72117c95503b607360f6859a8377093c2988c19025a1f0459f83ad0cf906060c0808f00aa02040d8809d0a62230c0dd821105321ff4090834104da313425841bb830209240478055010214c410286a503761b3c13686f28377023c02a8081036209240c088c30a62026c04e82050d4a06ec1a087b90e060cec1fc83c50ca6143417582ef074214ac45f8d1706e2107c274885306c61bc20ddc95912162234096841b083a1b3c5e1819109ba12d40d24181811e015404081b10302092402a809d013614c4461807d0376084414c88190ffa069408182dc837716c45f3837d028a02940d2850d04c2194a0c0c08f00aa02040d8809d0a62230c24d818104220a643fe81050242313418c4181811e015404081070492027429888c3040a242c0ee811b893606c41198c4d11ca15444aa819f0eb20c4c3754107883a1b2207ac6e30cf9023e04780f5010206bc0dd825304aa081c08d8107011e03d404081af0376094c12a820702360b4404081af189a18d405182cf0ea216cc1d78b3f09a2320c1bd84150d1e060417f82e90f2d060643b86e28237023c07a8081035e06ec49c825504a612ac21b84c10332145c255848916921b340b6844a820f00b446e88b9009d03d604781b901360274025804d01ea094c12a8939040e20ec08381b1151e23c412f82d10876073421d811b03be013432480470301073632f8183045d06065d281cd0302091212fc0f504a6023c12a8207020e2a3c57641cd969a27940e68b388303025c25d8b3b13ce28fc0308180845f1b3418d411b886e11ac40d854b1051041e0dc808f01ea041c04d809d009601341298255107606c4626822f0d22046a117c207059e2bb4110821f0142042431f833b0682251c03582970ada2392083c08f01ea24e412a82530372012c04d84370362152c0d2822110421c7207ac1b1011e14a4168843b0a4e148407a87d1033e2a3c225861c81eb023c0dc809b01ea2b040d2858f09661e9c5a1827481eb023c29485210a4e0b4421d81b90096058c69186f501ea093c42d84fe81eb023c29381b9013a012c69181630dea1f94294852105a210ec0e38c4d009a026c2708233008e13cc10382490ff220ec44b8bc301ea0054178810d0ded03d6418878901ea179c310865b020e0cf4181868f045e2c042d484bb160508be37885ad126a1e8a083c3db020e1b6c13485ad05361e8a0e3c40b038d06ee294852105a200b421d804f037613b426987d28377013c0208635163a2e843b781a508e606ea047c879011e095411788c70b6e215a117c08f04aa093c44c850f10f2028c4638507097e10ac167822f035e31341e68cc5091e1782117c80f04aa093c287842b097e16dc31a8233035e0f3430c822f109a097c396829d07b60d8435c425f86f207b40ed8b810cee04b406384c8845f0ce45a483db05be07b4062c6ef0ee5023e43c808f0552094c3488b3f059e03140dc81af189a028c117830505d2325c136422f835e313431a80a3045e09fc1de83410b4908be12988570b6606bc626851904be03ac119833b0b5e2594697812d045e0dbc183426d854a09b2062c08f0552)) (q (ReplayFast.packedGroup 6 0x16642b487a0808703d416980d9012a124402086bd08560b8c20085450002028c31a82510a5a0a7c0d485f902220d1c021413581ea09ca06cc2d1012a123424385b301ea12fc169825d04a606a436280ab8a0e0eba04ac2d105a618d40558c19012a0b4c05580010352028c62484a6812b0b4c0558251000206a40518c49097e130414f80f5008e08cc6008219008231ec0a681ed026a0254075877f0f021de446885a101b104d620d8413026a27aa055c2d30002028c14f80f50c6a09741be8bd70056057c62880ab01a2041418c866d053a1edc3c285030f690df61698001035209740518c49097e130414f80f50c6a21941088b2506fa2d242fc855f07f60a7438c437d897e18d407a84c104220df40d486c501463124225858d189e1afa17ac2f51245115e48d864f06e108b6287822c8153035463980a8879b115c10943bf82da272a0fbc54f03e607da033c0670d05044e08983bf01a102ae05589d4851312cc1e64287864a0a220c3c28f050d022e0458186879f01ac1e740b7860a02da002c1e700090406601812b02020b722d6c245029116a650e854518720b7226cc4d9082e286a2d1c1f119da2d522ccc5b50da9121609f814709090a1614287248b1709e43894589982a04aa0ebc339174a01b423a8c63189a20020ddc1d90376075a054c0a9074d15f65ab8ac8845b113c116457388d62f64282407180e21c622afc0ff121505260a480a48abb20340494551801a3122100c46b0a0a2fac1de8bd8816b07640eb80b5175d07de0fb8b0683e307c42af820086071614181454f96b22ad20f8c1f503e607dc512411d823a07c20eac0b103a915364e1809912e51526007802f0c2d0f5e080806e8623106c1eb83108a7b313c5f145378282245c1a44091869e0242264c6dd09911366670810509b10a46148881f0eb114b60a989328a5702341a6452785220752267c017011a133a28cca0b027913a6274812c894f129c12844c989920d7c5a84517819a24a2283c38f04e51406102868e83270acc0c944ff9052094a274c0d5015604aa273c7490ade0c0a271c4b70025137623684fc81230d241a380911a51136650d8ce10836167a021c043043e153a26bc60906b5120e0a0813902490bae10d821d09062834050413585d61a0c09a8b9489ab1aac33a44a5894a0292046c08d1631132636e8b530ffd131e1a6808d0bf1034e0698cda86eb0dd41bc890d124d12de09181210141129e1d7840991e2102459f44a5829a12da242c06f093d080e0ca82028907028413281ae871f163c1c7447f8c9605d2229c4a115e50f961f283dd0fb111164aa8c0504d609a426c891287a704141e9442d840a2e8a204cc0512aa1a12190c3211549100e1268000864307f40f38aaa860716342ca859904e50af6234858884c7162c0ec425d848e0002075c0eb0a320c0c59f41f988a611fa05cc0b90bda28e41c28a2c829311cc131814906f907963e484e30efd078e242872c839b0d6437e4135828209a208ec11d03f207944ff411d944a078c553407f8cd615d2032c06509a9007e190811d0b6e007c51a8137054601fc16986250905047603f801f039a1c3a03fc01f064201fc25c850f139616dc2978a3501c633e4064813705460472064c13505c501fe190807f05020c84064807f80fe007c19084b9023a0c142db83ab07fa0f9a08ec0c1023a06545568961156e0b2c201407f864201fc12e828181ea1aa212ec321019201fa09ac4a5094e1f8203fc01f00fe12e412e811d8e1e0a0438a407f86420a3c03f86a9019303243408868819316dc27584f114cd01fe38c83210b6e032429780fd0a12142c5a4807e81931c3c147847d064216dc1518135075606a403f858f095210b413787110e261c9406486d680ff25dc190401f803e0c840ef89cb0b6e143c2978209106a28d409b81cb010204fc09284b90239007e07a807f0812132400f83210b6e14bc285850916921cec0408361098d007e15e83210b6e14bc28585091692007a204c4c9064216dc20483210f2a13b42648a0b169110264a5851f06f50a2e2d1855d0e0d097655b8aad12c20b2c204407f864209742db81a90c020a8c09a84c900fe14bc34085090a162d241e1826f08ea0b4c31287710ea901fe190860106f606a4040825d0f2a077c2db84b90a3e1c44392811d0dae1a74386828b01ba173c03f84450e3d1326190879512ed131e35086a289630ed41bd432185a60ed41904453975a0a9a00fc4b9003e158c214845310be057200fc0810972007c353448586c21a7a115c22b04521b340a384691261113e0a38930803f121400f809912c617744ad401f928626b400f844f133512164b48099136d114e2fd85f50c5e184c229844314a223f44cd444f888626dc2f989ac88072adc5568427080507fe2e8853683d707ac0ff89fc885b11d429e833b0e3110462c6844a88132adc4b08aad149e007c2044403956e25842be8a4e87df0c4c34e43eb854603021e8c4a115850f2e4e583c08787083c44d82128487090c1e843c18e721ca21dfc095014d065e3068196877b02c40ec42358e2a1c4438782350e250e562dd86888713240400b4187830e06921bdc32105ae0c1a1bbc72106ab0da434e411d8d3a1b5c3928713023a1a1a190c08105ae0c6e38b83650d390c4e1ac871a860f0ddc38b430386aa) (q (ReplayFast.packedGroup 6 0x134391823f01ce2eec3ad81a7051e08cc04e809b01020a8c2c1858701e21d1c39b80e306be1d0c1ab808b0e8903c604085570ab609bc39f8475099611ea073c049046634e407386d700920a3c04e809b009601340238081104a05941ed80bb096e036c07840e78e46012411980f91a720eec13e87248117220404540e3802a059c07183b91012161423f408b802e133c176844f0c35012646c8233013a026c025804d0f5601240e1801680930124060804b01ea027469180e70f560204547809b0116042c041826881cf08cc2d8808f0fca1b041e0408b8182313400a808100922a3c026804b013a022c44e818107b623e409380e701a9022e026804b0f56022c024418181022f4c17f408b8466005407a809d04120602024c0c1009a08cc04e809b01021eac0e189cb189a012426981cf01aa07c43974049846603d406087ab011e0e64026804b013a026c3fd81c30102313404583b701fa0de416782a9009201b411c833b057108e6040849b03ae0f6c17f889d17a5022e060804d0096027404d87ab0ff60a2404584f50301022e20f8ba10115023e287847109d613c4047422d85e224041fe4209841e084c65882230abe24ca073c09d013603d405382090466012c02680e701821eac06888d881cf08cc04e8849034e0a8c5dd8585115e232407340d1802e082427a8835045a13b41df80d1083e24cc17982f907e907f60608c0117761d7a076c0ed00c905ce2c68585029a05ca0fdcb97123a1f920f9c5710c8a213463d8465112a060e21b80ef081d058e2638cda81df119c32e4049802a00340c18044803b01244ae85ed003901260fe8a8702c608e4525401d951607cc0ef8035003a03bc04b80490bb619c454984291956146c12a80cb150a07ec4fc41f3812e1d2c54940ef94f607cc4fc81fd150e058c525823901de257211cc041005a08e20f9c1fd150e00bc0b18a4b03e62574020823980a60b3c54841f394f62a140f98a93012e1d2c54541fd934a17741638a9282c707f45498163150e269416385dc83fb2574549801d0066025c2218429059a340402481df0baa176c30886711882115410a851b0472094453d416382c60b040fe8a94858331c454841fd94962a4c54281fd0be60b0454545f3934a008c54980811a42146c54882cf050917b61668a9289f710dc3848bb50ede13ea2f3c46b17d6027c0aa80c08bc310e419884988bbb0c7c48445d1887231aa2e7c31f01321b4a0bcc42902f2237a2e6c50f08e1172e12580c083d7077c19481ec83d302942078694823b04740f581e914250d2665f8aba811b02341a445c382a2013402581648b3b09dc3f5446f808a06ca0c5c19103161064237829502790f162ca859d1a6e19443fa420184020f142b942eb97ae004401e804105ba06942c383aa84c70bac13140c3825a030c36b459b8ae224620fcc4bb058e07e2156c99505590ace5588ab506fe2ab2118c2b30461057e09f8153024a04fc0a9828f0196057a297c4ab176914260408054898714bc26185090a162d221b9c0810fe2201437f859b0b4e0dca2d5c46913a503762e18155051e03741f142bf8b86035206ecb5b00ad032e0aa828f0b86032c2e580d08197032c11788250e2d032e2e180bb051e08cc1ed85cd049a0374065855f01b603ce391867b01e503762e6824d048e170c0aa828f0466020406880a7011203743b286e117821cfa06ec5ab0e22037456c82be8b9b055414785c301aa172e053808910cd170e01585b981020554572836c880b020415c43cb879609da078c0f10bce196c20287070b561d9a2dac159108227cc45145a383be168a2d7c50d0bad16865b28ade890b01541bd43cf816623021d0c3f302590da63d483690d610a5e129888b03b9039618187bf0742121407283c882e708840b9421f843e088405083cf052d167e0a8812b019603342af4599893211a411b45918ee620743c0413191f204c2138c75f0872206c13841d1802a074416e438790060e1c2c5c80305650f1610d83c5014115d63e3879e8ad3205c3af859e84f31b9c13c8c9a846306bc118439d873a1f3203fcb9f00fd157e63084b689ef1ebc3c687b509ee1ec2178c3f905e20ff22a7cbeb120a0e1a293cb550e5d140e3338b90894f1c3c2c586d6894b10ec4df447b86ae1cf2208cc9b0dca19843b94297852e12921fdc1a3104d0f16034826119a606ba1dec303074d0dd6058837483a72ddc0e9425b818e096a1bec57310350dd61de8bdf0129090638c82410e4a11ec390416f878a05ba13cc78b04f21ba218ec58d0b061caa0e9c1d3083d0b8e04f808701810a163918a3d0e2d044621c8cca81ef0a1436b40e1883205b462e81910c99036618e80d880ff15d4208807e81b303dc4e340d386ea034a05cc79b0f061e74070878a812b149c2e640438086025429482d0812b0b4402182d30002092c04a80b918da148c1bb848d035212fc36285188173010c16980010b7202e41d4894c8173010c16980010b72092c04a880f0c6a31b428d8233057602e4083849b03660de406c835c817306a425f86c5108617341ae80b913de07b41ed85910e6a342c39840d986661f7204ac043049a0004169404386ee12fc26080f5008610dc04a84870922159413983af1329025602180f509822462021c4bf05a6036404a848d090e16cc021800104a2) (ReplayFast.packedGroup 6 0xccc0598cd080b311a42f040218006012404e809b0096013404b82bb0042228c53f8a75021a079c072894500f2016408a8017014e27d2010c0030092025c15d8021156e10a408680e511c5008612c806301060274040801d818e09ac38940038092000c1678ae300060b3c0418049057626cc00e8acf14a612ec211844310ba111a00ec87115c1000e04180490576195400189b71372266c4d684bb11a9000e02480630106012c02682bb00b6027404d801d0042195400182a511cd016e0418063009a0aec025809b013a012400e802100062b1c1a48ac480431954040809701f22b1c5628a5101fe108c221802100ee177c2f286130c8e19e4228836b051a21bc240851b06862af422c8555080a01b423a8877034e15d4098402182b219540108a05014e0e243d9401d8caa025c00e80f9158e2a6c53b8ac5050e19cc5ba8c7915590076040809700060164030805d00b6017c4518a7f1492228400e8a771502109c22182a7097607e4315862d08b2117422d8613068622f400b8451014230fc2d380db093e1f9c2c040ff958e12ec56240f9854a30d2078cc350211018e04e806301ea0134025809b0162005c036808b98ae219a031c2bb009a012c0248083011603c407c82cf01fe0cc45658a7d14ae018c56940ff81160aec026804b0092020c078881501f3027404d80970b6a02c400b80f90162025c08480ff042a049c1cb86530aae22dc0ea4127821208f441e88e30cc504265628cd514ed03fe11e883d11c618a4524831714f103e64d789a3133626b4031883d136218a403580f881e30aec02480830116027404d804b009a020418280f1136e26bc420899b088202c400b80ff07ce10cc4d6846900d612544dd843101f32de430885c502d60e5c10a865281e3022c15d804901060c8c078831f009a03e40848a51021b008c3994109859e2dc456f40ff809a2052078c3050092013407840f9860a012402680e501e320542b140e5809a0124191831f0106039452c8b7114a103960268049063e0c8c07282bb01e218ec2fe80f3089a1b42079c0810e4103c60408d0306a61c82072cacd16e22aea045c049011619541678ae3064a26ca045c04d0096026c04e80830116077c04080f50162031c072813f0aae128c67c81f081cb077c1378cf901aa07c2063c5830b1e0a8c154408b8092027404d804b009a025c15d80e50162005c02c80c7011623fc04b80e50162005c38c83d701020bb41b640e59082181445140c795d225144dc408b811607244db408b897625144d78179131d020e363809d009602040418a8f03360634661806505de0a8c6008223044e160c20c887b0ed5020e0418049012e022c06380e5060a03c41678ab314fa26cc5708ae300be008c2178461128a178c13d895e81e30d0419d86fb05a1039e4e8840481cb012c691809b01c702041a682b8818f022c3638049013a026c025804d01020aec0fe81a7018e0b3c21c80e3093612640478469089e028460a85790bd22aca071c2cf066a24cc06bc8ff0185031e040809d03fa05b40d381951a461b1c04d809701ae126c18280c701c6162434c833307ad038e12d82c30aae249206bc09701ae24cc1f380c7011e17a424584931052107c63a85a31935035e1ed85710802211c11382250142083c5aa8109057a1f3a063c9ab14ea05fc556408f8aae2eba045c08b009605dc224841b02e2069c04d8897189a027469186c7009201340238081018e1d7c633840100f60ce449988bd01422ebc2d180db0786326c04740c78116012c0b8809b112e313404186c700920274026840506820cec1ed88bd0142036c06380bb01e5031e04e804b02e2313404d88970092020c045840502ee106c16886c7009a0cec45e80a1073a0ebc24f83410b861db417885670ada0512045c04b02ee1b1c024809d01360b3c04580a7016203440408c67066a030a045c0c7009a012c04d809d0d8e05dc167841b0102022c633833500f624cc65880bd0185022e026804b0136027402486c702e205dc167841b01160584068cab315c629f44d98883153d022e02480c7059e2f9c5598a9f03ce022a063c04d0096026c04e80490d8e020c0b88177059e106c20981a7112e348c04085bd028a031c00b810d01ca194a063c0a7016203fc106851c811f02041c982fe8117012404b82cf13662b8453e80d700be0ab4182894481071b1c04e809b00960134041841b02ee070c06384ed0411020e0638081009602740248d23009a022c42480c1151e023c363809b01a232c447f820d0162005c17880e30a1e072c041810900d63014073840f0185039e2c18b970e5614d419b865506de0aca071c0b102c207742c1826508be194a068c0c71092020454780c10d8e027404d804b009a16240b280a701a21a0410782090e4d034636380a7182a0a6403784f501a22f4428b83a905a1031e025809d1a46022c424808f0d8e027404d804d07c6170c12d8590811f1b1c2d887e50b1a1a042a38567148e24cc208408b8096027469186c70092026c026808103be2124157819b018e0f8c2e181f1011616c404781fb0fca02d4167851f0e56151c2b386690caa0d042f4408b83be012404540c7809a012c04d809d0092348c0ef88490d8e106c20e841702ee190c0e180d50117170c063893f14050126119804910920124119809d0096)))) (q (q (ReplayFast.packedGroup 6 0x741cb83af0a3e180427984ed0a4a030429780de8063000c456802b009e00f45ed82cf02a60f9c0188b33101e077c00e8397075e13d428f84f309da14943418049081603042978a0b083d01261a08a9909ad00c60188003115a0b3c1f38bdb0576012c024838b1571012e0fb83d080930f9c0a982bb037212e430f8a5d11aa2baa018c003059e054c015804f00622f6c5628abb14a226b45648441084a03040118202803b0aec00e84a1157629444d685c5081a21d201dc2c9036d00e604082fe806f10e416c40218102166200bc22102e6069c129400991960aa2001c0030002032c01c800300020a840408009002e041c19685410aee0ccc0454017801200840018001051e027404d804b009a005c047803704ba0a6c10840378006000414782a1013602740258009009a008401b81eb0b861b5c024804700d9005e00480210102000c00085c30dae00e4150828f0092027404d804b009a011c24d8017006e07ac03640378162076c02d85570bd5005e00480210006000401c8037051e027404d804b009a097410880b10536005c2ab80a100de194c19987f706b90026001800100720a841478437007609342a589190072000c000828f00760a8421b854b10ca0934040804b034e00242b880690572030c24580aa80770204025800300020a3c0d382a10072002401b809d0136013427d85650ae200ec00b80b307aa018c0348319057101a601c843701361a0a031c4cd09d6248c128403b8102000c0008039051e13ec2b88437006e00ec035833909320bdc15c403b8102000c0008039051e026c0108437034e0a8401b806f0b560bb4168852909b9008601c80030002069c147809d0136020401d843706fa134c010403b813a000c000828f0072069c6248065002a11d404085c30dae00dc150809b00960134031821b078e00ec046837500d2278442580a480d300e40018001034e141423a8037013a0a3c62480650fee047c235833907f2124c2734063813a000414781a71892019406d846b0a0a11d40bd809b010208442b9868f10f607ac3b4849b0ef6163c19c887301f61ddc09981968073018c0018001051e012404e809b009601340238069080614a412583a907c6170c36b806d03d602c401c81d480db0204605877c80d3000c00080cb00c60134025809b00060004147806904a200dc036833b06820ebc0d3847502e20a842e1807505e20bcc03e8cf50a0d01d60018001051e026c04e803700da0cec1a0804d00960a8403181a700d205c412883af0b8601d41e785d70b2a0d344334075887a084403f80b1045a005a036c00300d2094400081a7009605c40318719075e018c01b800300020a84147809d013609b4174806d00fa33d41a6838f02de28c2036c0cb0d9d01a603180370006000415081a7051e027404d804b04ba01b438c806905d101b6001825d00c600dc00082a1034e0a3c04e809b00960cec034c475075e102469180ea80c700dc168405d8a2e23fa01cc5570ca500de0018001034e026c025804d059e00dc182805d00be071423a806304a200e451480e280c70c14000828f013a026c0408405069a12b429b858f00fa0284137815f0481017e040805918ae0ae202ec037060a026c040805d08722e24071405d80060b3c000825d00d2012c01b805d060a069c04e809b009a071403180e30b2a0bd402f406980020a3c04e809b0651018e1678037060a170c1fb80c280bf020455182b480bb0c1400082a1034e0a3c04e809b0102348c60086c5069a319c10f81c480b70b7c131403b915203b42ab81ff121d00de045800300020b3c147809d0136012c02680370e3100e60018001059e0a840d3828f013a026c025804d010200e42368c5716d6208c1978017014e030a01cc43b01361a0c4334037865e14b406b402190360df4103820080131af4600872b0299000e024800900060b3c565400380c6012415d80030ac600765508ac5156e079c2504003801201244d780090092000c18f8aba8007018c02482bb0006242454d4003803a002400180630092027404d804b009a0aec55d883d094218ac0f381ef0c2603d4541851b15a2077c04087c5126602f4334401d8012020c0248a528013020c02480030012296c214887f133604ec031809d0136012c02680970576007402d8a55061a01841a2802114a220f421086290c562de45bd864716e60b941b58037007212f42f740218092020c1678a56803b293452d899b0102025c524805f003a10e402c822b18ae29541868345128a1e1c0de8606803b292402f8a5b085203c418f8a508013000c0318049013a026c025804d01020aec0048841003a016c4d885590c762de42e9862911d60654624850500d22ef41388433107a26b200ec04900c60024041809d0102268c4d389ab04b20072004c00300c6012404e809b0096013402382bb00422a8400488b50102025c02c805b153629cc18f8cd48013008c01d8097153a0c3403084630ab20d1425e863b0c6e17942fe80090c8201d42e480bf05ca0f843f940218006012404e809b0096013404082bb004211ac07a805b00ba0b3c21c8ccb092e0cd42d48c5715a62b7c1a283dd0ec1017621980230076017441e8ac5157a01842ac863b0ba617f40df800880bb008c314863116f217f42ac8cc715a9016e235806d08ea2e9437c8017189a) (ReplayFast.packedGroup 6 0x68c18a40bd81ea20aa05bc0b70d1a170205bc3650b8102ce07a8141033a153a058c0f509f502b662680c0812f288450b8097144621c44c840ab86d20d8c35b4097815a2544055802d012e0c1440a40ab942a02ac04bc097057602c44848a14816302b44a8809700061c6419a8a1f025a0ddc25f8add11f1025e05889911442025c0038cd513ed02c6056805512a102b64c88a210132218450b406f80de06ca055c31f1321029e4c881f5135500e607a80388143000c64f409d98120b4a046c153049d009621a802502ba095c19585f717560234471408f884e30ba046c32b06ce2ec2045c0411032000c5eb408582a60492041c003009d01e614f8ae510cd018668482cd00c101de241838680eb0cd41694035815a0afa00cc035003101ce15c808106a101c62898c7680cf000c16c406580062382003c081000d01460a98100808f10dc414403980ca063a019c6d700e21a72008c30100ce0bea003c00700e600cc02883b7008e206c0018c81007234e44618531013a0b745d98075002209dc0f881b080a3014401940478066000c2358047000e00cc03980770002000c1db859c80ef00cc001846b038e3204039807702a231540008213019a12dc01f805280ef00cc03980758006320400088c30a620274109801105b900e6019803900a300042358003008f069c4624039893634e4003807300660edc001804700a200e40818261021e0304547820f0aba0dca028c00311860b7201cc00700e600cc1db8ccb1902000c04e88c30a620a64109859c80670dec003c075000e067c4e882b8800f001c01c83b4800f001c249803900ea066c0d3819f00e611ac028803300ee0c0c1d7407780ee083c626852680ef000c2498b0f132e0eba028c003092611ac1298c9f10b200cc20f4039800e01cc235803900a2124c38540518072001c03a819b034e067c043829500e6044402889d10b9a16c446980770006027429887570ca614cc130820f079501de1698d0c80a301cc003803908d61a042d888d3065a01d40cd87d5174a0b7400a83d90aba0ae201cc00700ea066c0cf82950eb2148c2a38ba50072132c15c403989261462019c8ef075d004602880ce800f01d400380030a62027446181070936069c0cf8295002201cc23c803911f200ca01cc2dd0002096c01c8051841e098414c403984b601e4161403397a600e43a98051164e1d3a003c007002223e2003c07709360c1440d843900ea066c0ca8097000e27a45948a710b9e262a003c083006626840038a68810725ec03fc2c7121100ce1668033111e05a420389cc80ef126c40d843900ea069c0cf8087002201cc04b887300ee0b4c10b4079842608440e881cb052d01de199800311860b7404e80031186000403b88e5075a1ff42c1810f023e21ac109812e80eb179c235800311890176181864f07650046235815100ea320403c8391031e14145f5888d014200340088bb3188a2ea4427851103960e7c02e407980f205442358c5480f301cc03a81a70ade09d403bc0030002201a03ac07502a211ac24d810718aa021c0a8809f0006230c29883b5075a0b743e085af0056162a03ac15100ea11ac5f6809e80eb000c2a8846b075a01d40a88011010a03a40c940758006014a039c073086e11ac5f6881b00ea1a0c0344075990218cc269819f0ae501ce21b846b103601cc03a8077033e069c27f407780ea10dc40d80730fbe0df203ac075086e206c039856b0aca3204235827306f627641d84075886e206c2b58845033e0302039c4f3086e16c4235856508ae0df40c7801516c2172c037cd39018101b621c8059046d01ae32b86230bfe1a1a034c0810006345c04083630381018e21c893c80c3255c16389528077000c16940078596109c003401980c2006404c803b1199001e44f80070c05016e1aa8c90809b01341d940518a760f7c349404d97221ad41cc4049825a1b5a01dcb7b16f200d41a28073056d00c626f834a803b00742be8ae6803b007456d8385158500765ab8381157d006e015801b014618d45ed803b16b600740258049018201342358185006101365ad804b009206e4345819102062ccc3478c4518de33ec026843703ae1272026c0b7067e1692024cc0300920642025c04b075619642c3846e809706e406084ab034900c60c88473009206e411d80308093107420a89ed0f2213e200dc03b003a020400d834104da1c6200dc03b02a204ac08280031186007401580490632006c69c849a8093000c0288587108a1b7a00dc03b16be00ac001881102a22ea442a8229025604140a188c3003a0c64400829d0e76006a01dc121024600ec02480030a62230c07a8298809306dc456403b810203d44564031882a107454c84f8803b00ac2528003009e00fc01e801d096e341c01d401d80561294001804f007e2f6c5998229007a028c5f98c71003a1a2c01884c1097e122424880f50be22462018c659067a1bb446e883119ae3044313880b19f6034200ec02b094a000c027803d007e18d45f9843b036e007419e81b9075627b43c8815315ea161c27c80a10a5610744a3401d800600c200dcb5f00360b4400e4031837206cc60182ea803b2d7c015805300aa0b9c0828c6f0b41006e0158b33003614c4029805519660ed41d680d505ce0e9c276892c803710dc015800300622f6c407801b03be)) (q (ReplayFast.packedGroup 6 0x2422018cc71137a271416389ab006210dc4de8097071a27042b08c82806310dc63889bd0056310c4d481e109420c244e1801b0106014a012c025076900be066807a8047019402180b3005e018c119802300ae31cc67683d309d2054c3e183210189008e032809d00620ddc021802f00c627ac05480c1004606840ab80f48153004c0d4829f022500c610280a900ca010c04e80b3060a018c15d84d907a600c416b808b000201443e1857e80632d6c021843900c600c402182cf00c608cc4ec824d07a61f0c05ac6ef02bd02a60328043013a02cc017843906ee122425f84c112ce0c0c09a80a9040a02d41de80cf179e32545a483830a022bd45a380c11726094a05ac137028e2d7c07a40b38416038a04ec0651a0a010a032c00305a6000c0408885055610e402d800704661d7c5da84970e120aa40b0842d05ae015c00980e900ca04c200cc057127e09dc00c408d811a135a032c2c300ca074c32f8557121d023602c8d11068d02264c383451305021e1a889eb09a901fe3f4825480f3077c58d4023808601e419a84b9110e0aec01182cf15fd01e619883350912123c62c84c1097e0c4420f838311de1634493402394c62c144e189730a9a008c0ad405b800601e200cc98f141e00644a7805b010d0066507801901320b14503401980fe281425c84bb1422006402c8a0880330b3416d830d0031021e5088a0710e2263a042c085021a125c2b580a4810b1244071405b80b6281403fc08500fe283a02dc02d00b60aec3f7405b8b8e283c214805b0da2263a02dca070006283c21485f50c26016a042c31f131d0196161825b0216214c20f81890cc9018626d80c08073035c24e40358dde183a012c4af096603f43f084370a5d006e01e803f0249005610384d3002a0a7c0d380250496302400a829f034e009410c824b003610dc3ef4025840e134c44880b504a2042401c401b840e00d40d3829f09a6092c10e821b182e00e4125829f0036120c0a1401b810224fc00d8003050a28b44fd8a45004a266200dc93f00c2027438b4015840e095410384d309e214842d88015043203045d08087061606942a38c3d031500560ec80b5002a04ba008c1cd0d2d00360a68174800b004400285650ad6003405280650ae204b421b854b01ba095400d84b08023159400680df002101962b88b5b0aca003406f8065002306cc2b2856b001a029406f84b50d65003600680850ae200445ad85950b560d2c26b4085802215c45ad812d001a13342ca884700f62d8c6228085174a097a042c57100222d6c006859506961aca008c57116b604b4008859502a204ac042848b13a201944a384a5067102162b88151025a2ea40088c6f16be00342ca8565000a02141d18167104a3472042cbf30b5615c41d7830f09ed01de154813b01810046266857107da20fc4bf8515182204b2006c4cd086e121c1818487092210dc2b28571000a0ebc00683ed07e2034c09c8682801b020400889eb132a1b0a002c4f100ee159400284870c9e037a002c0770aca15c427584f109e616c400680eb014a052c18589ed0506142c3278b450ec625fc22c8c0d03760fb43d680051a0a04b2002c00507ca1e3c57e837f15e1001657f8b2116962d045548a97084e0012006c0770ae213ac27884f3174225240d9815117120e8463284e9001a04140178318801b0034356407789d613c427985b10112151c60680850a52147c0a580c9174209140d9884f02a201da042c089188a13cc6068547010a2d8c42782451065021604484eb0206151c2788085111a02340758ba117ba06d2046c0890206021460684f1126e099c32740898112023427884eb13da2142044c08d09e613ac4f680891006120c0a8811502fa08d2044c089011a27b42d8863d01661fd45ad80c306821294032811a818713cc42785b102220d2c03940b3811216c41f98567014a2524039408990aa16c431e84f109e616342ca850d0c9e301c28783f30242048c449884f01a2051c059847705fa237404484d48157093c0b682a8811b023406081770182054c27985210b6218f405285670a8604b42bd84e9109e00bc5fc88d6811b14a429084eb09e213cc2d88ba1014a030c2b3812d16b62154427818b01c20694127808d0116069c0d484e9005e0b5405541778b1e25244538072815702ac1b28368827704ec12940ff8b6e148406b8529086e13ac5ee80fe82e70304144824e81ab143429280d5074d05be0868bb501b61fb20b5c57101b6154a0b4c4390559059e21b80e30ad6052a0b2c0e905ad05860a8800305c503963f080e4813f0224001809e82bf165c3574019940e0064504415d95ae00645684159859e0ac207ac0f511fd052e07a81e8829303d42cd414581ea07ca0a1c0f5046104fe07a818280ef03d403b413d81ea167a09dc0f507f504ce07a814a822703d4089412f81ea16b2093c0f50291049607a84e2823f03d4283411581ea06ba088c0f50eb9043e07a88aa821b03d418e410981ea1f42080c0f50fc503fe07a81aa81f703d447b40f981ea1b2a078c0f510c903b607a882c81d703d43b740e981ea1d62072c0f50c85038e07a847c80f703d403d40df81ea10aa06dc0f5081d035e07a840a81ab03d41e440d181ea0ffa067c0f5064d033607a8198819703d417040c781ea0b7a061c0f50279029607a80a4817f) (q (ReplayFast.packedGroup 6 0x1643ee401980060c6a00bc1b90007000c024401583da130425f80c7194d004e07b870e801b105420e8469029d002606583ad076a03543404007857608bc02a8624800b010c001c00318be000c1698081000e125c2348003001200343f680130556005c001837b075e140c5cc80a1060a0aec00281e504860072006c003001202040038107002600ec00b800d1092058462c8887030100160028cb0800f001c00a85b10026122c249800901022d1438580e5021a0dc4060401580122122003c015000616e400340158072004a003c00306f60ebc00a800700320ebc00980090006278c00d82ab1722325410887ca800f001c00483af1722006400dc0130006278c00b8c04800f005400480130006001c00d89e3088a32141558c95023a0844208401b875e0066009848b092602841de40158012004c2458493010204342b580310031004e02f803a8013004c001801b00ea00cc00a8d37007a006c24980030466001c04082e3173203041548139175e00242a285410cd61a0c0b680ab04a6043c02986ef017100260408033002a34dc00180070552030400d848b092600f4053807f04a600240b6841f00e2325415589e300cd006e0198041005e001c00a803d007e00d4040832d0006011401b8499004211a40258d050035012e41a8008808b00cc0178007002a00f401f8035106a00240198007002a00f4017803f006a20d40018d0513c50106019802f000e005401e803f006a20d403e80810ade01da01ac23304aa1eec02b83db0a7a09e401a8096807f163c073402f8102319c019824f04a600fc017866a807f00cc03e8081065a005400180070f7603a429e803705b2152415a40098102002201ec003002609fa004c66f001100e6001861480670204083800300260b8c09c802f0d060db2017c00318bd005e040843900b20cd45cc8568802b000c16b802f0aca15ac21b8529002a005c245807b006213441d28250802f020400b4015805e10dc0018081002a0cb42d5823710cd005629480150aca15ac21b848b0062094464f8812806301f409a83ae805f10dc040802f0ebe041c07c84f8805f0204058402b85a20004169402986c20d7c079869c804f1a74012c08100720db436f89d0803b26ec0ae896a80370ce416c886c8027016c024400d810201b2002c13d111900060138025001a022c0028013097e030401580030c6a011423580a30322136c26080010036130c1a8401b800600ac027803f01160b3c000801b04ee189c0e58228803700ac027801b0c6a000460c83af12f20074107839b024d003600980270006001401280010182136c00640278a12009600981b9000e00940208d23010500960dc80c1012601a2009c013013a0092009c01300aa21241da8013800a004c0f882130e1d004e001802b009e006c01e808b0c6a004c028804a801b07c41098638800b10dc002816f18e20034012c08f0006010a006c005001a01bc0138055000e026c01281a4804f000c1bb4005804e02040068005086e12742348086804f003421b84910912130425f80cd07062d2432788c8801b02fc01380310ad61594017802901b60032018c027017e10dc638803108d2125c040802900a900c619c8078804f010405f808b086e31c423c8571028a038c182833303be024401984b9010213042448055017a05245a182bb0a72146c21f802707b6138401840338ae2041c086816a8063128458a8b0d068a0a2c3de402980621c6405f8c71086e0ce40148469035a0212018c0bf0006028c6388437060a0a742348cc5060216ac24e81ad030e0182014c08b18e2000c021830503be0aec6388033012e00c40144033825a077c15d86d709420462018c03108a500362b280410ad603b4006814d0ae210dc02a8081034e0f1409d804c800b02241da80890aca00142b58571086e05640018043006600a404a84ef013216ac0a7829d06b502662438bdd0191025621b8c1709fa052c14984a709a612ac43d40898a52147c140810080f310dc63d849d027e324a01cc1550092027c433402d816601e4016828100c600e468289eb011100e603c80b3087200b41408c7b097e04fc156402d80f202cc2608439005a148407f8038805b02cc5ff8079013210e415a802d001e341426084bf0176131404a81ed0ee902ee25f8439017612742338164817703040b98618813310e415a800f1a0a130425f824d042203c412480c10a92026420c8c7b17ce20ba04cc43905220ab203cc43900f20ab2044c08103e2084c35d83590fad01e606280b30102030c26084bf087205a40ac8d0500f2018c1e680fb13d613940f887d70d76022404c89d680f310e415a800f016602ec2a385410aca01e41098774818710e406182ac819f12fc06f844b01dd030e0598081098212fc21c82b50016031435e80df01ae12742a281630185031621c80b3098212fc062846900c6032608f83ae818b02cc04080c393d60d4205dc4c1097e10e424385d9017902ce19680b300da01ca00bc017020102ce0d98059069e0d6a054cd070045029e2d88b4501490276167808f80920152041c9d100d1019626489eb0d85014e1ee83e90a7e0d5c382404981020c1a018c0bb07b6045c024402998e226f44e282c700a600c428d8029060a0c240a289c2805300a44e284a1011e029c221808b1339014e4de82c701b2) (ReplayFast.packedGroup 4 0x1189a000a000c0050002000e1898026800300040014005804a06ca001c3950159000600280030002003c00385d10559001e0158000800b0004007800505a5000e00084390055000600580150002000c00385bb00260032003c491000e03046268081002216fc03580b68007000400b80010102000c00a8339097e164c1a68147025222ec0578008802f020419989eb0b250056000849100c627ac006c0810b250006436800d18f612a41a6813902823134002813300060002006c86d095202040328163001a12342d9854500ba0292009c4a9069a04e4626800307d50006000801e801f00ac040849100c627ac1f7400b81021212002c0290059000e00c8005001e000c0058335092202a40964003802e000c0d9400f802e000c0d98019000a002c24880a9066a0cc447c800f15f2221c009824d048e1afa007c4b9057627ac34d8b3d02f228ca005c0030032001400b8439036612fc00580011329002e00c800b05ae00640028003011a006400284390982033c039858d0a460ebc00681348017000c00c8005002e10e468282b50016003c0ba81710832319c63d80471a5e00540f14017802e31340394017802e006c00c8005000608cc198833509220d3c011812d11f202d200bc0170037000c00c80050352))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21078 : (runProg 6 (evenMask 217) (s21078,get4 s21078 0) p21078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h20 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h99 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4189 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4190 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4191 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4192 u20 20) u22 22) u84 84) u86 86)
  have u12 := (R (R (R (R (R Z4921 u20 20) u22 22) u76 76) u84 84) u86 86)
  have u42 := (R (R (R (R (R Z5201 u20 20) u22 22) u84 84) u86 86) u106 106)
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u44 := (R u48 (R u42 (R u12 Z2255 12) 42) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s21078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1308 18),Z7106,(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u127 (R u79 Z2446 79) 127),Z3506⟩,⟨⟨(R u15 Z320 15),Z6246,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1513,Z7432,Z1513,Z1513⟩,(R Z2777 u22 22),Z3860⟩,⟨⟨(R u79 Z646 79),Z6562,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1922 u97 97),(R (R (R Z7724 u44 44) u94 94) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u63 Z3024 63),Z5160⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z6853 u99 99) u116 116),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u42 Z2142 42),(R u63 (R Z3247 u47 47) 63),(R (R Z5339 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5956 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1376,(R (R Z7125 u94 94) u116 116),Z1376,Z1376⟩,Z2541,Z3616⟩,⟨⟨Z406,Z6301,Z406,Z406⟩,⟨(R u88 Z1650 88),(R Z7575 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u63 Z2824 63),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨Z704,Z6628,Z704,Z704⟩,⟨(R u40 Z1938 40),(R Z7759 u44 44),(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3101,(R (R (R (R Z5205 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u88 Z1161 88),(R Z6928 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R Z2236 u99 99),(R u63 Z3265 63),(R (R Z5371 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6054 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u12 Z1406 12),(R Z7166 u44 44),(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R u49 Z2597 49),Z3665⟩,⟨⟨(R u12 Z471 12),Z6436,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u40 Z1824 40),(R Z7647 u44 44),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u88 Z2900 88),Z4851⟩,⟨⟨(R u79 Z748 79),(R Z6713 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z7833 u44 44),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,(R u127 Z3151 127),(R (R Z5245 u20 20) u84 84)⟩,⟨⟨Z1242,(R (R Z6986 u70 70) u94 94),Z1242,Z1242⟩,Z2328,Z3318,(R (R Z5409 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6120,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1490,(R (R Z7348 u44 44) u94 94),Z1490,Z1490⟩,(R u49 Z2707 49),Z3764⟩,⟨⟨(R u15 Z531 15),(R Z6504 u94 94),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1879,(R (R Z7679 u44 44) u116 116),Z1879,Z1879⟩,Z2965,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z6818 u94 94),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,(R u48 (R u40 Z2045 40) 48),Z3200,(R (R Z5287 u20 20) u84 84)⟩,⟨⟨(R u18 Z1290 18),(R (R Z7022 u44 44) u70 70),(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u48 Z2352 48),Z3375,Z5563⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5786,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1324,Z7110,Z1324,Z1324⟩,(R u49 Z2510 49),Z3536⟩,⟨⟨(R u79 Z335 79),(R Z6258 u99 99),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7450 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2782,Z3868⟩,⟨⟨(R u79 Z657 79),(R Z6572 u99 99),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1926 40),(R Z7732 u94 94),(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u127 Z3045 127),Z5184⟩,⟨⟨Z1069,(R (R Z6875 u44 44) u116 116),Z1069,Z1069⟩,(R u42 Z2146 42),(R u127 Z3251 127),(R (R Z5346 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5996 u99 99),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1388,(R Z7132 u44 44),Z1388,Z1388⟩,(R u49 (R u18 Z2545 18) 49),Z3632⟩,⟨⟨(R u65 Z434 65),Z6312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1750,(R Z7623 u44 44),Z1750,Z1750⟩,(R u127 Z2840 127),(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R Z720 u94 94),Z6668,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1942,(R Z7763 u116 116),Z1942,Z1942⟩,Z3113,(R (R Z5224 u20 20) u84 84)⟩,⟨⟨(R u88 Z1217 88),(R (R Z6960 u70 70) u94 94),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2276,(R u63 Z3271 63),(R (R Z5379 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6068 u70 70) u99 99),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1424,Z7295,Z1424,Z1424⟩,(R u113 Z2635 113),Z3691⟩,⟨⟨(R u42 Z478 42),Z6454,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u40 Z1831 40),Z7651,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u49 Z2921 49),Z4867⟩,⟨⟨(R u79 Z753 79),(R Z6727 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z7841 u116 116),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u127 Z3162 127),(R (R Z5258 u20 20) u84 84)⟩,⟨⟨(R Z1260 u17 17),(R Z6993 u70 70),(R Z1260 u17 17),(R Z1260 u17 17)⟩,Z2338,Z3322,(R (R Z5417 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6132,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1494 u94 94),Z7358,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2732 113),Z3774⟩,⟨⟨(R u79 Z556 79),(R (R Z6524 u94 94) u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1896 u33 33),(R Z7685 u116 116),(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z2987,(R (R Z5077 u22 22) u86 86)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6826 u116 116),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,(R u48 (R u40 Z2050 40) 48),Z3211,(R (R Z5313 u22 22) u86 86)⟩,⟨⟨Z1294,(R (R Z7031 u70 70) u116 116),Z1294,Z1294⟩,(R u48 (R u42 Z2361 42) 48),Z3437,Z5654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5808,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z7116,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3557⟩,⟨⟨(R u79 Z344 79),(R Z6274 u44 44),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7463 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2793,Z3880⟩,⟨⟨Z669,(R (R Z6592 u99 99) u116 116),Z669,Z669⟩,⟨Z1930,(R Z7743 u44 44),Z1930,Z1930⟩,(R u127 Z3056 127),(R (R (R (R Z5195 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R (R Z6890 u70 70) u94 94),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u42 Z2156 42),(R u127 Z3255 127),(R (R Z5360 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,Z6016,Z88,Z88⟩,⟨Z1393,(R Z7143 u99 99),Z1393,Z1393⟩,(R u49 Z2549 49),Z3641⟩,⟨⟨(R u65 Z446 65),Z6344,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1761 u97 97),(R Z7637 u94 94),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u127 Z2849 127),(R (R Z4789 u22 22) u86 86)⟩,⟨⟨(R u15 Z731 15),(R Z6684 u44 44),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1956,(R (R Z7787 u44 44) u99 99),Z1956,Z1956⟩,Z3120,(R (R Z5229 u20 20) u84 84)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6974 u70 70),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R (R Z2292 u76 76) u106 106),(R u127 Z3291 127),(R (R Z5385 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z6084 u44 44) u70 70),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1444 u76 76) u84 84),Z7333,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2668,Z3733⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6474 u44 44),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z7659 u99 99),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,(R u113 Z2946 113),Z4878⟩,⟨⟨(R u79 Z786 79),(R Z6737 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u48 (R u40 Z2032 40) 48),(R u127 Z3166 127),(R (R Z5266 u20 20) u84 84)⟩,⟨⟨Z1267,(R (R Z7005 u70 70) u99 99),Z1267,Z1267⟩,Z2342,Z3327,Z5540⟩⟩,⟨⟨⟨Z262,(R Z6152 u44 44),Z262,Z262⟩,⟨Z1499,(R Z7392 u116 116),Z1499,Z1499⟩,(R u113 Z2743 113),Z3800⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z6538,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1906,(R (R Z7692 u44 44) u94 94),Z1906,Z1906⟩,Z3002,(R (R Z5085 u22 22) u86 86)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z6834 u44 44) u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u42 Z2093 42),Z3220,(R (R Z5328 u22 22) u86 86)⟩,⟨⟨Z1298,Z7062,Z1298,Z1298⟩,Z2384,Z3465,Z5714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1369,(R Z7120 u94 94),Z1369,Z1369⟩,(R u113 Z2530 113),Z3589⟩,⟨⟨(R u40 Z366 40),Z6288,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1628 u24 24),(R Z7567 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2802 u86 86),Z4762⟩,⟨⟨Z690,(R Z6612 u44 44),Z690,Z690⟩,⟨Z1934,(R Z7754 u44 44),Z1934,Z1934⟩,(R u127 Z3063 127),(R (R (R (R Z5199 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6898 u70 70) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R (R Z2212 u44 44) u47 47),(R u127 Z3259 127),(R (R Z5365 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6030 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1398,(R Z7160 u116 116),Z1398,Z1398⟩,(R u113 Z2573 113),Z3649⟩,⟨⟨(R u65 Z452 65),(R Z6408 u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1789 u33 33),(R Z7642 u94 94),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2859,Z4815⟩,⟨⟨(R u79 Z744 79),Z6700,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z7809 u44 44) u116 116),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3124,(R (R Z5236 u20 20) u84 84)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6980 u70 70),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2300,(R u127 Z3297 127),(R (R Z5392 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z6098 u70 70),Z194,Z194⟩,⟨Z1452,Z7339,Z1452,Z1452⟩,Z2700,Z3759⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6488,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7673 u44 44),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u113 Z2955 113),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),Z6746,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,(R u48 (R u40 Z2039 40) 48),Z3195,(R (R Z5274 u20 20) u84 84)⟩,⟨⟨(R Z1285 u81 81),(R (R Z7011 u44 44) u70 70),(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2347,Z3357,Z5554⟩⟩,⟨⟨⟨(R Z271 u22 22),Z6168,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1506,(R Z7425 u99 99),Z1506,Z1506⟩,Z2753,Z3817⟩,⟨⟨(R u15 Z621 15),(R Z6552 u44 44),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1917,(R (R Z7701 u94 94) u99 99),Z1917,Z1917⟩,(R Z3012 u106 106),Z5139⟩,⟨⟨(R Z969 u81 81),(R Z6839 u99 99),(R Z969 u81 81),(R Z969 u81 81)⟩,(R (R Z2133 u97 97) u106 106),(R Z3227 u94 94),(R (R Z5334 u22 22) u86 86)⟩,⟨⟨Z1304,Z7074,Z1304,Z1304⟩,(R (R Z2397 u106 106) u112 112),Z3493,Z5729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1311,(R Z7107 u94 94),Z1311,Z1311⟩,(R u127 (R u79 Z2447 79) 127),Z3517⟩,⟨⟨(R u79 Z328 79),(R Z6250 u94 94),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1516,(R (R Z7435 u94 94) u99 99),Z1516,Z1516⟩,(R Z2778 u22 22),Z3861⟩,⟨⟨(R u79 Z647 79),Z6564,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1923 u97 97),(R (R Z7725 u44 44) u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3025 63),Z5164⟩,⟨⟨Z1063,(R Z6855 u99 99),Z1063,Z1063⟩,(R u42 Z2143 42),(R u127 Z3248 127),(R (R Z5341 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5960,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1381,(R Z7126 u94 94),Z1381,Z1381⟩,(R u49 Z2542 49),Z3618⟩,⟨⟨(R u1 Z414 1),Z6302,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1655 u94 94),Z7577,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u63 Z2826 63),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨Z710,(R Z6656 u44 44),Z710,Z710⟩,⟨(R u40 Z1939 40),(R (R Z7760 u44 44) u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3107,(R (R (R (R Z5206 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u88 Z1162 88),(R Z6934 u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R Z2237 u99 99),(R u63 (R u48 Z3267 48) 63),(R (R Z5372 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6060 u70 70) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u12 Z1410 12),Z7169,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u49 Z2598 49),Z3668⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z6444,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u40 Z1825 40),Z7648,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R Z2906 u104 104) u116 116),Z4859⟩,⟨⟨(R u79 Z749 79),(R Z6719 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z7835 u44 44),Z1977,Z1977⟩,(R u127 Z3152 127),(R (R Z5249 u20 20) u84 84)⟩,⟨⟨Z1247,(R (R Z6988 u70 70) u94 94),Z1247,Z1247⟩,Z2329,Z3319,(R (R Z5411 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6124,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1491,(R Z7349 u94 94),Z1491,Z1491⟩,(R u49 Z2719 49),Z3765⟩,⟨⟨(R u79 Z550 79),(R Z6512 u94 94),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1887,(R Z7680 u44 44),Z1887,Z1887⟩,(R u42 Z2977 42),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z917,Z6819,Z917,Z917⟩,(R u48 (R u40 Z2047 40) 48),Z3201,(R (R Z5289 u20 20) u84 84)⟩,⟨⟨Z1291,(R (R Z7027 u44 44) u70 70),Z1291,Z1291⟩,(R u42 Z2355 42),Z3378,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5791,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1330,Z7112,Z1330,Z1330⟩,(R u49 Z2514 49),Z3539⟩,⟨⟨(R u79 Z340 79),(R Z6260 u99 99),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7453 u99 99),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2787,Z3874⟩,⟨⟨(R u79 Z658 79),(R Z6580 u99 99),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1927 40),(R (R Z7736 u44 44) u99 99),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u127 Z3049 127),Z5186⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6878 u116 116),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u42 Z2153 42),(R u127 Z3252 127),(R (R Z5352 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6000,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1389,Z7133,Z1389,Z1389⟩,(R u49 Z2546 49),Z3633⟩,⟨⟨(R u65 Z437 65),(R Z6316 u99 99),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1751,Z7629,Z1751,Z1751⟩,(R u127 Z2841 127),(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6672,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1943,Z7764,Z1943,Z1943⟩,Z3116,(R (R Z5225 u20 20) u84 84)⟩,⟨⟨(R u88 Z1218 88),(R (R Z6971 u70 70) u94 94),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R (R Z2289 u106 106) u112 112),(R u63 (R u48 Z3272 48) 63),(R (R Z5381 u22 22) u86 86)⟩⟩,⟨⟨⟨Z174,(R Z6072 u70 70),Z174,Z174⟩,⟨Z1427,Z7299,Z1427,Z1427⟩,(R (R Z2645 u99 99) u116 116),Z3710⟩,⟨⟨Z491,Z6456,Z491,Z491⟩,⟨Z1834,(R (R Z7655 u44 44) u99 99),Z1834,Z1834⟩,(R u49 Z2932 49),Z4868⟩,⟨⟨(R u79 Z754 79),(R (R Z6728 u70 70) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),(R (R Z7843 u44 44) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3163 127),(R (R Z5259 u20 20) u84 84)⟩,⟨⟨Z1262,(R (R Z6996 u44 44) u70 70),Z1262,Z1262⟩,Z2339,Z3324,Z5510⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6136 u99 99),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1495 u94 94),Z7361,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2733 113),Z3793⟩,⟨⟨(R u79 Z557 79),(R Z6528 u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1899,(R Z7686 u116 116),Z1899,Z1899⟩,Z2992,(R (R Z5078 u22 22) u86 86)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6828,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u40 Z2053 40),Z3214,(R (R Z5314 u22 22) u86 86)⟩,⟨⟨Z1295,(R Z7032 u70 70),Z1295,Z1295⟩,(R u48 Z2364 48),Z3452,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z7117,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,(R u113 Z2525 113),Z3559⟩,⟨⟨(R u79 Z346 79),Z6278,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7465 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2796,Z3881⟩,⟨⟨Z671,(R Z6596 u99 99),Z671,Z671⟩,⟨Z1931,Z7744,Z1931,Z1931⟩,(R u127 Z3057 127),(R (R (R (R Z5196 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R Z1075 u81 81),(R Z6891 u70 70),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R (R u42 Z2157 42) u44 44),(R u127 Z3256 127),(R (R Z5362 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6020 u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1394,Z7148,Z1394,Z1394⟩,(R u49 (R u18 Z2550 18) 49),Z3642⟩,⟨⟨(R u65 Z447 65),Z6348,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z7638 u44 44) u94 94),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u127 Z2850 127),(R (R Z4790 u22 22) u86 86)⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R Z6688 u44 44),(R (R (R u15 Z741 15) u16 16) u47 47),(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨Z1958,(R (R (R Z7788 u44 44) u99 99) u116 116),Z1958,Z1958⟩,(R Z3121 u116 116),(R (R Z5232 u20 20) u84 84)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z6977 u44 44) u70 70),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R (R Z2293 u76 76) u112 112),(R u127 Z3292 127),(R (R Z5387 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z6088 u70 70),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7334 u99 99),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2670 u20 20),Z3735⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6476 u44 44),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z7662 u44 44),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R u113 Z2947 113),Z4880⟩,⟨⟨(R u79 Z787 79),Z6738,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u40 Z2033 40),Z3175,(R (R Z5267 u20 20) u84 84)⟩,⟨⟨Z1268,(R (R (R Z7006 u70 70) u99 99) u116 116),Z1268,Z1268⟩,Z2343,Z3328,Z5543⟩⟩,⟨⟨⟨(R Z268 u22 22),Z6156,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1501,Z7411,Z1501,Z1501⟩,(R u113 Z2744 113),Z3810⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6540,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1907,(R Z7693 u94 94),Z1907,Z1907⟩,Z3004,(R (R Z5087 u22 22) u86 86)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6835 u94 94),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,Z2095,Z3224,(R (R Z5329 u22 22) u86 86)⟩,⟨⟨(R u18 Z1299 18),Z7067,(R u18 Z1299 18),(R u18 Z1299 18)⟩,Z2394,Z3488,Z5717⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1370,(R Z7122 u94 94),Z1370,Z1370⟩,(R u113 Z2531 113),Z3593⟩,⟨⟨(R u88 Z385 88),Z6290,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1630 u16 16) u24 24),Z7568,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R Z2803 u86 86),Z4763⟩,⟨⟨Z691,Z6616,Z691,Z691⟩,⟨(R u40 Z1935 40),Z7755,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3071,(R (R (R (R Z5200 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u88 Z1156 88),(R Z6920 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2218,(R u127 Z3260 127),(R (R Z5367 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6032 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u12 Z1400 12),Z7162,(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u113 Z2575 113),Z3651⟩,⟨⟨Z459,Z6410,Z459,Z459⟩,⟨Z1818,(R Z7643 u99 99),Z1818,Z1818⟩,(R u40 Z2871 40),Z4817⟩,⟨⟨(R u79 Z745 79),(R Z6704 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z7810 u44 44),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,(R u63 Z3127 63),(R (R Z5238 u20 20) u84 84)⟩,⟨⟨Z1235,(R Z6981 u70 70),Z1235,Z1235⟩,(R Z2318 u47 47),(R u127 Z3299 127),(R (R Z5394 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6100 u70 70),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1455,(R Z7340 u116 116),Z1455,Z1455⟩,(R u49 Z2701 49),Z3760⟩,⟨⟨Z512,(R Z6494 u94 94),Z512,Z512⟩,⟨Z1871,Z7674,Z1871,Z1871⟩,(R u113 Z2956 113),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),Z6767,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,(R u40 Z2040 40),Z3197,(R (R Z5277 u20 20) u84 84)⟩,⟨⟨(R Z1286 u81 81),(R Z7012 u70 70),(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z2348,Z3359,Z5556⟩⟩,⟨⟨⟨(R Z272 u22 22),Z6234,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1507,Z7426,Z1507,Z1507⟩,Z2767,Z3823⟩,⟨⟨(R u15 Z622 15),Z6556,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1918 u97 97),(R (R (R Z7702 u94 94) u99 99) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3013,Z5145⟩,⟨⟨Z1023,Z6844,Z1023,Z1023⟩,(R (R Z2134 u97 97) u106 106),(R Z3228 u94 94),(R (R Z5335 u22 22) u86 86)⟩,⟨⟨(R u18 Z1305 18),(R Z7079 u116 116),(R u18 Z1305 18),(R u18 Z1305 18)⟩,(R Z2399 u106 106),Z3495,Z5751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5766,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1317,Z7108,Z1317,Z1317⟩,(R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48),Z3521⟩,⟨⟨(R u79 Z331 79),Z6254,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1519,(R Z7436 u94 94),Z1519,Z1519⟩,(R Z2779 u22 22),Z3863⟩,⟨⟨(R u79 Z648 79),Z6566,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1924,(R (R Z7727 u94 94) u116 116),Z1924,Z1924⟩,(R u63 Z3036 63),Z5167⟩,⟨⟨Z1064,(R Z6860 u116 116),Z1064,Z1064⟩,(R u42 Z2144 42),(R u127 Z3249 127),(R (R Z5343 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5966,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1382,(R Z7127 u94 94),Z1382,Z1382⟩,(R u49 Z2543 49),Z3619⟩,⟨⟨(R u1 Z415 1),(R Z6308 u94 94),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1712,(R Z7584 u94 94),Z1712,Z1712⟩,(R u127 Z2834 127),(R (R Z4774 u20 20) u84 84)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6660,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u40 Z1940 40),(R Z7761 u44 44),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3109,(R (R (R (R Z5207 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z1181,(R Z6938 u70 70),Z1181,Z1181⟩,(R Z2240 u99 99),(R u63 Z3268 63),(R (R Z5373 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6062 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u12 Z1413 12),(R Z7170 u116 116),(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u49 Z2610 49),Z3670⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z6448,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨Z1828,(R Z7649 u116 116),Z1828,Z1828⟩,Z2912,Z4860⟩,⟨⟨(R u79 Z750 79),(R (R Z6720 u70 70) u94 94),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1978 40),(R Z7836 u44 44),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3153 127),(R (R Z5250 u20 20) u84 84)⟩,⟨⟨Z1248,(R (R (R Z6989 u70 70) u94 94) u116 116),Z1248,Z1248⟩,Z2330,Z3320,(R (R Z5415 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6128 u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1492,(R Z7351 u94 94),Z1492,Z1492⟩,(R u113 Z2727 113),Z3771⟩,⟨⟨(R u79 Z551 79),(R (R Z6516 u44 44) u94 94),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1893 u33 33),(R Z7681 u44 44),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u42 Z2981 42),(R (R Z5074 u22 22) u86 86)⟩,⟨⟨Z934,(R Z6820 u99 99),Z934,Z934⟩,(R u48 (R u40 Z2048 40) 48),Z3208,(R (R Z5310 u20 20) u84 84)⟩,⟨⟨Z1292,(R (R (R Z7028 u44 44) u70 70) u116 116),Z1292,Z1292⟩,(R u48 (R u42 Z2359 42) 48),Z3380,Z5611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z7113 u44 44),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,(R u49 Z2515 49),Z3542⟩,⟨⟨(R u79 Z341 79),Z6262,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7457 u99 99),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2790,Z3875⟩,⟨⟨(R u79 Z659 79),(R (R Z6584 u44 44) u99 99),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1928 40),(R (R Z7738 u99 99) u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 Z3050 127),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6881 u116 116),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u42 Z2154 42),(R u127 Z3253 127),(R (R Z5354 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6008,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,(R Z7134 u116 116),Z1390,Z1390⟩,(R u49 Z2547 49),Z3635⟩,⟨⟨(R u65 Z440 65),(R Z6332 u44 44),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z7633 u94 94),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u127 Z2846 127),(R (R Z4785 u22 22) u86 86)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z6676 u44 44),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1944,Z7765,Z1944,Z1944⟩,(R Z3118 u116 116),(R (R Z5226 u20 20) u84 84)⟩,⟨⟨(R u88 Z1228 88),(R Z6972 u70 70),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),(R u63 Z3273 63),(R (R Z5382 u22 22) u86 86)⟩⟩,⟨⟨⟨Z180,(R Z6078 u70 70),Z180,Z180⟩,⟨Z1433,Z7320,Z1433,Z1433⟩,Z2658,Z3718⟩,⟨⟨Z502,(R Z6460 u99 99),Z502,Z502⟩,⟨(R u40 Z1837 40),(R Z7656 u99 99),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2940 113),Z4873⟩,⟨⟨(R u79 Z755 79),(R Z6729 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R Z7846 u44 44) u116 116),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R u127 Z3164 127),(R (R Z5260 u20 20) u84 84)⟩,⟨⟨Z1264,(R Z6997 u70 70),Z1264,Z1264⟩,Z2340,Z3325,Z5519⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6140,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1496 u94 94),Z7387,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2738 113),Z3794⟩,⟨⟨(R Z562 u76 76),(R Z6532 u94 94),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1901,(R (R Z7688 u94 94) u99 99),Z1901,Z1901⟩,Z2995,(R (R Z5079 u22 22) u86 86)⟩,⟨⟨Z961,(R Z6829 u94 94),Z961,Z961⟩,Z2083,Z3215,(R (R Z5316 u22 22) u86 86)⟩,⟨⟨(R u18 Z1296 18),(R (R Z7034 u70 70) u116 116),(R u18 Z1296 18),(R u18 Z1296 18)⟩,Z2382,Z3458,Z5708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5815,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,(R Z7118 u94 94),Z1341,Z1341⟩,(R u113 Z2526 113),Z3560⟩,⟨⟨Z349,(R Z6282 u116 116),Z349,Z349⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7467,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2800,Z3885⟩,⟨⟨Z688,(R Z6600 u99 99),Z688,Z688⟩,⟨Z1932,(R Z7745 u116 116),Z1932,Z1932⟩,(R u127 Z3061 127),(R (R (R (R Z5197 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z1129,(R Z6895 u70 70),Z1129,Z1129⟩,(R (R u42 Z2159 42) u44 44),(R u127 Z3257 127),(R (R Z5363 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1395,(R Z7158 u44 44),Z1395,Z1395⟩,(R u49 (R u18 Z2551 18) 49),Z3644⟩,⟨⟨(R u65 Z449 65),Z6402,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7639 u94 94),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u127 Z2852 127),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z6692 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1967,(R (R Z7795 u99 99) u116 116),Z1967,Z1967⟩,(R Z3122 u116 116),(R (R Z5234 u20 20) u84 84)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z6978 u70 70),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),(R u127 Z3294 127),(R (R Z5388 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z6092 u70 70) u116 116),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1446 u76 76) u84 84),Z7335,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R Z2671 u20 20),Z3756⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6480,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z7664 u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u113 Z2952 113),Z4882⟩,⟨⟨(R u79 Z792 79),Z6744,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u48 (R u40 Z2035 40) 48),Z3177,(R (R Z5268 u20 20) u84 84)⟩,⟨⟨(R Z1282 u81 81),(R (R Z7007 u70 70) u99 99),(R Z1282 u81 81),(R Z1282 u81 81)⟩,Z2344,Z3351,Z5548⟩⟩,⟨⟨⟨Z269,(R Z6160 u116 116),Z269,Z269⟩,⟨Z1503,(R Z7423 u94 94),Z1503,Z1503⟩,(R u113 Z2745 113),Z3813⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z6546,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1912,(R (R Z7694 u94 94) u116 116),Z1912,Z1912⟩,Z3006,Z5104⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z6836 u94 94) u116 116),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R (R Z2130 u97 97) u106 106),(R Z3225 u94 94),(R (R Z5331 u22 22) u86 86)⟩,⟨⟨(R u18 Z1302 18),Z7070,(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R (R Z2395 u106 106) u112 112),Z3489,Z5722⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5835,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1371,(R (R Z7123 u44 44) u94 94),Z1371,Z1371⟩,(R u113 Z2534 113),Z3613⟩,⟨⟨(R u88 Z396 88),Z6292,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1631 u16 16) u24 24),Z7570,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R Z2804 u86 86),(R (R (R (R Z4768 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R Z694 u16 16),(R Z6620 u116 116),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u40 Z1936 40),(R Z7756 u116 116),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z3094 u44 44),(R (R (R (R Z5202 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u88 Z1158 88),(R (R Z6921 u70 70) u94 94),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2219,(R u127 Z3261 127),(R (R Z5368 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6038 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1401,(R Z7163 u44 44),Z1401,Z1401⟩,(R (R Z2593 u82 82) u116 116),Z3661⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z6412,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u40 Z1819 40),Z7644,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u40 Z2876 40),Z4849⟩,⟨⟨(R u79 Z746 79),(R Z6708 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z7812 u116 116),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R u63 Z3128 63),(R (R Z5239 u20 20) u84 84)⟩,⟨⟨Z1236,(R (R Z6982 u70 70) u94 94),Z1236,Z1236⟩,Z2326,(R Z3316 u112 112),(R (R Z5396 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6106,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1470,Z7342,Z1470,Z1470⟩,(R u49 Z2705 49),Z3762⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z6496 u94 94),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1873,Z7677,Z1873,Z1873⟩,(R u113 Z2958 113),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z6785,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,(R u48 (R u40 Z2041 40) 48),Z3198,(R (R Z5282 u20 20) u84 84)⟩,⟨⟨(R Z1287 u81 81),(R Z7014 u70 70),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u48 (R u42 Z2349 42) 48),Z3372,Z5558⟩⟩,⟨⟨⟨(R Z273 u22 22),Z6242,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1510,(R Z7429 u44 44),Z1510,Z1510⟩,(R Z2775 u22 22),Z3847⟩,⟨⟨(R u15 Z634 15),(R Z6558 u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1919 u97 97),(R (R Z7718 u44 44) u94 94),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R Z3015 u106 106),Z5149⟩,⟨⟨Z1038,(R Z6845 u116 116),Z1038,Z1038⟩,(R Z2135 u97 97),(R Z3229 u94 94),(R (R Z5337 u22 22) u86 86)⟩,⟨⟨(R u18 Z1306 18),Z7095,(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R (R Z2400 u106 106) u112 112),Z3496,Z5753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1318,(R Z7109 u99 99),Z1318,Z1318⟩,(R u49 Z2509 49),Z3524⟩,⟨⟨(R u79 Z334 79),Z6256,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7445,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2781,Z3866⟩,⟨⟨(R u79 Z656 79),Z6568,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1925 40),(R Z7729 u94 94),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u63 Z3037 63),Z5169⟩,⟨⟨Z1065,Z6862,Z1065,Z1065⟩,(R u42 Z2145 42),(R u127 Z3250 127),(R (R Z5344 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5992,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1387,Z7131,Z1387,Z1387⟩,(R u49 Z2544 49),Z3620⟩,⟨⟨(R u1 Z426 1),Z6310,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1735 u33 33),(R Z7587 u94 94),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u127 Z2837 127),(R (R Z4775 u20 20) u84 84)⟩,⟨⟨(R Z719 u70 70),(R Z6664 u116 116),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1941,(R Z7762 u44 44),Z1941,Z1941⟩,Z3110,(R (R Z5222 u20 20) u84 84)⟩,⟨⟨(R u88 Z1216 88),(R Z6959 u70 70),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R Z2241 u99 99),(R u63 (R u48 Z3270 48) 63),(R (R Z5374 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R Z6064 u70 70),Z141,Z141⟩,⟨Z1421,(R Z7171 u116 116),Z1421,Z1421⟩,(R u113 Z2633 113),Z3690⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z6452 u94 94),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u40 Z1830 40),Z7650,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u49 Z2920 49),Z4865⟩,⟨⟨(R u79 Z751 79),(R Z6721 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2024 u99 99) u104 104),Z7839,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u127 Z3154 127),(R (R Z5255 u20 20) u84 84)⟩,⟨⟨(R Z1259 u17 17),(R (R Z6990 u70 70) u94 94),(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2331,Z3321,(R (R Z5416 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6130,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1493,Z7356,Z1493,Z1493⟩,(R u113 Z2731 113),Z3773⟩,⟨⟨(R u79 Z555 79),(R Z6520 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1894 u33 33),Z7684,(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u42 Z2984 42),(R (R Z5076 u22 22) u86 86)⟩,⟨⟨Z935,(R Z6824 u44 44),Z935,Z935⟩,(R u40 Z2049 40),Z3209,(R (R Z5311 u20 20) u84 84)⟩,⟨⟨(R u18 Z1293 18),(R (R Z7029 u44 44) u70 70),(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R u48 (R u42 Z2360 42) 48),Z3434,Z5640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5804,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z7115 u116 116),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u49 Z2518 49),Z3553⟩,⟨⟨(R u79 Z343 79),Z6270,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7458 u99 99) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2791,Z3879⟩,⟨⟨(R u79 Z660 79),(R Z6588 u99 99),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1929,(R Z7740 u99 99),Z1929,Z1929⟩,(R u127 Z3051 127),(R (R (R (R Z5194 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6889 u70 70),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u42 Z2155 42),(R u127 Z3254 127),(R (R Z5358 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6012 u44 44),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,Z7136,Z1392,Z1392⟩,(R u49 (R u18 Z2548 18) 49),Z3639⟩,⟨⟨(R u65 Z441 65),Z6336,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z7635 u94 94),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u127 Z2847 127),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z6680 u44 44) u116 116),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1955,(R Z7767 u116 116),Z1955,Z1955⟩,(R Z3119 u116 116),(R (R Z5227 u20 20) u84 84)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z6973 u70 70) u99 99),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),(R u63 (R u48 Z3274 48) 63),(R (R Z5384 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z6080 u70 70),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z7332 u94 94),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2664,Z3719⟩,⟨⟨(R Z506 u76 76),Z6472,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1859,(R (R Z7657 u99 99) u116 116),Z1859,Z1859⟩,(R u113 Z2943 113),Z4877⟩,⟨⟨(R u79 Z757 79),Z6736,(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2029 u99 99),(R u127 Z3165 127),(R (R Z5263 u20 20) u84 84)⟩,⟨⟨Z1265,(R Z6999 u70 70),Z1265,Z1265⟩,Z2341,Z3326,Z5533⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6148,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1497 u94 94),(R Z7388 u44 44),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2739 113),Z3799⟩,⟨⟨(R u12 Z579 12),(R Z6536 u99 99),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1905,(R Z7691 u94 94),Z1905,Z1905⟩,Z2998,(R (R Z5083 u22 22) u86 86)⟩,⟨⟨Z962,(R (R Z6830 u94 94) u99 99),Z962,Z962⟩,(R u42 Z2084 42),Z3217,(R (R Z5327 u22 22) u86 86)⟩,⟨⟨(R u18 Z1297 18),Z7058,(R u18 Z1297 18),(R u18 Z1297 18)⟩,Z2383,Z3460,Z5709⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5816,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1343,(R (R Z7119 u94 94) u99 99),Z1343,Z1343⟩,(R u113 Z2527 113),Z3566⟩,⟨⟨Z353,Z6286,Z353,Z353⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7479 u44 44),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R Z2801 u86 86),Z4758⟩,⟨⟨Z689,Z6608,Z689,Z689⟩,⟨Z1933,Z7746,Z1933,Z1933⟩,(R u127 Z3062 127),(R (R (R (R Z5198 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6896 u44 44) u70 70),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2189,(R u127 Z3258 127),(R (R Z5364 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6028,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u12 Z1397 12),Z7159,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u113 Z2572 113),Z3645⟩,⟨⟨(R u65 Z450 65),Z6404,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1788 u33 33),(R (R Z7640 u94 94) u116 116),(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2855,(R (R Z4796 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),Z6696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1971 u104 104),(R Z7808 u44 44),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3123 u116 116),(R (R Z5235 u20 20) u84 84)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z6979 u70 70) u116 116),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2295,(R u127 Z3295 127),(R (R Z5389 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z6096 u70 70),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1447,(R Z7338 u44 44),Z1447,Z1447⟩,(R Z2673 u20 20),Z3758⟩,⟨⟨(R Z510 u106 106),(R Z6484 u116 116),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z7666,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,(R u113 Z2953 113),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6745 u116 116),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u48 (R u40 Z2038 40) 48),Z3194,(R (R Z5269 u20 20) u84 84)⟩,⟨⟨(R Z1283 u81 81),(R (R Z7008 u70 70) u99 99),(R Z1283 u81 81),(R Z1283 u81 81)⟩,Z2345,Z3352,Z5551⟩⟩,⟨⟨⟨(R Z270 u22 22),Z6164,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1504,Z7424,Z1504,Z1504⟩,Z2750,Z3816⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6548,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1913,(R Z7695 u94 94),Z1913,Z1913⟩,Z3009,Z5129⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6837 u94 94),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R (R Z2131 u97 97) u106 106),(R Z3226 u94 94),(R (R Z5332 u22 22) u86 86)⟩,⟨⟨(R u18 Z1303 18),(R Z7071 u94 94),(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R (R Z2396 u106 106) u112 112),Z3491,Z5724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5914,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1375,(R Z7124 u94 94),Z1375,Z1375⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3614⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6300,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u88 Z1649 88),(R Z7573 u44 44),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z2805 u86 86),(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R Z695 u16 16),Z6624,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u40 Z1937 40),Z7758,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3100,(R (R (R (R Z5203 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u88 Z1159 88),(R (R Z6923 u70 70) u99 99),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2225,(R u127 Z3263 127),(R (R Z5370 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6040 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u12 Z1404 12),(R Z7165 u44 44),(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2594,Z3663⟩,⟨⟨Z465,(R Z6416 u99 99),Z465,Z465⟩,⟨Z1821,Z7646,Z1821,Z1821⟩,(R u88 Z2889 88),Z4850⟩,⟨⟨(R u79 Z747 79),Z6712,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1975 u70 70),Z7813,(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R u63 Z3140 63),(R (R Z5244 u20 20) u84 84)⟩,⟨⟨Z1238,(R (R (R Z6983 u70 70) u94 94) u99 99),Z1238,Z1238⟩,Z2327,Z3317,(R (R Z5405 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6112,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1471,(R (R Z7344 u94 94) u99 99),Z1471,Z1471⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z6500 u94 94) u99 99),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1874,(R Z7678 u44 44),Z1874,Z1874⟩,Z2961,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z6790 u116 116),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,(R u48 (R u40 Z2044 40) 48),Z3199,(R (R Z5283 u20 20) u84 84)⟩,⟨⟨Z1288,(R Z7015 u70 70),Z1288,Z1288⟩,(R u48 Z2351 48),Z3373,Z5561⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6245,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1512,(R Z7431 u116 116),Z1512,Z1512⟩,(R Z2776 u22 22),Z3854⟩,⟨⟨(R u79 Z645 79),(R Z6560 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1920 u97 97),(R (R Z7723 u44 44) u94 94),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z3016 u106 106),Z5154⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z6851 u44 44) u99 99),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u42 Z2141 42),(R u63 Z3237 63),(R (R Z5338 u22 22) u86 86)⟩,⟨⟨Z1307,(R Z7096 u94 94),Z1307,Z1307⟩,(R u127 (R u79 Z2443 79) 127),Z3498,Z5758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21078 ok21078)
