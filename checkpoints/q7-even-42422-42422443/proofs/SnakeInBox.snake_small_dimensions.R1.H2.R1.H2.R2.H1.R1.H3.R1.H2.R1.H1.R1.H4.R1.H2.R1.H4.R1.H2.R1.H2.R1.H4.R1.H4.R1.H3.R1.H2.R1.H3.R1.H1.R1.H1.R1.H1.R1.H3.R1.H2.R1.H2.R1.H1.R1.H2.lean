import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s37320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 6979813388) (lf 57349)) (node (lf 7046766631) (lf 105564055928896) (lf 9002956971651933814852) (lf 7046766631)) (node (lf 110514274869385) (lf 1134992876326469660) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1117010363386036310) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 3424599) (lf 1098959680723976212) (lf 110510650499205)) (node (lf 102816619585683) (lf 810727101253877776) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583948877) (lf 138546787237928) (lf 7583948877) (lf 7583948877)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 89619862257680) (lf 7231952432688632627242) (lf 46731190542357)) (node (lf 66524816023607) (lf 138546786926616) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441649815) (lf 864791191529979958) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 122610042863704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663780156267462668) (lf 117660831105064) (lf 8707746009480191049784) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 138546787287064) (lf 1564855) (lf 1564855)) (node (lf 8389369941) (lf 1135012667535818816) (lf 8389369941) (lf 8389369941)) (node (lf 2105591) (lf 891787499989942280) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3309875) (lf 990902974870536204) (lf 1597579)) (node (lf 129205167022219) (lf 112163273179212) (lf 9003002008747719229510) (lf 129205167022219)) (node (lf 99740291179273090748661770) (lf 864790088797028392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820872) (lf 1004413776705437704) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 909820593553129611) (lf 3162467) (lf 8117513229723985657876) (lf 909820593553129611)) (node (lf 4094107701) (lf 7527172381168909221904) (lf 4094107701) (lf 4094107701)) (node (lf 63227757764691) (lf 95663149400110) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 1062972119552196658) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 13086916632) (lf 882798992432857130) (lf 1237015)) (node (lf 136901614297269) (lf 1135006070465789976) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901719) (lf 963870383332311094) (lf 8120901719) (lf 8120901719)) (node (lf 1121531563521802424) (lf 74773770108936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1319067) (lf 107214061338670) (lf 972878681561825336) (lf 1319067)) (node (lf 1630403) (lf 85767544438812) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 981894675970031688) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 945837291111350284) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 747678906030800916) (lf 13221568645)) (node (lf 1351139265865924620) (lf 119857706909780) (lf 9003002015344788996178) (lf 1351139265865924620)) (node (lf 51132458688581) (lf 864793387331960872) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 122609640030220) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3178869) (lf 8707628905994274553894) (lf 11745222795)) (node (lf 134152566751380) (lf 963849490866536464) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133264076883) (lf 7527136372163099492404) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641205941) (lf 122609640030268) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 48932092846089) (lf 837759151358033948) (lf 828760194950823986) (lf 48932092846089)) (node (lf 138001260044443) (lf 1135009369000722456) (lf 138001260044443) (lf 138001260044443)) (node (lf 136354006221000) (lf 9298059835337991585850) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250171) (lf 8707610875103090622472) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346525) (lf 107214464221236) (lf 1062958370958917692) (lf 4362346525)) (node (lf 47834057990151) (lf 7084387479601361141788) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 963882476215369804) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1098969576328445964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 9002812830075578630164) (lf 13355835527)) (node (lf 1573038) (lf 138551552344176) (lf 1573038) (lf 1573038)) (node (lf 121509793849541) (lf 109956397858856) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135037413930598604) (lf 1099000914557960212) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10403094675) (lf 3539325) (lf 1062940778772791334) (lf 10403094675)) (node (lf 100617327796375) (lf 85769423388696) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 98961684283444) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 1004421477447696454) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 95668450738216) (lf 1098976173398753330) (lf 14698111123)) (node (lf 4362575925) (lf 1135017065582231576) (lf 4362575925) (lf 4362575925)) (node (lf 120410684874907) (lf 9298059838636526469184) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 8707691939896383438856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 1135014320695902262) (lf 1099008059235991612) (lf 1368103)) (node (lf 5973286983) (lf 900805692616146972) (lf 5973286983) (lf 5973286983)) (node (lf 860261) (lf 117655261069390) (lf 860261) (lf 860261)) (node (lf 3277077) (lf 101159096745996) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162407) (lf 945863679390810124) (lf 9518817189505810874372)) (node (lf 3825541129) (lf 109962102161480) (lf 9002983993249698086980) (lf 3825541129)) (node (lf 972888033719779464) (lf 1134992876326518812) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781927) (lf 122607492390962) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 3391835) (lf 8117450179329202356244) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 963849490866176016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 647185) (lf 136347495596072) (lf 647185) (lf 647185)) (node (lf 7718199347) (lf 1004410480452206634) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980732527781374738436) (lf 10939072536) (lf 8117396148228301717546) (lf 83418980732527781374738436)) (node (lf 35737953542185) (lf 963865983540641816) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 900819986267308086) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 1099000919389798492) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87971467575444) (lf 13087146024) (lf 8117459206319666413624) (lf 87971467575444)) (node (lf 11806492703664705601592) (lf 1135026961187029016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389369885) (lf 9298276011418640646208) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 9002956938666584981512) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3506487) (lf 115455700910092) (lf 1089541)) (node (lf 1053944578863022218) (lf 13086916686) (lf 9002956974950468698186) (lf 1053944578863022218)) (node (lf 129206375243915) (lf 98961684070440) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925227) (lf 1062972116733624328) (lf 1925227) (lf 1925227))) (node (node (lf 5167620109) (lf 3178857) (lf 8117540251321749930004) (lf 5167620109)) (node (lf 4094074901) (lf 900799097828081680) (lf 4094074901) (lf 4094074901)) (node (lf 102158438020456222141603906) (lf 1116988373153480750) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 1004410481391730744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691175955) (lf 10939662360) (lf 8707755008982864412714) (lf 3691175955)) (node (lf 1116998273120780468) (lf 918834384642424856) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 5973385289) (lf 7379562422871689527354) (lf 5973385289) (lf 5973385289)) (node (lf 8389615707) (lf 7231790284410349322248) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826977) (lf 107214061568046) (lf 9003002001051137835064) (lf 1826977)) (node (lf 97926681115943860034904130) (lf 1134992876326158364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 729121) (lf 8043744296414825070664) (lf 729121) (lf 729121)) (node (lf 1056889) (lf 1098959680723648524) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 747678908983590932) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 13087146068) (lf 1062968266563846232) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 1116994970222805032) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194667) (lf 129757338238988) (lf 7584194667) (lf 7584194667))) (node (node (lf 9346855575561) (lf 3252619) (lf 7453313359374526644262) (lf 9346855575561)) (node (lf 31339772796951) (lf 1116971880479064080) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995625029) (lf 9150449850652492824628) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863540) (lf 129757338239036) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84628054252196339615170568) (lf 89620667285532) (lf 909824986230259762) (lf 84628054252196339615170568)) (node (lf 1126004372998013082) (lf 105558753935384) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 67626206978131) (lf 102260219166778) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732084829) (lf 7231889363602151653384) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270361) (lf 878304194132918326) (lf 972892974139195452) (lf 270361)) (node (lf 127008023060679) (lf 837755298235498524) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 1135019264605585484) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 891806189405683724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7748461254658811691028) (lf 7305658333200028598407)) (node (lf 1466419) (lf 864770297587499024) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464516) (lf 1117002666804314152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211023) (lf 828753595129593894) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3441023) (lf 9002893904764476096550) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 98959536488472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 1135006070466002996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 100066497314856) (lf 945857082320977976) (lf 8043618171440365453450)) (node (lf 8389140541) (lf 981896874993221656) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956933029675162) (lf 918839884616663104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 972852292208787464) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239724199943) (lf 102265520767034) (lf 891820485338775620) (lf 30239724199943)) (node (lf 48933166964745) (lf 9298059818845317169180) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 138546787516494) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 945857082320945164) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1062957271447273484) (lf 1335429)) (node (lf 1400875) (lf 109962102440008) (lf 1062957271447568452) (lf 1400875)) (node (lf 118760746287240) (lf 1134992876326748188) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500755017) (lf 122609640030271) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885787659) (lf 3318163) (lf 7748524305053594992660) (lf 2885787659)) (node (lf 3825639475) (lf 810727103401459728) (lf 3825639475) (lf 3825639475)) (node (lf 925773) (lf 1135026961187029032) (lf 925773) (lf 925773)) (node (lf 16443662515) (lf 1004403883919212594) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 107214597963800) (lf 882798990016872490) (lf 99516339626131)) (node (lf 66524279119913) (lf 864790088797028376) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571222) (lf 918834385179476022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 765686706262343688) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120956816408724) (lf 138551552344104) (lf 7969903268128231079992) (lf 120956816408724)) (node (lf 12953526433) (lf 783712100156768284) (lf 12953526433) (lf 12953526433)) (node (lf 121510733389981) (lf 9298077857433082495048) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023663) (lf 9003001974662858768392) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 1062968266563715084) (lf 4630585349)) (node (lf 892971) (lf 10939662414) (lf 9002983996548232970314) (lf 892971)) (node (lf 1053954476615417994) (lf 864791188308672552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8255266891) (lf 122606955347980) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 3342697) (lf 990873288862040084) (lf 3154255887)) (node (lf 101716973740181) (lf 7896125277042280857616) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410953375891) (lf 819754093865517108) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 972882535221231672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 89620666974236) (lf 9003001993354556440618) (lf 14429642899)) (node (lf 1531963) (lf 100063074762776) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 8043645209526441345082) (lf 8120901705) (lf 8120901705)) (node (lf 8255135803) (lf 8707529810309797806088) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826971) (lf 878301994975412276) (lf 945863679390810172) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 7084360458003596869660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 981894677446475848) (lf 942183) (lf 942183)) (node (lf 1056833) (lf 91263491948556) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 765693304540315668) (lf 4764852231)) (node (lf 11745419407) (lf 981902379597906006) (lf 11745419407) (lf 11745419407)) (node (lf 5167947789) (lf 105558351282216) (lf 5167947789) (lf 5167947789)) (node (lf 8389501005) (lf 1004403881905946644) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715081) (lf 3506553) (lf 8707691956389057855526) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 810733698323546136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 900818887158333492) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 1004418178778546244) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 97863514685490) (lf 3959660571)) (node (lf 35738222026781) (lf 1116998268757737496) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626072694859) (lf 1116994970223247418) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 801715504489578504) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12953329809) (lf 107214598209590) (lf 990910671452045372) (lf 12953329809)) (node (lf 1035937878814244998) (lf 7379562406379015110684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 9298140910026889052236) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 990885382684229644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3162451) (lf 882786895388966932) (lf 40133852274697)) (node (lf 63225878470707) (lf 963849490866044944) (lf 63225878470707) (lf 63225878470707)) (node (lf 129757137707204) (lf 981896874993221672) (lf 129757137707204) (lf 129757137707204)) (node (lf 16040943791) (lf 1004410480183771174) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 10939383875) (lf 8707836071577133973542) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 109955994943512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1135006070466052148) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1062972121162809418) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 105564055535656) (lf 1062950674377441336) (lf 51129505521677)) (node (lf 68723570810909) (lf 117653516173336) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869909) (lf 981890277923471424) (lf 6241869909) (lf 6241869909)) (node (lf 1139548161054703836) (lf 1098953083654209544) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005875364007) (lf 981891933633462330) (lf 8117477227315245695044) (lf 127005875364007)) (node (lf 4899512329) (lf 918820093407363100) (lf 4899512329) (lf 4899512329)) (node (lf 15906676933) (lf 1117010363385823316) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 1062950674377408524) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 108858631045132) (lf 1335431)) (node (lf 7181131819) (lf 112163272900684) (lf 9002920943954426413126) (lf 7181131819)) (node (lf 58829979639883) (lf 95665028186152) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 1004393985495842824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3473761) (lf 7748542319452104507412) (lf 13624270987)) (node (lf 33538661834773) (lf 9150404794865009737744) (lf 33538661834773) (lf 33538661834773)) (node (lf 925713) (lf 7527082325669036064814) (lf 925713) (lf 925713)) (node (lf 16846315699) (lf 1004413779524010034) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966516703378) (lf 109964249595928) (lf 93465468174378) (lf 98966516703378)) (node (lf 66524816023577) (lf 98961684070424) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973401685) (lf 1116992771199713334) (lf 5973401685) (lf 5973401685)) (node (lf 141303956054201) (lf 891787497707765768) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 221207) (lf 837765199141748782) (lf 9002920936257845018680) (lf 221207)) (node (lf 581699) (lf 864776894657396764) (lf 581699) (lf 581699)) (node (lf 121510666272924) (lf 109958679609416) (lf 121510666272924) (lf 121510666272924)) (node (lf 1958079) (lf 765693303332175884) (lf 1958079) (lf 1958079)))) (node (node (node (lf 172037) (lf 3350935) (lf 1098999263142838284) (lf 172037)) (node (lf 499725) (lf 138549404860494) (lf 972892975212986450) (lf 499725)) (node (lf 5167996997) (lf 100061195714600) (lf 5167996997) (lf 5167996997)) (node (lf 15906726091) (lf 14965768204) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3408241) (lf 1098959680724336660) (lf 5301985295)) (node (lf 101167217918100) (lf 981863889644404752) (lf 101167217918100) (lf 101167217918100)) (node (lf 981902380672499858) (lf 837768492375031860) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641320629) (lf 107764957872188) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870385950048390) (lf 810737553593761820) (lf 7231952437086679138354) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 102260219002904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043081) (lf 7527172404258653405242) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980598971) (lf 747672308961034248) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 107214463942708) (lf 1062957271447273532) (lf 1826959)) (node (lf 918844288368394372) (lf 9297969746852769595420) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 112155823816780) (lf 1892581) (lf 1892581)) (node (lf 141304157634752) (lf 972868784883023884) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 7305712375291212873748) (lf 10134560903)) (node (lf 131403384971407) (lf 119859854573658) (lf 131403384971407) (lf 131403384971407)) (node (lf 59929625468997) (lf 105560632983592) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598604) (lf 1004413777510744084) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570207763) (lf 3375485) (lf 945847186716327974) (lf 5570207763)) (node (lf 135802102669491) (lf 85767141687320) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076821) (lf 7896125296833490157620) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896983) (lf 1062972120760156228) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537361547) (lf 107212853608476) (lf 9002902918560800620594) (lf 10537361547)) (node (lf 68723570860085) (lf 109956800512024) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003542139091) (lf 900825483825446976) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 7305739390291907379208) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 434217) (lf 100066497790006) (lf 120953259130940) (lf 434217)) (node (lf 4899528773) (lf 864776897878818844) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 119852807913550) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 828760191729549324) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 972858889278554132) (lf 79791760605869319544422404)) (node (lf 100617462112403) (lf 702640711941718032) (lf 100617462112403) (lf 100617462112403)) (node (lf 5302181903) (lf 5637783592) (lf 5302181903) (lf 5302181903)) (node (lf 8657969257) (lf 1004421475300212774) (lf 8657969257) (lf 8657969257))) (node (node (lf 29139004465171) (lf 878301992559493136) (lf 1098969576328986662) (lf 29139004465171)) (node (lf 31339772813337) (lf 117653515862040) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748167) (lf 1116991671688364084) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 1004423677276291154) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569869) (lf 13086867496) (lf 7748515317645549535288) (lf 51131384569869)) (node (lf 516151) (lf 117653516222488) (lf 516151) (lf 516151)) (node (lf 68725718605909) (lf 963875879145603136) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 8117450172732132589576) (lf 1007727) (lf 1007727))) (node (node (lf 1035927981061849222) (lf 1135014320964337722) (lf 7969939303522319876164) (lf 1035927981061849222)) (node (lf 5973286921) (lf 963856087936253980) (lf 5973286921) (lf 5973286921)) (node (lf 7449944167) (lf 1135026961187029076) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 111055640952844) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 129749620326412) (lf 90119)) (node (lf 31338833174537) (lf 107215269527616) (lf 8117540277710028996676) (lf 31338833174537)) (node (lf 119310502125705) (lf 981870486714220572) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1135043453861691504) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 3490135) (lf 7305793440084505690132) (lf 79174032212100)) (node (lf 133603213631667) (lf 918813493921382416) (lf 133603213631667) (lf 133603213631667)) (node (lf 647241) (lf 117653516222504) (lf 647241) (lf 647241)) (node (lf 7852679219) (lf 860288695306485802) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801155093) (lf 1135014318145765392) (lf 7305739408983605051434) (lf 46732801155093)) (node (lf 31339772715033) (lf 810743593928343576) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804250415255) (lf 9150449851752004452406) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950943320) (lf 1062972122102333528) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736230924) (lf 119857706909736) (lf 9002893914660080746552) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 117655261069336) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 981890279399964736) (lf 6241820701) (lf 6241820701)) (node (lf 2105583) (lf 9002902895471056437256) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1062960569982205964) (lf 1335443)) (node (lf 837765199679471754) (lf 1135019269370642508) (lf 1098987168515031110) (lf 837765199679471754)) (node (lf 99740291233316286277107722) (lf 900818886352863272) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807456308923179341512744) (lf 1004418174752014344) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1946296333) (lf 3195235) (lf 945837292588253204) (lf 1946296333)) (node (lf 3825639445) (lf 900799095546380304) (lf 3825639445) (lf 3825639445)) (node (lf 63227623530515) (lf 981880382318870574) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727597867061) (lf 1099000916571226162) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910023) (lf 117658683621400) (lf 8707746001783609655338) (lf 1677910023)) (node (lf 136902151184567) (lf 837769590141796376) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973401625) (lf 1116992771199991862) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410315055288) (lf 1062924286097981448) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1319063) (lf 963877534318641198) (lf 8707836081472738623544) (lf 1319063)) (node (lf 1663171) (lf 981870486713860124) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 109958679658568) (lf 761945) (lf 761945)) (node (lf 1056893) (lf 972858889278226444) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 7231871355800711905300) (lf 13221666949)) (node (lf 1433647) (lf 119859854393428) (lf 1098993765584797778) (lf 1433647)) (node (lf 59928551710789) (lf 102259816349736) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 122610042732556) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3195253) (lf 801731997163995174) (lf 11745222791)) (node (lf 134152768102548) (lf 981863889644453904) (lf 134152768102548) (lf 134152768102548)) (node (lf 48933972369477) (lf 864790089736650804) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461493) (lf 122610042732604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84626873552489231146975240) (lf 878304192388087836) (lf 9002839868166017318962) (lf 84626873552489231146975240)) (node (lf 855786745484361882) (lf 900825483422728216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354006221000) (lf 918836583800078394) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846119099) (lf 9002758780282980319240) (lf 16846119099) (lf 16846119099))) (node (node (lf 270365) (lf 1135006073083625524) (lf 972888576092618812) (lf 270365)) (node (lf 98531217821735768226848834) (lf 7379535384781250838556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 981896874993287244) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 828755793682972684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 828743699323617300) (lf 11208417415)) (node (lf 1425552) (lf 79167521751056) (lf 1425552) (lf 1425552)) (node (lf 130305886871749) (lf 109956800512040) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554371768524) (lf 860280998456541222) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12013707411) (lf 3359103) (lf 1098969576328626214) (lf 12013707411)) (node (lf 135801968418983) (lf 1116978477548142616) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995510293) (lf 981883680853704756) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 1004423676470984774) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 107214061027368) (lf 882806686598266936) (lf 12550627467)) (node (lf 35738221977629) (lf 112155421147160) (lf 35738221977629) (lf 35738221977629)) (node (lf 138003407855771) (lf 918839882334961728) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 9002839845076273135624) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 30239724216359) (lf 864793393975787578) (lf 7748524331441874059332) (lf 30239724216359)) (node (lf 7047028807) (lf 900805693018800156) (lf 7047028807) (lf 7047028807)) (node (lf 7852630117) (lf 119854284357710) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 882806686598234124) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 972885277557686284) (lf 1106053)) (node (lf 7046897705) (lf 109964249645128) (lf 990899677141106756) (lf 7046897705)) (node (lf 110514207752328) (lf 981870488190664732) (lf 110514207752328) (lf 110514207752328)) (node (lf 15503777959) (lf 122608700391487) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960827576454) (lf 3490139) (lf 882786897804951572) (lf 109960827576454)) (node (lf 8929061900174174208146) (lf 79172353720336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7583948817) (lf 138546787287080) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 1004421475568648234) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 13086556184) (lf 828755796904312874) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 95665028186136) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 7896107283534492270646) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955257345633878072) (lf 1099008066416705644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990879889489084564) (lf 136350381572136) (lf 891813888269008952) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 136347495825432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556701) (lf 918844280381472840) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 972852293282758664) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3522871) (lf 1098993765584617484) (lf 872488965)) (node (lf 8633913991695749628042) (lf 117660831105102) (lf 8117540281008563880010) (lf 8633913991695749628042)) (node (lf 129207314768011) (lf 98963563118632) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 1099000913752653832) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 972858890352525332) (lf 81000833945388945089052676)) (node (lf 7852236853) (lf 9150485859658302554128) (lf 7852236853) (lf 7852236853)) (node (lf 102158438002440724053245970) (lf 7084369478396991160372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 1004411580903374904) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838659603) (lf 13087146008) (lf 8117513241818613563434) (lf 5838659603)) (node (lf 136351858475188) (lf 100060793061400) (lf 136351858475188) (lf 136351858475188)) (node (lf 8120901717) (lf 7527136375461634375738) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 7748299118475156291592) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269911) (lf 1116988376039227438) (lf 1062950674377801784) (lf 1269911)) (node (lf 97926090784102505085681668) (lf 7379481341585722294300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585337443753328672) (lf 963880278936961096) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658034753) (lf 765703198936973324) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 9002758786880050085908) (lf 1543577607)) (node (lf 11745452199) (lf 136350381572180) (lf 1098997064119681112) (lf 11745452199)) (node (lf 59928551710733) (lf 1135009369000722472) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194661) (lf 134155384815628) (lf 7584194661) (lf 7584194661))) (node (node (lf 18143082815497) (lf 3375481) (lf 7969822193439333613606) (lf 18143082815497)) (node (lf 30239992635415) (lf 1134986279256981520) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045651) (lf 9298023803242437673012) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498612) (lf 134155384815676) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84628054252200188107210760) (lf 107212853329948) (lf 945853783786094642) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 963875879145439256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278171) (lf 1116994970222968890) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889558109) (lf 7305676339897124077576) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 532513) (lf 878307492667850806) (lf 990907372917112892) (lf 532513)) (node (lf 118210990497927) (lf 837755300114546716) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 963882477960216652) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 909820588183601164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3490127) (lf 8117396136133673811988) (lf 1122313)) (node (lf 32439284441139) (lf 918813493921251344) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960038027460) (lf 1135017065582231592) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584210991) (lf 1004403883113906214) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3506559) (lf 9002956955159259398182) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 100059182333976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 963869282075836468) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1004418179181199434) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 107214597963816) (lf 972878680487854136) (lf 1286173)) (node (lf 68723839311901) (lf 112157702848536) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029609626) (lf 9150503900445091135552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975724) (lf 990866690986704904) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10847144907794660253702) (lf 107214866595898) (lf 9002902928456405270596) (lf 10847144907794660253702)) (node (lf 57729259986953) (lf 918820091125661724) (lf 57729259986953) (lf 57729259986953)) (node (lf 958565) (lf 1135043453861691470) (lf 958565) (lf 958565)) (node (lf 3490073) (lf 972878680487821324) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1098986069003108364) (lf 1597573)) (node (lf 3959808043) (lf 109964249923656) (lf 1098986069003403332) (lf 3959808043)) (node (lf 1663051) (lf 9298275991627431346204) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 134155384815679) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033271307) (lf 3375457) (lf 8117459186528457113620) (lf 5033271307)) (node (lf 31339638579221) (lf 7896017190651223769104) (lf 31339638579221) (lf 31339638579221)) (node (lf 630801) (lf 136347495825448) (lf 630801) (lf 630801)) (node (lf 16577880275) (lf 122607492366386) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 102265520603160) (lf 891806189405831210) (lf 99516339626117)) (node (lf 66524279119897) (lf 900818886352863256) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061472918) (lf 100061195911222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 828737101985054728) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 120957017759892) (lf 810743601377476654) (lf 8117477220718175928376) (lf 120957017759892)) (node (lf 17248559289) (lf 810733698323644444) (lf 17248559289) (lf 17248559289)) (node (lf 139103053766813) (lf 109956800561224) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 1062924286098735112) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1098997064119549964) (lf 1409392645)) (node (lf 4093992973) (lf 13087146062) (lf 8707854105766852788298) (lf 4093992973)) (node (lf 8634058123378647646346) (lf 900819985864507432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7181262891) (lf 122607492284428) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3309933) (lf 8707854076080038838292) (lf 5301723147)) (node (lf 134702591025331) (lf 918813496337596432) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605092909203) (lf 7896026217641687826484) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 1004421476508172344) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159239) (lf 107212853018652) (lf 1062942977796407338) (lf 12282159239)) (node (lf 33539064487979) (lf 1116992771199516696) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 864793390553235514) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 9002677715489687502856) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237135) (lf 837768497676632116) (lf 972885277557686332) (lf 1237135)) (node (lf 125907840344261) (lf 810733700471226396) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 9298140907827865796680) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 882796790993436684) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 9002776801278559600660) (lf 4764917767)) (node (lf 16040452263) (lf 117660831318102) (lf 16040452263) (lf 16040452263)) (node (lf 7315628109) (lf 105558753935400) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630630988) (lf 122605479100436) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 87970662170760) (lf 3539321) (lf 9002839861568947552294) (lf 87970662170760)) (node (lf 93696104730989123407757334) (lf 837755296490422296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 900818889037381684) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 1004421477313478724) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 1062947375842558002) (lf 6107144219)) (node (lf 68723839311931) (lf 1135012667535654936) (lf 68723839311931) (lf 68723839311931)) (node (lf 12765696388745191374874) (lf 1135009369001164858) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419772) (lf 9002812823478508863496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1368227) (lf 963877534855512118) (lf 118754235842620) (lf 1368227)) (node (lf 8486466154191170060422) (lf 7527136358968959959068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1117004865827897420) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 93465468026892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 891794094777925652) (lf 40134926082057)) (node (lf 11289920813158069854226) (lf 79172353589264) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5302214727) (lf 112157702848552) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 1004411579695415334) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 107212047581200) (lf 990883184466690086) (lf 1220629)) (node (lf 1515577) (lf 112155286634520) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 963869283820683316) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528440393833) (lf 1098989367538040895) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537050976269) (lf 107215269134376) (lf 1098979471933276216) (lf 33537050976269)) (node (lf 8389107741) (lf 7516831768) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 105560633098304) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609204256988) (lf 7305793433487435923464) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 819750800901554310) (lf 102265521045562) (lf 909834883848290372) (lf 819750800901554310)) (node (lf 57730333745221) (lf 9150503880653881835548) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 1135024762163740756) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 1098979471933243404) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 1062958370958917644) (lf 1597575)) (node (lf 102816082649227) (lf 112163272949836) (lf 9002956972751445442630) (lf 102816082649227)) (node (lf 58829174300683) (lf 1116988373152940072) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642281) (lf 122604673794056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3490145) (lf 7969903248337021779988) (lf 11476885643)) (node (lf 3557187605) (lf 7379562399781945344016) (lf 3557187605) (lf 3557187605)) (node (lf 12396716463577138528272) (lf 810743596075876398) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16309182643) (lf 1004418177570586674) (lf 16309182643) (lf 16309182643))) (node (node (lf 98966046916740) (lf 112161125400600) (lf 1062942977796046890) (lf 98966046916740)) (node (lf 66524279021593) (lf 963869282075574296) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526426882133) (lf 1135007169977630774) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284696) (lf 909801896485683208) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 221199) (lf 878304193596047406) (lf 8117513249515194957880) (lf 221199)) (node (lf 614467) (lf 900805692213231644) (lf 614467) (lf 614467)) (node (lf 138553297944732) (lf 1117002666804363336) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445859000902036996286) (lf 828743699054886924) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 129749620686860) (lf 4630683653)) (node (lf 892989) (lf 138551552344142) (lf 8707836095766389784658) (lf 892989)) (node (lf 6241755211) (lf 100063074762792) (lf 6241755211) (lf 6241755211)) (node (lf 15906726059) (lf 122608700391436) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 3457393) (lf 6789167522324991524902) (lf 9731956875)) (node (lf 134152768102578) (lf 79172354031632) (lf 134152768102578) (lf 134152768102578)) (node (lf 1089988771729391762) (lf 837768494254080052) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664576181) (lf 122608700391484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 878300893853155356) (lf 7453313365971596410930) (lf 31337759285257)) (node (lf 102816351084699) (lf 963872580610506776) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006221000) (lf 900822185290563642) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315739) (lf 7969741112153366380552) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 963877534721294388) (lf 1098986069003108412) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 7379517370382741323804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 981896874993238092) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 990883183660941324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 7748434233061047418900) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 1135026965952036954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 1116998268757737512) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554371817700) (lf 1004418175557320724) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5570256915) (lf 3391869) (lf 972868784883204134) (lf 5570256915)) (node (lf 101717107859607) (lf 85767544340504) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 8043699249423435006004) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 1099000917779185732) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 1116982328255512604) (lf 9002956961756329164850) (lf 12550643867)) (node (lf 4094124061) (lf 963880277192015896) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 900825484228100160) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 7969822176946659196936) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 335877) (lf 107214598438966) (lf 1098999263142838332) (lf 335877)) (node (lf 48933166964805) (lf 9150449837458353291292) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 7516880974) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 97860561813516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014209030) (lf 3490133) (lf 990873288056471572) (lf 79791760605869320014209030)) (node (lf 133602945179827) (lf 702640712344371216) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028197556295) (lf 119852807864360) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 1004423674323501094) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 46732801122323) (lf 837759150552727568) (lf 6789203553321033809962) (lf 46732801122323)) (node (lf 66524279136309) (lf 119852807553048) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415315) (lf 7527136373262611120182) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 1062972121699680338) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127537679366701088780) (lf 10939433000) (lf 7969876246530466807864) (lf 85837127537679366701088780)) (node (lf 516143) (lf 119852807913496) (lf 516143) (lf 516143)) (node (lf 51133398294557) (lf 981890277923520576) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 882780300735184904) (lf 974959) (lf 974959))) (node (node (lf 8486322024707295297670) (lf 105564055650368) (lf 8117513256112264724548) (lf 8486322024707295297670)) (node (lf 7047028745) (lf 981870486714171420) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 136347495825492) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 115454224334860) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 134148203708428) (lf 155655)) (node (lf 57728185999399) (lf 1116999922857476160) (lf 972885278631592004) (lf 57728185999399)) (node (lf 119310502109321) (lf 85769423847452) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 122605479125012) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3277145) (lf 7748515297854340235284) (lf 900799099506311300)) (node (lf 6863008549520194945170) (lf 79170072018960) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5302198289) (lf 119852807913512) (lf 5302198289) (lf 5302198289)) (node (lf 7986896947) (lf 122606955495466) (lf 7986896947) (lf 7986896947))) (node (node (lf 46732801187861) (lf 89620666875928) (lf 7748461266753439596586) (lf 46732801187861)) (node (lf 66524279136297) (lf 819750793317302296) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 9298023804341949300790) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 1099000919121363032) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230805) (lf 119859854393384) (lf 7748524324844804292664) (lf 121506572230805)) (node (lf 1581121) (lf 1117010363385823256) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1116998268758130752) (lf 8389369933) (lf 8389369933)) (node (lf 2105567) (lf 7969939270536971042824) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3424567) (lf 972892974139195404) (lf 1597587)) (node (lf 1053944579064422562) (lf 10939433038) (lf 7969939306820854759498) (lf 1053944579064422562)) (node (lf 129207314784459) (lf 918833285130780712) (lf 129207314784459) (lf 129207314784459)) (node (lf 108807751456828358694338600) (lf 1004421473286946824) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167521805) (lf 3260771) (lf 8707809040083765051412) (lf 5167521805)) (node (lf 7852204085) (lf 900799095949033488) (lf 7852204085) (lf 7852204085)) (node (lf 63228026216531) (lf 95665028497454) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306045013) (lf 105015708975160) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691192343) (lf 117660831105048) (lf 8117459198623085019178) (lf 3691192343)) (node (lf 136902151184565) (lf 864791188308672536) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106505241) (lf 1135007169977909302) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058410180837560) (lf 1098953083653816328) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1319055) (lf 981891932828155950) (lf 9002983986652628320312) (lf 1319055)) (node (lf 1728707) (lf 85769423487004) (lf 1728707) (lf 1728707)) (node (lf 1056861) (lf 1117002666804412488) (lf 1056861) (lf 1056861)) (node (lf 8658067521) (lf 81370839941132) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 107762072748165) (lf 3522881) (lf 7748380189865518874644) (lf 107762072748165)) (node (lf 11142328850567594852390) (lf 10939662420) (lf 990910672257384536) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 102260219002920) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 122610311200780) (lf 15772246187) (lf 15772246187))) (node (node (lf 783705509597364358) (lf 3277173) (lf 828753594928267302) (lf 783705509597364358)) (node (lf 1499191) (lf 79172354080784) (lf 1499191) (lf 1499191)) (node (lf 64327403610195) (lf 864790090139303988) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982863588) (lf 122610311200828) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054144109948558278664) (lf 864780749122306076) (lf 882803388063383602) (lf 84628054144109948558278664)) (node (lf 1126004372998078634) (lf 918839882200645656) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16644776136) (lf 9150503897146556252218) (lf 16644776136) (lf 16644776136)) (node (lf 9298289549712696230074) (lf 6789167505832317108232) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214797329) (lf 1135014320561684532) (lf 990902974870536252) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 7527109337371195686940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 112157702914124) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 93462515236876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 7231952420594004721684) (lf 13355901063)) (node (lf 12886327440) (lf 810727101253746704) (lf 12886327440) (lf 12886327440)) (node (lf 130306960629963) (lf 963880277192015912) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 1004396186532397094) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3383707) (lf 7453367402570055188518) (lf 14161191059)) (node (lf 135801968418967) (lf 1134992876326060056) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672045589) (lf 98963563331636) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 1062972120894373958) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 98966985670696) (lf 891813885987225656) (lf 14698111115)) (node (lf 68723839311925) (lf 112155823800344) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675210) (lf 918839882737614912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 882780298319200264) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 30239321546759) (lf 918836589504331834) (lf 7969885260326791331908) (lf 30239321546759)) (node (lf 4899528713) (lf 7896107269240841109532) (lf 4899528713) (lf 4899528713)) (node (lf 7315693637) (lf 1135026961187029070) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 891813885987192844) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 990899676335603724) (lf 1138821)) (node (lf 7046766601) (lf 109964249694280) (lf 8707854102468317904964) (lf 7046766601)) (node (lf 972888033719779464) (lf 9298140883638609985564) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720617126) (lf 122608834625599) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 109960827576452) (lf 3539291) (lf 8707745989688981749780) (lf 109960827576452)) (node (lf 8929061901273685835922) (lf 7379508356586416799760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 630857) (lf 1117010363385823272) (lf 630857) (lf 630857)) (node (lf 16846332147) (lf 1099000916034355242) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371454885892) (lf 95668450738200) (lf 8707691958588081111082) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 819754091852234776) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571270) (lf 900819988549009462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 666607512983797768) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990879889489084564) (lf 136352529055784) (lf 8707755016679445807160) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 138546787516440) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 105181121517887267174711324) (lf 918844282663174216) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056415) (lf 8707836055084459556872) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 990910671452045324) (lf 1409359877)) (node (lf 499755) (lf 119857706909774) (lf 972888577166475338) (lf 499755)) (node (lf 1053962173263995074) (lf 1135006070465789992) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7315742763) (lf 122605478772748) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3260777) (lf 8707836061681529323540) (lf 1171471)) (node (lf 64325524299797) (lf 918813494055895056) (lf 64325524299797) (lf 64325524299797)) (node (lf 102158438020455122562727954) (lf 7379517383576880857140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389300) (lf 1004413779926663224) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838921751) (lf 136352529055768) (lf 8117540263416377835562) (lf 5838921751)) (node (lf 136352328261814) (lf 100061195714584) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385241) (lf 864793388271534138) (lf 5973385241) (lf 5973385241)) (node (lf 8255332443) (lf 8117233999950018412552) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269903) (lf 1135002774548742190) (lf 891820483057057852) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 783712102706954268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 9150548940839411433544) (lf 843877) (lf 843877)) (node (lf 1056881) (lf 801731996492808204) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 6567806583544469602324) (lf 2617319431)) (node (lf 11745452175) (lf 136352529055828) (lf 1098999263142936668) (lf 11745452175)) (node (lf 6241755205) (lf 900825483422728232) (lf 6241755205) (lf 6241755205)) (node (lf 8389533805) (lf 1004393986301149204) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140957193) (lf 3424633) (lf 8117396146029278461990) (lf 1140957193)) (node (lf 65424633258023) (lf 85764591550488) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995624981) (lf 7527172400960118521908) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980596) (lf 1004411581708681284) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84628054252200188107194376) (lf 89620667334684) (lf 972875381952970802) (lf 84628054252200188107194376)) (node (lf 35738222026805) (lf 981890277923356696) (lf 35738222026805) (lf 35738222026805)) (node (lf 67626206978123) (lf 102262098264122) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 765686710423339016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813393) (lf 918841538581725238) (lf 115455700910140) (lf 10805813393)) (node (lf 1035945575462789314) (lf 9150422815860589019164) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 9150548943038434689100) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 945849385739436044) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666164743) (lf 3211601) (lf 8707691946493453205524) (lf 22541666164743)) (node (lf 30240126951443) (lf 79170071887888) (lf 30240126951443) (lf 30240126951443)) (node (lf 129756131049668) (lf 112155421147176) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449960527) (lf 105014501015590) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 3539327) (lf 8117540261217354580006) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 102258474024984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 981883680853753908) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1004421477716131914) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237069845) (lf 102265520603176) (lf 990893079265771576) (lf 51129237069845)) (node (lf 4094074909) (lf 1117004865827602456) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956382669815962) (lf 9298077853035035983936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 74773770502152) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10847144912192706764806) (lf 107214866645050) (lf 7748542345840383574084) (lf 10847144912192706764806)) (node (lf 5973286981) (lf 918820091528314908) (lf 5973286981) (lf 5973286981)) (node (lf 827461) (lf 981902372551442516) (lf 827461) (lf 827461)) (node (lf 3522841) (lf 990893079265738764) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 972886377069330444) (lf 1138823)) (node (lf 3154468875) (lf 1117002671837872200) (lf 9003074065242245660740) (lf 3154468875)) (node (lf 58829174317131) (lf 900815587817930792) (lf 58829174317131) (lf 58829174317131)) (node (lf 57731273269289) (lf 122604673400840) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5033517067) (lf 3408225) (lf 8707754996888236507156) (lf 5033517067)) (node (lf 64325255864371) (lf 810727105280507920) (lf 64325255864371) (lf 64325255864371)) (node (lf 925769) (lf 138546787516456) (lf 925769) (lf 925769)) (node (lf 16577880243) (lf 1004410480989077554) (lf 16577880243) (lf 16577880243))) (node (node (lf 810733704834072708) (lf 107214866432024) (lf 972870983906459690) (lf 810733704834072708)) (node (lf 35737953443865) (lf 918833285130780696) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 981884780365332534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 74770817318920) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270363) (lf 819750800632234030) (lf 909828286778523704) (lf 270363)) (node (lf 1153027620231119008) (lf 819740897712603164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103053652125) (lf 963880277192065096) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023615) (lf 1098953083654569992) (lf 2023615) (lf 2023615)))) (node (node (node (lf 106501) (lf 3506491) (lf 120953259130892) (lf 106501)) (node (lf 7315365931) (lf 136350381572174) (lf 9003002010946742485066) (lf 7315365931)) (node (lf 1053962173196812426) (lf 918834384642424872) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 105015708942348) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239495) (lf 3285391) (lf 9003001981259928535060) (lf 3154239495)) (node (lf 134702322573461) (lf 79170474983440) (lf 134702322573461) (lf 134702322573461)) (node (lf 133605361344659) (lf 9150404814656219037748) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187076642734132) (lf 1004423675531460664) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 1098971775352242218) (lf 14429642887)) (node (lf 67624059232299) (lf 1135007169977434136) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901657) (lf 9150449853951027707962) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 6272640657369000624136) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 900827139937992756) (lf 990899676335603772) (lf 1826967)) (node (lf 112713432342661) (lf 8043591149838238384156) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 1117002666804641864) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 891803990382395404) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 801722101559345172) (lf 4765048839)) (node (lf 16040452239) (lf 1135024766928781398) (lf 16040452239) (lf 16040452239)) (node (lf 6241755149) (lf 963875879145439272) (lf 6241755149) (lf 6241755149)) (node (lf 139104127639757) (lf 1004410478975811604) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1204243) (lf 3187075) (lf 882796790993616934) (lf 1204243)) (node (lf 101717107957927) (lf 864776894657298456) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 918833285265195060) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 1004423676336767044) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 981891931620196380) (lf 1098976173398392882) (lf 6107389979)) (node (lf 4094124085) (lf 918844280247222296) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388745191309338) (lf 9298276008120105762874) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672658288700) (lf 828737102253850632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1400995) (lf 981884785264377910) (lf 1062968266563715132) (lf 1400995)) (node (lf 1035945575395639430) (lf 864776895597117468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 9298276018015710412876) (lf 1597603) (lf 1597603)) (node (lf 3227913) (lf 1062942977795899404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760533807327459983364) (lf 3227987) (lf 909808493555843092) (lf 79791760533807327459983364)) (node (lf 11289920815357093109778) (lf 1116971880478343184) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 7449731147) (lf 1117004865827602472) (lf 7449731147) (lf 7449731147)) (node (lf 131407344877742) (lf 1004413778718703654) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944596496403) (lf 878287698908119056) (lf 9003001991155533185062) (lf 15944596496403)) (node (lf 35737953558581) (lf 5234819096) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713788950) (lf 981883682330198068) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528440295513) (lf 1099000918181838922) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 51129237020685) (lf 109964249595944) (lf 7305793459875714990136) (lf 51129237020685)) (node (lf 532543) (lf 136347495546904) (lf 532543) (lf 532543)) (node (lf 8389369947) (lf 1116998268757852224) (lf 8389369947) (lf 8389369947)) (node (lf 1056887) (lf 7748515291257270468616) (lf 1056887) (lf 1056887))) (node (node (lf 1035927981531652258) (lf 1116994973108994106) (lf 8707773037675025088580) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 9298077833243826683932) (lf 57729259970569) (lf 57729259970569)) (node (lf 134156258156740) (lf 119854284357716) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522845) (lf 107756703416332) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 945866977925742604) (lf 1204363)) (node (lf 129205167055019) (lf 981896882039767116) (lf 8117540278809540624454) (lf 129205167055019)) (node (lf 58829979607051) (lf 819754091852234792) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129453998121) (lf 1004410478170505224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624369291) (lf 3514795) (lf 9002920916466635718676) (lf 13624369291)) (node (lf 7852171315) (lf 864770300809052176) (lf 7852171315) (lf 7852171315)) (node (lf 1728595) (lf 7527172397661583638574) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1004421476105519154) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 112163272884248) (lf 1098971775351881770) (lf 810733704834072708)) (node (lf 94300641436780481642561560) (lf 98963563118616) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 48934106603545) (lf 981884780365381686) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284664) (lf 972852292208394248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 516111) (lf 107214061289518) (lf 9002956965054864048184) (lf 516111)) (node (lf 680003) (lf 918820090991149084) (lf 680003) (lf 680003)) (node (lf 138553297830044) (lf 1135017065582280776) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105473) (lf 81367887151116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 565253) (lf 3408193) (lf 134148204068876) (lf 565253)) (node (lf 892941) (lf 117658683621460) (lf 9002984000946279481426) (lf 892941)) (node (lf 7315497035) (lf 1116992771199516712) (lf 7315497035) (lf 7315497035)) (node (lf 16040943819) (lf 122608834625548) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3482023) (lf 765703200144965670) (lf 9731956871)) (node (lf 1098979476296319124) (lf 1116971880478785552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1089990970752647314) (lf 9297996781644673400884) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028069) (lf 122608834625596) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48929945329673) (lf 819744752848519196) (lf 7969822200036403380274) (lf 48929945329673)) (node (lf 138001260109995) (lf 102262098051096) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564376776) (lf 900822185693216826) (lf 14564376776) (lf 14564376776)) (node (lf 16846315707) (lf 8117315064743311228936) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 981891933230809140) (lf 972886377069330492) (lf 1318945)) (node (lf 1026932878448541828) (lf 819740899725983772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990885) (lf 112157702864972) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 91266444738572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 7969795161945964691476) (lf 13355786375)) (node (lf 12953444497) (lf 136352529055856) (lf 12953444497) (lf 12953444497)) (node (lf 59928551661581) (lf 1135012667535654952) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 1004421474092253204) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5570453523) (lf 3416479) (lf 990883183661121574) (lf 5570453523)) (node (lf 135802102669479) (lf 963856087935844376) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 918833287546896436) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 1004413780866187334) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 9002983983354093436978) (lf 14698127515)) (node (lf 8389107771) (lf 109958679560216) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 900825486107148352) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 8117396129536604045320) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 827433) (lf 1116999922186387510) (lf 129749620686908) (lf 827433)) (node (lf 57729259987013) (lf 9298023790048298139676) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 136347495596110) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 945853783786012684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869320014209028) (lf 3359063) (lf 81370840268820) (lf 79791760605869320014209028)) (node (lf 102816485367955) (lf 8043483056850111528976) (lf 102816485367955) (lf 102816485367955)) (node (lf 12322920480632667160590) (lf 7516831784) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1990771) (lf 1062954526560845862) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 89619861979152) (lf 801734196187250730) (lf 15944596496389)) (node (lf 35737953558569) (lf 7516520472) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748119) (lf 864791189248278582) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 1099000918718709842) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280084) (lf 13086916648) (lf 8117450199120411656248) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 7516880920) (lf 1581247) (lf 1581247)) (node (lf 68725718605853) (lf 105560633147456) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093889000144529899582) (lf 9002893888271801679880) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3825541159) (lf 107215269249088) (lf 945863680867319876) (lf 3825541159)) (node (lf 57730333745161) (lf 85769423798300) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 138546787516500) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 118753161871372) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155659) (lf 3326245) (lf 909834881834975244) (lf 155659)) (node (lf 57727112241161) (lf 1135012670153392192) (lf 8707836088069808390212) (lf 57727112241161)) (node (lf 118760746303684) (lf 1116978477548601372) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781959) (lf 122606687084582) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3359067) (lf 7969876226739257507860) (lf 900799099506311300)) (node (lf 8929061901273753084066) (lf 79170474672144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 925775) (lf 7516880936) (lf 925775) (lf 925775)) (node (lf 8255332403) (lf 882810541734133802) (lf 8255332403) (lf 8255332403))) (node (node (lf 83417800140907063963435012) (lf 107212852920344) (lf 7969822195638356869162) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 837765192095219736) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 7527172402059630149686) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 1062972122370768988) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506840682645) (lf 10939662376) (lf 7969885253729721565240) (lf 121506840682645)) (node (lf 11806208975238779568160) (lf 1135024762163740696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6241755165) (lf 1135012667536048192) (lf 6241755165) (lf 6241755165)) (node (lf 2105535) (lf 8117513223126915891208) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 990907372917112844) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 5637783619) (lf 8117513259410799607882) (lf 1053937981793255562)) (node (lf 120410282221707) (lf 98961281417256) (lf 120410282221707) (lf 120410282221707)) (node (lf 108807751488355205353373736) (lf 1004423672310235144) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1946263557) (lf 3309923) (lf 9002956945263654748180) (lf 1946263557)) (node (lf 64325255864341) (lf 8043681215233716191248) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033618214931) (lf 1116988373153251374) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 122607895019576) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838675991) (lf 119859854393368) (lf 891806191687614506) (lf 5838675991)) (node (lf 105565532897460) (lf 900819985864507416) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426882073) (lf 9298276005921082507318) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 666607515668217864) (lf 2056315) (lf 2056315))) (node (node (lf 1564833) (lf 95668451278894) (lf 990893080071340088) (lf 1564833)) (node (lf 1613893) (lf 1116978477548240924) (lf 1613893) (lf 1613893)) (node (lf 761889) (lf 1135017065582329928) (lf 761889) (lf 761889)) (node (lf 8658034801) (lf 1062930883167813644) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8117315071340380995604) (lf 1105927)) (node (lf 11142328850567594852366) (lf 7516880963) (lf 9003002018643323879512) (lf 11142328850567594852366)) (node (lf 59929625469003) (lf 102262098051112) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 14966128652) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3309941) (lf 7231952430489609371686) (lf 1187857)) (node (lf 31339772796967) (lf 1116971880478834704) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 864790092018352180) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298276040563618513076) (lf 14966128700) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84628054252200188107210772) (lf 900827138327379996) (lf 891810587452342322) (lf 84628054252200188107210772)) (node (lf 1126004372998078618) (lf 105558351282200) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398278219) (lf 9298077849736501100602) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 765686707470549000) (lf 2072701) (lf 2072701))) (node (node (lf 4362346521) (lf 837769597188259894) (lf 1062960569982206012) (lf 4362346521)) (node (lf 98531217821732469624815622) (lf 837755297832845340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 1117004865827668044) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 882798990016725004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 7305739396888977145876) (lf 13356032135)) (node (lf 1573008) (lf 819734300642705424) (lf 1573008) (lf 1573008)) (node (lf 130306960629957) (lf 109958679560232) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 1004400584578973734) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 3408255) (lf 7748515307749944885286) (lf 12013723795)) (node (lf 135801968320663) (lf 95660598951960) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 1116991671688085556) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1098987168514752575) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 107214463729704) (lf 909828284765143096) (lf 14698373275)) (node (lf 4362575901) (lf 963882476215304216) (lf 4362575901) (lf 4362575901)) (node (lf 8191345281055680184474) (lf 8043699256020504772672) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 891787497708158984) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 56628540153895) (lf 918841538850160698) (lf 8117459212916736180292) (lf 56628540153895)) (node (lf 57730333745223) (lf 900805694897848348) (lf 57730333745223) (lf 57730333745223)) (node (lf 893029) (lf 136347495825486) (lf 893029) (lf 893029)) (node (lf 3375385) (lf 909828284765110284) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 107759119400972) (lf 1204357)) (node (lf 57728185999369) (lf 963880284506996808) (lf 9003002007648207601732) (lf 57728185999369)) (node (lf 118760746303624) (lf 1116978477548830748) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129454243881) (lf 122609103093823) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1138699) (lf 3244381) (lf 9002893894868871446548) (lf 1138699)) (node (lf 1482805) (lf 810727102998806544) (lf 1482805) (lf 1482805)) (node (lf 7583932489) (lf 1135024762163740712) (lf 7583932489) (lf 7583932489)) (node (lf 16443662547) (lf 860288695843356722) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371656237060) (lf 107214463729688) (lf 9002839863767970807850) (lf 83418980840616371656237060)) (node (lf 31339638497305) (lf 837768490630152216) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191327264458147414166) (lf 9150485880549023481910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554745) (lf 747672307484426248) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120957017759898) (lf 138549404860456) (lf 9002902921859335503928) (lf 120957017759898)) (node (lf 11806492703664705568800) (lf 1135043453861691416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103053766861) (lf 9150503904843137646664) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056383) (lf 990866691792273416) (lf 2056383) (lf 2056383)))) (node (node (node (lf 73733) (lf 3359035) (lf 118754235842572) (lf 73733)) (node (lf 352269) (lf 119859854393422) (lf 8707836091368343273546) (lf 352269)) (node (lf 981896882577490058) (lf 837769590141796392) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960523) (lf 122606686879756) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973575) (lf 3309929) (lf 9002983966861419020308) (lf 1140973575)) (node (lf 7852171285) (lf 918813494458548240) (lf 7852171285) (lf 7852171285)) (node (lf 133605361377491) (lf 7527091336166825705524) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582258228) (lf 1004418177973239864) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282159251) (lf 138551552344088) (lf 8707836073776157229098) (lf 12282159251)) (node (lf 136352328261812) (lf 963870381587218456) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526426865689) (lf 864793388674187322) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255266907) (lf 666607518621007880) (lf 8255266907) (lf 8255266907))) (node (node (lf 1564827) (lf 1135014320159031342) (lf 909834881834975292) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 6862999529118679597084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 9298122893429356281928) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 828753594659684364) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 6789167512429386874900) (lf 4764803079)) (node (lf 16040452267) (lf 138551552344148) (lf 16040452267) (lf 16040452267)) (node (lf 7315497029) (lf 918839882200645672) (lf 7315497029) (lf 7315497029)) (node (lf 7584194637) (lf 1004400583371014164) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956873) (lf 3449251) (lf 828753597881057318) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 783712100156669976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 900818886755680308) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748852) (lf 1004413780731969604) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269787) (lf 107212853379100) (lf 990889780730888242) (lf 1269787)) (node (lf 4362575931) (lf 105560632983576) (lf 4362575931) (lf 4362575931)) (node (lf 51133398212635) (lf 1135009369000935482) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 8707628889501600137224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12953329821) (lf 107214598160438) (lf 1098993765584617532) (lf 12953329821)) (node (lf 963880284776317062) (lf 9297996768450533867548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 981896876469731404) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 972870983906312204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3244369) (lf 9002839851673342902292) (lf 22541666230281)) (node (lf 32439284424723) (lf 79170474541072) (lf 32439284424723) (lf 32439284424723)) (node (lf 129757137707210) (lf 112155823800360) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449731119) (lf 122606687060006) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 95668450910254) (lf 972868785957175334) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 105557411561496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 98963563380788) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 1004423676739420234) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569883) (lf 107214866432040) (lf 101162049568824) (lf 51131384569883)) (node (lf 8389107765) (lf 5637783576) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 105558754050112) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 1062924286098374664) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 100617059360903) (lf 963877535123947578) (lf 7969903274725300846660) (lf 100617059360903)) (node (lf 7047028805) (lf 8043699236229295472668) (lf 7047028805) (lf 7047028805)) (node (lf 16443613413) (lf 117655261069396) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 101162049536012) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 990900775847247884) (lf 1204359)) (node (lf 3959775243) (lf 112161125417036) (lf 7748542346939895201862) (lf 3959775243)) (node (lf 58829979623499) (lf 95662746484776) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227497) (lf 1004384089891045384) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 3440993) (lf 9002902902068126203924) (lf 11476787339)) (node (lf 4094074931) (lf 7084369458605781860368) (lf 4094074931) (lf 4094074931)) (node (lf 598033) (lf 1135043453861691432) (lf 598033) (lf 598033)) (node (lf 16846315731) (lf 1004411580500721714) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 107215269134360) (lf 990885382684377130) (lf 85771907383428)) (node (lf 66524816023593) (lf 98961281417240) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 100063074959414) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 882780298318807048) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270359) (lf 878301994572759086) (lf 8707773031077955321912) (lf 270359)) (node (lf 565315) (lf 837755296490520604) (lf 565315) (lf 565315)) (node (lf 138553297944780) (lf 981894675969982536) (lf 138553297944780) (lf 138553297944780)) (node (lf 1958111) (lf 747678904554258444) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 1062970465587003404) (lf 4630618117)) (node (lf 7315218445) (lf 136352529055822) (lf 8117540285406610391122) (lf 7315218445)) (node (lf 1679437) (lf 100060793061416) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 122607894986764) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723143) (lf 3375473) (lf 1062930883168501780) (lf 5301723143)) (node (lf 134702591025301) (lf 963849490866487312) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089990970954113218) (lf 7084387492795500675124) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 1062972119954849848) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 828760191998033970) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 864793387331960856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048106303450790821912) (lf 9298023806540972556346) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980599003) (lf 6789149491433807593480) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 98966985883700) (lf 107759119401020) (lf 1564815)) (node (lf 1026932878649893058) (lf 810733702350274588) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13060808272824844976194) (lf 1135017065582559304) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018049) (lf 945847186716147724) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 7231925398996240449556) (lf 9597689991)) (node (lf 131403384971431) (lf 119857707090010) (lf 131403384971431) (lf 131403384971431)) (node (lf 7315496973) (lf 981890277923356712) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590605) (lf 1004411578487455764) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422724115) (lf 3219847) (lf 891803990382575654) (lf 3422724115)) (node (lf 101717107957911) (lf 900805692213133336) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672078421) (lf 918833285667848244) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 1062957277017636932) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 89620667564060) (lf 9002893911361545863218) (lf 10537361555)) (node (lf 33539064504349) (lf 109956397858840) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733439179) (lf 7527172407557188288576) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 7231952413996934955016) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1466531) (lf 981891933365026870) (lf 1098997064119550012) (lf 1466531)) (node (lf 1646665) (lf 864776895999770652) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 117653516222542) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1098971775351734284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605864921497911300) (lf 3277139) (lf 945837291111677972) (lf 79791760605864921497911300)) (node (lf 102816619602099) (lf 702640709391581200) (lf 102816619602099) (lf 102816619602099)) (node (lf 7449731143) (lf 1135019264605519912) (lf 7449731143) (lf 7449731143)) (node (lf 7584194665) (lf 1004418176765280294) (lf 7584194665) (lf 7584194665))) (node (node (lf 46730922074131) (lf 107212047712272) (lf 1062940778773151782) (lf 46730922074131)) (node (lf 31339772813353) (lf 5637472280) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419557713690646) (lf 9298140896832749518900) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440295481) (lf 1004421478253002834) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51131384569877) (lf 10939383848) (lf 7453367412465659838520) (lf 51131384569877)) (node (lf 516155) (lf 138546787237912) (lf 516155) (lf 516155)) (node (lf 6241869853) (lf 1135012667535769664) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 7969876220142187741192) (lf 1007735) (lf 1007735))) (node (node (lf 1035923583015338118) (lf 1135009371618508858) (lf 9002920942854914785348) (lf 1035923583015338118)) (node (lf 7047159881) (lf 85767544750108) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1117012562409111636) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 108856349261836) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 972888576092618764) (lf 1335435)) (node (lf 129204361715851) (lf 112161125695564) (lf 972886378143219782) (lf 129204361715851)) (node (lf 99739700883462732043010058) (lf 837768490630152232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500509225) (lf 1004411577682149384) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3539297) (lf 7969939277134040809492) (lf 13624500363)) (node (lf 64324987412501) (lf 9150449830861283524624) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033618231379) (lf 900815590502498350) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1004423675128807474) (lf 2007157) (lf 2007157))) (node (node (lf 98966516703364) (lf 13086867480) (lf 8117450191423830261802) (lf 98966516703364)) (node (lf 106115288719541) (lf 1116991671687872536) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 100063075008566) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 990866690986311688) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551816850932691550222) (lf 95668451049518) (lf 8117540271112959230008) (lf 10551816850932691550222)) (node (lf 1614019) (lf 85767141785628) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 963880277192114248) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 882786895388639244) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 1099008059235991564) (lf 10000343173)) (node (lf 7315365901) (lf 117660831105108) (lf 990907373722501202) (lf 7315365901)) (node (lf 5167996941) (lf 1135007169977434152) (lf 5167996941) (lf 5167996941)) (node (lf 16040943787) (lf 122609103093772) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3539313) (lf 765703203097755686) (lf 11745239183)) (node (lf 1098979476296319124) (lf 1134986279256702992) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8929206034056095482002) (lf 7379562419573154644020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 122609103093820) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48932092846101) (lf 878301993364799516) (lf 8117396152626348228658) (lf 48932092846101)) (node (lf 138001260109979) (lf 1116994970222805016) (lf 138001260109979) (lf 138001260109979)) (node (lf 16644776150) (lf 900822187572265018) (lf 16644776150) (lf 16644776150)) (node (lf 16846250203) (lf 747672311913824264) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830105) (lf 98966986162228) (lf 108858631045180) (lf 2214830105)) (node (lf 1630279) (lf 819740901605031964) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1117004865827618892) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1062940778772611084) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 801722104512135188) (lf 11208351879)) (node (lf 12886327440) (lf 138549404860528) (lf 12886327440) (lf 12886327440)) (node (lf 59929625468941) (lf 918844280247222312) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371817676) (lf 1004423673115541524) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10134659219) (lf 3441021) (lf 91266444918822) (lf 10134659219)) (node (lf 135802102669463) (lf 981870486713761816) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 9298077846437966217268) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 9003001997752602951730) (lf 12550627475)) (node (lf 68723570860061) (lf 1117002666804314136) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733373595) (lf 9150485886046581620800) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180253) (lf 828737105206640648) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1315106070263562244) (lf 1135007172595253302) (lf 134148204068924) (lf 1315106070263562244)) (node (lf 40136939708425) (lf 7527172387765978988572) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 138546787287118) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 1098976173398310924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499207) (lf 3408215) (lf 1062930883168141332) (lf 110510650499207)) (node (lf 133603213615283) (lf 702640714223419408) (lf 133603213615283) (lf 133603213615283)) (node (lf 647245) (lf 136347495546920) (lf 647245) (lf 647245)) (node (lf 7986913395) (lf 1062972118746890278) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 107212048072720) (lf 828755793951522858) (lf 29139004497941)) (node (lf 35737953558553) (lf 136347495235608) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415303) (lf 864791189650931766) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621024345) (lf 1004423677678944344) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85837127663781805736280076) (lf 117658683621416) (lf 882806689014251576) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 136347495596056) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 1116998268757901376) (lf 6241820749) (lf 6241820749)) (node (lf 2105595) (lf 7969885227341442498568) (lf 2105595) (lf 2105595))) (node (node (lf 2751782921) (lf 107215269298240) (lf 8707809066472044118084) (lf 2751782921)) (node (lf 119310502125765) (lf 1116978477548552220) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1135043453861691476) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 120952453562380) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dbc82284e721cd4dbe26984cf20854db61b3936b8b064cc29b4c1c106a24d9e0a8817ca6cb134c8fd536389ce134c8fe535f82ca02ec0dd487f8f524d5c24f88871112239446e889310fe4d7c96d536182a24d5c24f88871112239446e87ef10fe05f49afc19709e94d763d4852b0b064d2c0e1889f26b705f43fac8470fe94d660be823f02f54cc60e59330a6af05543989355893e154a9a9c73906894d4610e8344877701041dd534f8b4214ea855d2052156138c92247038f524b6c381934d912e233646788cca697070c2c185aaa6934d249a58aef06022baa9a5c319060e30c29a4c31b060a0c5c5925347a68e242c18c8972a68f0c6c18b89169e3f24cc4b98f1f12dd4d167b68f2102e63cba9a1c1c1188a3c7e1a893309e1b4d0c78f817702f23c3278fcf2d02e63c7a9a1cf271e2a05d47b5534180b64cfe01f8082a67b092c112533ba11e48242639200a65742d490784d124814c561cb803b02164b8c1d744bb8d3612ea681cd0326552f3698a8bdb069e2f32875c5a10dd20f24289504ba09643ac26890e8a673398477e84d11db5473e84091cf09a246ea25dc0ef09754cde5a8834f167d4cd65a88351167d26364c68a05062a24b2999cffb1f3a13447fa53318f6216ac95986cea65f0e8c32285d69f77411c7dd817321b94cb62e3801b03f10d1e1bf8346877b11841de4d039a060c5417f8c3c9a07316c1818d02a6572ccc57f82fd16a14ca607284bca64f004c00d8082a64b4c5c98d5323807e045c990c01701054c7e2d0853ea63b0a34013821b02c60d2298dc05b03f14c662cf85a1096d4c5e30486050f354c561ad83671a694c4e1d280e509754c46264907702f23e82987d30f02f23e847cf84c1080a3e8a987d07120ee10142609078a61b1ce41a3530ba36210148e453098f6a0e52983c3a509754c162fe804f0c4a01e4981c8af0faf22443eb530192f2247c18a89fca5ff00fc04452fd85de04cc04452fba3d611cc8fb52f98162092297bc1cd0b2a4bca1a4c37f06914bd61bf873906914bce0ad818ea5e3191404f8228a5df1e7c3518754a5db177c31252698ce619c42eb453789da14da1d5c39707550f7e1ef920507d647921efc3f507be487a223d269088e40342219036888f49a4223844120214bae1fa85df075d111e2239269a046408422c900699931154228843f23e132d67a2904f027a441a58fd269163e332465583191969332617f830719912c7e9348b1f161a0c0458852e98f121dfc39152e78892111490652e586fe1a343488344909f224442747e391221f8a971c8510fcb20e43f24f919f0e3e442678f78a5c316ec2de8744a4db182c93652df820a05f296ec78f0f161e240f882f10366096a96dc52b0b554b663da876ea5af236c46e88b8871b1e8c1ba81cb06d20e3296ac7a507154b4e1cb844f0bca0eb2968d2bb0f661e6a967c3a10b420f5240dc8d510354b3607784be85a30de416852cb8fa6212a964c5190a462d92957c375255d4b1e01883aca58b0e8403083d483ef074c033825303ed4b0e28c852317014b062d08663004e055c0dd52bf8932121c5564813907606de4728812834f069c0db80d2a57b22543f8c8dd0fe14aee39a87330bad4ae631e8674a56f074c0fb526d83a649b295ac7370b261dba959c8431137227444d52b186f20bf4957c1cb071d4ab63988155066d4aae34d80ef0511064e34585d70dbe1b2a0c8c1910342064a67dc315060633ea954c5e103bd4a9e3008055078d4a9604d85c90b8e170c115815f004d4a8e03b92a190021f4e46b87d28e4b1ffc42488a903be0ebc35386248e431c943c08720a53f441c1178feaa2d73fac11c916aa5334a648d147c78f8e2314359529d8dda04dc176529b87de468242fc85f11aa212294cc23d1fd54a5e00a800d010d4a562f4803b09ce0ec2949c4d301b20432948c6ed026e1442947c1c3033e16ac3fb88e511251f8645a87e0a51b1fac44e88d0823f18ec2eb8021045104661bc81250dae0b4c384882311ca232a046c11f001e0462045c08d0016022a944c3a325114a2e93f8114a513191404f8430a4ff038406f81baa4c7142c37748098c4a1dce93f880887730e7c1dc47718ee21dfc3b9480f83ae0ad493147cf8f9e203a943c80d10b7224442d52858496098a941c8d510bd214e1cf83bc8f7b1ef4429528190a649fe46a88a890cf0e7c433527d803a047293dc85510c121de3e38876a4f317f41e248ab88ce0ef23e0c7c11155207e3e3881e90ab1f0442a5277873e0eea405c8d71015219e2f983bc8f971f2c433527591aa2022939c5ff0c49198e0988135004d197e33185bb0cbd49c6099812f004d49be39b815d0ad149b603381f8833b06740cd872b06721d5c935c82f11ca2362367c37507191b2636785bd0d9149a6934926b06260bec592526ba4d2340c17c8b50a4d30c3417a830b1665499e296852b0a322e12698c36124ca0d542b88d30a4cb0d54697526381c61a441445261834606ac0c74dcd96da148c6e6525fa4be465c22e9176a4bf112c2229180a4bb177437e86aaa4b71e1c3c28185030e06ea92cc1a5035a063a92bc4e109924672929c3f7236d450e8a19253054a0a448aa51438542450a92ac7870efe056c1a35253a4a6450e15582972285494e89b829d22e5494624c8aa0a49f00bc01c80351e19) (ReplayFast.packedGroup 6 0x1fa43fb54118fba2142a07c625281b1f04425540b832249640c7940b01a533e6296937499cf33e42438ce6a81700fc03f93eca7674ecc1c75409a4fe046a9ecc37f27b1501e01f92fd004d50168eb907909ce46caa01d2fd0105500698785aaa7ff01041dc53fd8fd220fc1c753e1838614b408093e126954fee936840ea7f300fc08d53f78b76172c3655279844e088c3229278a7eb222444a53f38d9e05fc9f8c7f310854fbe9db83aea79705449e553ed82ae056401353cb86be4f2a9f5c12502954fa60ae818ea6df4dbc0c693e78d1e4c4a9f2c1bb05c2096a9f1c15b25e94f869c7814ca7bf17cc36553dd8f021e243b753db8dca1e6a9ecc73d068e1a5634a879a848f19bc12353d7839e4bca9eac6250f8220029e9c7cb0ff54e8e1b593a2a7a31e4412d53cf8f160d229e6c15127971cac19c53c9a5560d1a9e3c63b04494f162f99276a7871b3c9e0c757277f231441e53bd84260ce29ddc8a5110213da9dcc1df276f201c42853b587164ece99e814aa76349c417753af8e8615b29d6c6db025a13da9d5c41308dd49e60b3856a91c3040436d92788feb1fd447053a99f9e08f4897455582aa15529d3c05b256d4e96093814aa7471e9436753a182ba15aa9cfc1ad01a54e760a9857d27371ca42aa419b916e06dc417819b048d06763958757033a23649ccc1b7048d4e5e0b387430ad54e560a293618fda22329afc1c126a31ebc36753498f621b3a45fc845117d4d1e079818aa67b1fac421419b83360ce299dc1530e524d52992c66f04914c7643b884c8aa71ca42a948e3918a238a988c5ab0eae4c3e4628894a58f049c96353059146224a97ec05700b206ea3e4c7c90ff54be60cf88a6a5d717a49c152e78f464b6e2c485aa906f20dc44f52d581de1a6c14552c78fd2052a2f1c7550bc61d5a4c6c98d261d4ac60eb931c8e4b17a439252798af64d8243fc6d510fd1c0e29587029a070e0497e498d89c64c42476c3eb260923ae0e9932491d34dc499d48e78f524b6a08cc3070231047e0ea811e91cb167c9af48dd87064d4246dc44b25cd235e01892ea91ab4d1c4c648cf83a64cf21dec3a3077923261bd92f8917b4d24681489d86ea4b52448c397258d222e1cc9278908f1ec4958438f86ea0e3a123c37b048d0f0e1cc83c2878f0e641e342d386f20b4a124c37b049110861cd8420859f0de4167424586f609121c5c37507150e261ba8388870f0dd41c343ad872e0eb21d4c39707510ec61cb83b089570e7425543c587320f12254c39d09511fe642387f8908b211c4224837908e20da415c84710551fb642387ec833f22740cf487b913a21ea3f9c89d0fe521ae44e886a9073227444547eb913a1faa004c8390011201e41c88068fbb20e43ee47d990721f623e4c8910f9122ee45e88ba902f22f440b4811917a204243cc8cf10f122064678880918b237446d488991ba2222418c8dd1061228e47288a28f9b23943e6488791ca221a43ec8e510f920be472882e9047239441148b5916a2312442c8b5110920b645a882c911f2324447486f919221ba431c8c910c51f6e46487da90db235c43647fd91aa1ff23ddc8d50f7521c646a88708efb23b43be48e391ce1df2453c8eb0ef92296474877c9147238c3be45b7914a16da450c8a30b6d1ff645085b68ff7229c2db419f8ff6067a3fcc7fd033d1fde3fc819e8f9b1fdc0cf40098f9a00223e4c7c900111f163e280088f871f0c00447bf8f7e00223ddc7bb00114dfe0218852866f0ddc19b433986ee0ce220fc39b083d108e1cd8422895b0e74256537b83aa4dfa455c39f11554dd60e59374a6a70dfc9a943bb873e0eea984c37d26114c6e0e9931aa65f0754997530d86fe4c32994c3a526514abe3d892aea59b1a6c9665295872e4a52956c37725594a9e1cc92a6a4df164c937425b8706096a111c1d50445089e0ea8226844b075411245658b3e15921dbc39f076d10d61d18434885f0e8c217442d874610b2175c38105d50bbe1c082ee85e30e0417844b7874a12da1a5c37f06950d161bf834486870dfc1a141f983a607e20fac1d303e907ee0e981fa84530754114428583ae0a12144c1d7051112fe1d284be89730e9425c41f383a607ca1e9c3a107a514562d085148a27168428945118b421442174c38105d10bb61c082ec851b075c146428783ae0a1a145c1d7051508ae0ea822a87ab0e841ea43d187420f421e6c3a107990f3e1d083ce88630e8c2184433874610ca25ec3a5097914362d0850c8a1f1684287439586fa0e522b6c59f0ad915a62cf85688acf167c2b3456b8b3e15aa996c3a126f54c661d29318a5e3075497845d58baa4cb2948c5a125214aae0eb92aaa53b0e0494e53938086219a9c8c147271f225c3f4c8cf0fd107de30581f6a71b156c0dd538b80760eba9c4c829110722744414825919e20929c3d0e70d614e160ad81889e633cc40b98f22a7071ac49c0c3af21cf213c463504ba1ce412a9bfc24d012e089a455c5f111554df602d806708194dee033860b07a94de60eb87390e660a32061c0c30182009a1d7c397075d4dde2e3801b256d4dd63d885aaa57f124495f5373897614fc9b852bd8f6214b42c1810126964af49b45371a6e2131426f84db21094dae1a8936aa6e34dc426984cf210d4dc684f84e723f14dbe39b85930ed912ee1d284baa1cf)) (q (ReplayFast.packedGroup 6 0xb04ac0c7170a7d55f6abe820d1c2955f601e820b1c6e38e4ab885df0b42167cabe8e2d05524c7c37887171c96139c9c186810d063904719957f874a4b32abec20b1c6e38e4ab885df0b4200fc29f86f10e2e392c08d82ab01ca390434084cf270555ee1628272aaf31bc498f54d990961f0442887d910921ef4a6c55779c7a4cb471755758b3e55ce31c842caae316841eb83f507ba385471e956f80ba0f3aab6c5df0b4252c471e932d1c5e17fc31283d707ea0f3c02e8e148eb31e8c3ac556b981255a62ba8c02aacf1d0c0b38348aacb0dac1af8b36a7871e9439493c28d0f1a1c3958274aac7160435088e7269a1c12a36d46f28bf51b45f04adfa8be2b7aab0d40d0c45557e38082050c495576a299306a73f06849cf555b80aa07aaa83c0930892541a7a7c22f1e9d55662da84acaaaf172c1145555a90610d2aa9c4ab000a0f1aaa7c49d0ade553aaa8c7370ac9553e2b285470892370aaa6c5471b85552e31d865caa93092ca1b55478de214faaa2c63908612d9629a8b64aa87089c2e192b6aa8308ec802553f847a08e48f0553d8b2e05742ce553b82ba15b2a9cc5450dc214f2a96c0930c5654b2a9bc5fd07d6013c1e254fb8bfa0faca7d553585aa07e2a99c7390ed554c62ff9428aa5f17f41f58624aa5b112c210552ba49254a611e902eaa4f1b0c3b55525813a027c1a454618dda5182a91c3cd07aa01742084f17806a00bc78b5431856a50c23e4c5eb0d06077c139881b0ffd079e0f281e70f9154863e6883aa7e707049f9551f81ba1a24256551d8ece546e2f786ccaa3304f403c55178e2e1b22469c84511a554560728116aa2716eca88c5cb0d89543e1af8d2ea52b213c94a550d82760fd498a531d875e4c74255550b8b7a172c33055098dfa1ac29b0d3610295541e2a38422aa0b0fbc1d654d987f617f402794d8a9f7013ca7d55038bfa19dc1f18622aa0301dc9818622a9ff11cc21054fd881e49daa7dc473078953e609f810a9cc7398ca4c81a704bd49ee93d8420a9ef1a3c98353b783be4edc1d654f58b9608aaa79c031075e4b2c03b54f190b61fea42cc7c710b153be107803110a2212c3ec87c100f20c1c97654ed8b861982a75c5b90b861972a74c0e30519539e0939459251b4a340a354e58bde1d9c362549da93a3072a6ec03d29ba077aa71c04f00f1522e01c813b0412522aa70c5cb0d8d537e00580170235537640087c129614fbe9f781dea9b7013c09d8078a9b3222c03b848b0c45535e1bf83830c8a027c11554d59106229aa2ac02f053a4aa26e6cdcd28aa2d9aa69c38106fa22f2a68c6330841373627585211b9939b62ee829f1cd9533e43b8858a7ab17849ea92a8a99b02e40cf4a6990aa1efa533ca67060229a2736c6831cd9532e305806703f553262f88852a98f10041dd425f87060df412f43d380ba0f4a6a7c35106d6353a736c6fb09be1ac2731ce631cd9531634786c4a98703bc34d828ca98318e432c4e63847608b47314e7d9b0a0c1c6804e639cfa398ca5fc37f07064f1a65ec3511979528ea5181dea97b1d9c3645389a71251eaa5dc7670d9952e65d88baf06a62ee2a5bc6f106510ede2f88467076d52d61f585fd009e0f1aa59c5f3077552c61ee85fd25d952be27c9312a95b1a2406e84aaa957039408d54a98be6529e20283baa94b00fc2f9840524ed528e35888b51005528634186b0a93f1a3c994549da93a0bf41818b10a93b2ba417f8c20a9370e041be8326a9330e041c1949780b607caa3cc52728f152561bb872b11452a8ea4a8499090e2a8aa4acaa909123662a49c4b30a291a5634c8694a9231cac3ab548f839a063aa46c3f325d9522e03c92a103bd5226026803100f24b2c1d554878daa049c0e481470fce21f4a42c4f7077e102aa41c1670e8615a2a0ec7a32839520605d80bd004d51fe0a8872b066d51f637582f0a8f71b6c09682d2a79b0dcc10993cc82ff16240bf5479824e1b5427a50ab8c3242aaa3bc2690d3e0b02a3ac589191551ce2f683aea8e349c4013827905d95106a208495090e366aa37c49509062ff2a36c48717cd51ae28b85310a6a14842868b5aa8d30c1c09286d705a5516e30d8118a897512c5bf852916bd36b6a2d8daca8cf05dc0bc8fa2a8cb4bc40ea856d0136058411485cd004d516e299945aa8c719343ac5461826e1452a2fc57515c951760e4814a9b5b51746d6853516b55176290852316bd516e298851f1709516636a8704a8af055c0c45233888e236c8f8845d2465515629a8dcca8a703b407481baa8a348bc8188445240d513e0c792f302b208a2a26c5330a5a3692a25c5310a562d62a24c37f02b606eaa23c15b069151160ae84250ad5510e2c0852d266151066da84831bcd50fe3d6864d0e5215d43ab4abd957a2b242448de6957b12642438abca87b04e40dd543b851e508c8a154398086046a9a4c1cb04260d3c398815526920ce4418c8311079503ea0783aca86f18ec113543583964d22a19c15b261950c634886caa5bf054c2bd92dea85f50640b39279069150b609686db033e20a4168542b8bde1b1aa14c04d03d9509e3948756a84b00fc042541f8b020724a0f542381c60a12a10c1370a25507e296941d8b564c3c3aa482b90561df20cec2130339506e1d283a30acd506621381650ad5505e3548105216950560b081baa827) (q (ReplayFast.packedGroup 6 0x3bb4aee94fb1c49564e2d08e79265a3b826e7ce471e0a0fcc01b85df1dc656244248ef510a21f643de87930f0a1c6c6e595931b9e1714ae383bf2bae3a0420385352bba38ac10694e2abbb00fcaedc05b0111575e29092a6ab8f1684a918ee8ab273c142d0859f1dfa37b62a385211bd93b8e27084d51e093b1e2d08e81265a3ba26e5cdcb1dea3c1426a958f0b3e3bf46f1c5471bed373e2d0859f2b25372e3c687850b3e13846fb85750eda37fa544c0e305150f0653e83c08fb716841eb8542878300d4784958f1df21a0472385dd1dde024c3ed8a8926fe3b5426784450b42167c6e08dc31b720ec4253841907822122544d58f1df2391c2d0859f1e0e112c33b8dcf1b96127c6e247db9e12391c237958f1df23bbc0dc81a915123b5402185f124ee0f5c3ed8eff294e0ffc06995c68fb713143ed4a89874e11aa53ed5db14fa2a246f143c1a5060e6c21087bb0ffa011c1e095d69bc708e47624a899512562c3c6846b1bc63b1c11c8ec09d8f1324aa74de38892562c3c681a90362167c76885472a9e160c0c78bee9513562c7758eef1d9e116c264846b035206c42cf8dc30aee063c5f64a7d8be6010c93b83d72b16391caee95e114fa3bfc77c87db1dfe391c0dc85a1035214b428c8de31dc64cb4ada8e7b01a6389c10380cd1511378e2d0847316e11f6e049839b0b421f6c7638ee28fb706e42d081a90b3e4cb4ada8e7b01a6389c02682070fb600ac066807715861f4425387ba94fb562c53e85a31ded29f62cf85472b6e130453e80cd1c4a56d477084730932378a53ec093272610dc0dc81a914fa034cada8ee108e600d420f858310d21f740554a7d8b0629f2adbc547037206a42cf8dd90b4611cc2448ee12b6e2b0aaf0ceed2bbf168c77755dd8be6010c93b958b037216840d494a907fe034caef8e0f1dd63bbc7108edd2bba03342a585490ae22ad456085a50b4e11dc23c84ef09e24be2aefc1b9035252a406985f3008649dc1ff958b2bbe3be4ae3ce272b8e3b8aaefc1b9035252a406985f3008649dc1ff958b2bba151c7118edf019a11cc2b88ab4abbb06e40d494a901a6167caee80a30b062b0aaeec1b9035252a406981b10b3e29f40c7848917f529f60d481b10b3e063c53e55dbab1606e40d481b10b3e397c72c818b1cb6151caed8c030992130472a8e5d2952385c06980cd14f9576e72f81791ca557662a3951eabaf17dc9678ee2abab1a4407182b50515574e4078ea0aba31194aba47f983921fe2ae7c4871b551f563ea8076ab9713b423995ca9be314d42d085231be157360d481b10b3e4e4cac155cb8b4257262968dd6ab8f03342398ab715693b1e27684731bad391e7638e469873314c17f8c388ff31fe423b85a50ef9571602a86010789570e2d084050a7957062cf84730a8e2feaadfc8770f891f0e3e195bd90c654b255bc5a10b3e2adc24f8ab8ab774e442d555b980ba4b3aadbc0d32b6b1684ada47c78f8e2132a76c5b929d956d602e8401079d56ce0668473157156c60d481b10b3e03cc0ba818b0a8e133460155af88ce4dfe2f8937eab5b11141d855ab8b3e30242bb8df8ab53167cad3c09f0c8a10d2ad2c6910515568e230959cab43033453d559f8e8e166aacec59f085e10b400685bb10a5566e23f848716d5565e5b1849116e556565b7848716f902de05980b70f7556462d0859f2afd562622d83b09713038c08d4adf95be15dc2c48b88aafb06a40d8818e848f02e41234ec784723b1aab8c4032add55b62d0956d16e11f6e2d08dd709122b023eac7db0fa955b62438b82a77f4efc3aa4f018a623c041fd8e24a9b30e9c2d08e470bbe55c4abe8e432b125644acb95992ada1bc43808e37056e00f41d7884924ea565470a94d91c7a4cb47179531058a0caaacac2b7036a16843c9803f0656566c178805b265a5652acdc5ef286155b6abe8e432b1256641d395971c8e55c42ef956d115e213c01e83aeab33130cac78e40ab2f391c2d08201041a38bc70a805b265a00fcacac40701115646ac4957d1c86391cab885df0f0a1e4c725871b09b61becac8828f2b2a00f49c155958b42167c33e86811c82564e07284be915b22d4456559199ce0aac71c5589aafa390c72395710bbe1e143c98e2d007613741d78851109a1f9445a95891c961c6c37d959119ce0ab471c55918df6564c14786b5021a0dcc71c55899c5a391cabe8e4309ba00ecab885df075e17bc42887e52b2638e4154810d02ee08b47228e310ece561631d865aaafb391cab885df1c7255f4ac495851c5a00ecac683af10961f04ab686f12b21564e2d0859f01aa036406b8e411c661a6c25f5591807656341d788510fca564472582ad185156462f786c90d961d9c34786911c8a3904719817701b20a640865585ab12391cac2803d2afa55c42ef85a1035206c42cf808d0a7e063c37887672ada165c4578437109e0eb2ac2d58f1c82391cabe95710bbe1684725803d099e0ebcac2884aab1f16842cf9586ab1300f4ac48e46ab1b139c2688e4b1c82562e3479318ab130a3cabe85df0b42077c40095858f82551cab6558383121662abed5710bbe16842cf820b1c6e55f4147803d040208347178e1500b6560c71682b70562392c71986832b0a133c720958781ca12e2ac2c5a12a8e4e0aac1ce392b060b540f9824b045a38c2ac1c0f30b42) (ReplayFast.packedGroup 6 0x29f40dc81a90b3e0f04024958f00ea02cc09584a707fe1014069847b1dbe388c23980cd156a15c455c447b94fa0f040248075016604ac253847b099611f2253c5a10a7911f60dc81a907fe101477480d31c5611cc0668ab688f729f41e0804900ea151c059812b0f1a06e40d4859f2a9e376423785f1294e034c2448ac28257563c3c287930e36168c09541719c4656d476f412b8b3e3c1477b84cb1bc502ce1e08a7d009201d4ac79579016503260668aa6816716842cf80b31e0a3bf42608dec8167391c37d8ef7099656da03ac075019202ca06dc6fb263e3bb2064cef52b1e3bac2658e0f03721e142d081a90f26167c38d853d07fe101476e8e2101a6033455a8a6f15862b0423c81270e5e152c27787f881671684aef853f1dd901d6af0958f1dd63bd43408e470bba132c1ce80c900861e343c284550ff6216c3eb80750be21da4778846f0e9a372203ace0f037216840d4859f24ee529c1eb83ff1c42034c76e802b019a2b04027953709e213bc23c80751586152c2a487f880930f0453e8e471b96563c3a483970bbe00dc22d80b300923bac77a84c90d020ec442487fd019316842ff85fd1cea4cb476e404988b600dc72385df072e563c2d080930256384477e80c909c20fd446b80491092214442587bd24ea4a0c3ec87dd0f82108c21080cb0a9a083406d8edf265a39dc2ff804d2a6207aca4486250c461b5c33581250df2373a06dc5fd009e11ec06d83c68257116c01b84c92a0e217c1d840c99c8e177cac78efd1c46138478083b11dbe212494194fe81670f0453e8dcb0e92116c01b8e470bbe0e5cac785170b3e16d40598e111dd63bf404984e107622124428884d0fba22d40648e231e023b7c1ee812b00a2014c23584731b762d8c2a785750b4e1f3492e87e7029504aeac78f011dbe1ef477580931dfa16d42d787bb078e222c06a812b083221f2064d58f019a032206dc62500f21bcc37c94d528f1032622d84e1006e177c1d888510fba02ac0bc8ec080930fd42ef804901920834a7940b38b6a16bc1e08a7d1b961d2422d80371c8e177c2d084c9076221244388b691c1e3bd42538e2107ea02cca8f84a9095a001c00280db08fa19b473a932d0e95032e22d803702e2032c055474b837206a4066846b01a6102c550466d87ea212493a845b006e081ca9881eb0e9653bc05c942c88fb167c43b40b387ea383c22d80370bbe13241d8884b0f82212493a87bd0b5e1684397854b016654dc76e932d1cea0134103953103d6522431294f30c461b5c33581250df2032406592f881670fd4707866d0a961cbc22d80370bbe13241d8884d116a21443ee884910e21ef42da85750d561bcc37c88a710d602cc23e87ed09e2521a059c0b30fa9129e53e8b691dea383c1e08dcb0e92116c01b8e470bbe13241d8884d116a212443887bd0b6a16bc1cb88650e5e152c7808edd07ba52143369487094e13bc27880b70aea1aac37c88a70fdb169c0cf477d8fda1df2a43c5b50b5e554a3eac45b006e15dc3ea54859e023b740358e0f0a2e0f0c1e284f100a211ac5b185a72827504c0a24f018b4255c2432c45b006e177c26483b1109a22d442887dd109221c42cf951f095a3a6400380d510ca21de2358dba90cb00fc43b86fd1d5a0ac44324b69878229f46e5874908b600dc72385df09920ec44248871250616d42d785170f0a16840d481b10f26024c2a395d9083e12a4256800501aa2da47518f011c5600fca42854329f61c72a42c40308e63ba2780c84b0f82214440387d908b600dc2ef83f5041a382c95486230e9601e43d3831329cd2da62da8a7d0782372c3a484c908b600dc72385df076221244388547095a12a409580d52506024c20f884b0f82213445a88510fba16bc43e8b690d561d3c70d8e0b8bbe0fd4106862496d31bf437885170b42150c235859f290e2da243ec0930a2e167c035803f10ee1bcc37e846b16d2052423987e710fa13da43bc6b1051e219608a816b0fab12240554749ab1e145c72385a11d9e3b6c76884490bba1a042a387490de2150c43288730faa0e6c9e9950690e716842ff85fd1ce24cb476648659d9e167c2018ecd08d611cc6dd47d59c16391c37986f90b5e0f5c26585470d02177422480931c3a08343ea887310ea1f044318623090e107a3eac62f0c62229c4418547095212b409594848e9705c406587d501551d2676d958f1da2132c3408e470bba382c28b8f012b8e3a543a485af0c663a24adf88c30f821894100820d041639c470e8ea900b60b5412581f28e93132c2a386810bba0e6ca8388650f9622d443b87fb0d5612a425685f90bf617f43a4874b02564eeaae3c4cb0d02576443888c12b7f1aac3a78eba9e033b6cac78ed10996151c72380930f0a1e4c1eb8ee30e3a56fc76683eb1c3a577473880552b8e3a5401a8f00ab8f00fc0d481b101c653eaadfd58f1da2024c2d081a903620f3c0058047002e017470e802b1e023a54a7dc2b1031e0452780c39b2bb20374adf4dcb878229f472387850f261c6c6e58ecf1db63b4c37d84d71dc6151cac78ed09dc7167c6fb4dcf8a9e153497c4dcb8f2629f43c2871b0782391c2ef80371dc6562442488510f7a201c6e78dcb0df653ecae38e25040e013478080cd29e5571e01f820125520a3c14e8b891d3953ee72385a11cf24cb420395931cf2)))) (q (q (ReplayFast.packedGroup 6 0xb243f0c039021504ae18e8107015e17f42ff85ad0b6217dc15b82b3025600e406c882d02161f7c3f0881b1006077c10684172b6a39cc74b957b263520b609e84172b6a106675e823910c90c7643983f3020e17f42ff82c90b5a16c406c803b262a0ebc42488710a4612aa083c5fd0bfe041c18e8ec6820f17f42ff84c509be041c13a431d8bfa17fcac58275098e0b22057c5fd0bfe02bc164c04910c9041eac7854e81933a5c9968e66815f02bc2fe85ff2b2621dc09f87930f0a1c8c38085a1170a14645bf40af8bfe17f443b85ad0b4202bcac88107082e083c064813b04ea14f4164887307fe0f5c2ff85fd082e00b42d681df1c7a201406687d700f90b2606c84d12a1909d62d08e77265a3b7a064c0c90a9d041e05795910bfa3c0476f80c90256041c01c85ff10ee16b42d0827510e60b24402884f08320eba164c0390b5a082c0ef4275880a1e143c994a90e3a4d3a083c5fd0bfe1344269887329523b1a057c5ff0bfa21dc2fb81b50f260bb4064812b020e39cc057802d2636387a083c5ff0b5a17dc2d0859f265a0f349678f011cce38641eb83ff002e035c09d8873262a134425c8e76815f032409585ff0bfa21dc2d685f70b42082c0ef88050fae02bc9968f011c3204ec55b40af8bfe17f443b820b0b5a077c40087c1100620b440287d70fc61ffc40d80c9025606d43c982ed0b6216847068e9701ae09d413982c91572105c09d8107263e14f40a886f107ae189c18e807d29161ebc1a881c1015e54843674ab98bfe17f473985f726352ade2d083cd259e0f5c0238078882f168470f932d1c3103262ff85fd10ee03cc10585a1154e4c7c29e86f1082e032455b803d005e21cc1ff94a51c3d2ade1eb85ad03be20043e086770c4d2a9e3c285a10f261c7429f4a7d9d7a29be2d0887da65a39ba43bc5a11d564cb4735486b868e08a2432c5a12aed20761588b88901749d43e847f98402083470c47ed807a4fba3a7c74f0cdb153c024866d1c891d3e024874f0e951f6e38b931e8fab1684ab747bf8f7e0a441508e928f7f3a9c14b8e908e9f105c2a7958f0092010c9c984631c7e39043df874f263d1df63ec885c8e9f0a3c38b8e3702360a443a6c0e31c65105e2a7958f0bde012420b874d0cda38ec7208e4500864e4c23192771c7e151c3a784730faa38f23a7c59f19c61afc6ec85811bc91d2626484412a99105e02494d90e9e105c2a7958f0bde012472387490efa010cad7939308c6391493b8e3f1c821f561ff87bf9c861304adb477d8bc2563c0da879310e63b44738877d05de3aa44078e950d1203741638273103a207c405880303da00040ef477d856e4c7c6738ed30b4214843be47498e9e01243a4874a8efb14d458d47498a9e563c2f78049036a1e4c2cf95af2726118c3a48e45286238fc7178e3d1c820adc2398e3305e2151c71b82c71a291d3e2a7958f009239042d0932d0e9a153c02481a90362167c3368e3d1c7639149c984631c7e11cc2a3818f1bb2160cae0474d809253623a5d4d91c751d262a780490b3e563cad7939308c639047228e3f1c7a151c2398ce2882f153c0248e470416083433694d91c6e38547228e3b056e5294ac7939308c6339c7218e411c7e14acadb44158b3e105c20a8ce28e5f0f9c1ee8ed28de71ef4953466da9b256bc71d4631828e18be99e838a8a9f0124716454d803a003408b454ba81a4bb22a4c3f3291a50341d640c98b4217fc2fe80c88093012411782392b523a12279c4732b8913be01f9321023512a61fa889088fb05acacf447b8bfe013410381ea8847177ca8240c99dca4cb473f4049809208f411c8ec881670fd4a7740498166012401a822f047203243b385ef2b0a3a12064c2390846391cad785e12b1e03247658e470bc2212c3e0958f0b423b04267847d03b211eca588ebd265a39bc2ff8e0b291a386c7808ec288fb563c7608681109a22d4358847b8de21bec98f8ec2884756bc11c8eba878318ec11440c98782032477584cf1de9032672387850b421e4c22280c9075a1c6c20cc3d70a790f0622883b082531a4415a951c8193111409483ad0fb60322094c44507e60eb2065c1cb0f620e3c959937481933b4c7768f051dee133cad640b38472394a03ac1a90362167cac140499c8e16840d481b114fa012472f8e591c0a062c730839b012611242ee80751caa00dc270958910922144425927525061f643ee87c10166145c09580c9084618bc31883c11cae4cb47808e4d1c2e01341fa80cb040e1eec976807903da04a437986fd0df21df40a343c19cc2397c72a84e10bba00dcac488492506112404981a90362062c28b80c908e6107a064c12b09c2177401b9589109a22d442487bd073638142d0859f0a8e153472d83a5259a393c34180c90de61be43fe862f0832229c44183c109e613d41ee805307890f062d0857717f104ae2d085ff0bfa39349968e5681931a0c355874f1ca502ce7308e5f1caa138472387850f26167c72e871b0df602cc6fb40759cc2391c3c2879300ea397438d86fb09ae3b8c059c577180d01d603a8e5b0a8e06e40d4859f016604ac72b95b51c2e034c1fd80c88257167c1f184731b2d02ce0dc81a90b3e0ffc2028e571c2e034cad9407581260e6c2d0859f263212e42e285bd01aa005ca5392cf1c2e395c0158473009e1efc42a95368093) (q (ReplayFast.packedGroup 6 0x22d420d8e7709da367a29dc3e7021214dc37f81530386067c23b88a6883716842cf841a894316842cf80d901ae39dcabf8e6688370e94966958b1cce39b47404415882a04ac1df8517080d1056717841b009203cc20a8e7f00eb119c03a4415809201e42508e750256168420a958b1cee13b433b8dee882b04ac28b87850f261c6c20a84731bb912860958517077e106cad184068837168c73d4417808201e409583e70a2e1e143c993c50e36369420ace810df639e2139c2a91d8501e603c82732b16105415482a3082e3b4475484c70fb63b4a20bd58b09a23b0220ac2732b1601e40958415082e3b4426384a11da5105eac580390bc2168426e84d11dee560420b441584e6562c2f0812b0b42105426e84d11dee1f6c757820b2a8e537220ac2732b1600e42f080790256012c0da85a10f2639c476884cd098e3b5476987db1d52082c0ef88010f8216c4378853b08360f5c17686230d2219dc20a45b190021f042f0804b07c6189220dc05b0096168429d83d70c4607e433b85c5082b539476c42738072178403c812b0732012c2d0859f082a39c476d82af09a63b441d292cd09724c6474a80d5003a005c2e2867d0b9610d4767841b1c3a4c6c16292b704e6207c2db824b0c663a2220ac0390bc201e4079812b0732012c2d0859f09ce0f7499c8e81074a4b3425c93191d46035400e80170b8a19f42e5829b086a3bd420a8273058a07e220dc5e10732013c30887ff0f7a1eec3fe841b2a6d1056410881f109e16dc1d682c10829105e75784171c4512861df85a1081614f220bd31f041e04ec37888ec80f301e42de93190be617c407b84d3094101e603c94a70082105c45580fb09be131c07b958b0943392c11e8f0a81f7390c11e8f0281ef390411e8efa80f30e9c079812b0b42167c03c95a3249e03ec25c800f115603dc18ec31d1c2903ee07d8e231c2a134c71595cd08ce0c7611e8e2881f703cc92795a3074e03de02783eb0ade0e6402585e1041a03dca7188ed0fa21f643e987bd11622004a9b83c70c46184428d86d50f4e0abc15482a301f61c143dd88d110f613a425087fd08363afa07bc20d0bc2012c09e810301ee077c3ff88010f761f0431286f1263e3bb40498e4280f3105c2d885b3063a133471185e1041a00bc1f5804f0bf201e409d87db1d5d17e63e887d90f7a22c4a9b950308e63bec77584632b390c7620b85b30096389c2f0820d07d60c743e887d90f7a22c4a9b84870c450c763ed831c8b6716cc78484d31df116ce27284cd1df916c61cf85a10b3e4b34ac584b9263200742e584350b6613947158ea31dea1784106802f053611cc2d881de8b673c247138eef1d3e083423994550b6354dc42d8804882f105cac585b11e12137c77f45b189ca13647824417882e106626c84cd1ded105e77c84c71dfd0c7675a8e27005a536a164c13d16b10a66abc86b084eb2be428c8af6825710642d0932d10ca08e473741079be22dfa064c0d9098e53e2057c48318f9012e2fb85ff0bfa02bc02584172b7204ac08380c8825717dc2ff85fd0096105cadc85b12b721f82025c20d0bfe17f40958e7300960324057829714dd04ae2ff85fd0096032405785a1265a041e14b8ebc8097012c08385170bfa17fc3c28793025621dc39181410e022dfa095c04b0a2e17f42ff87850f2604ac09e82751d8e1c6c37d8afe84eb012c09585ff0bfa04f4348827501e606a40d88865031205cc56642758bfe17f4057828f0bee168443e8e7305aa0a2400b9534809702bc2fe85ff00963b1c1558a7c81931684064404b8bfa17fcac987db0bfa17fc05781b50b421e4c43b82c91d8e012c2a78291063a4cb4177880f1ccd012e2fe85ff10ee04ec2fe85ff05923b1c1079593053221cc1fa80310c2a16b42d9859f2b164c7c13a86f109a203641d78b6f16f62124428884b016e1f943ec87c1021201e431381530aee012c3d6928e853317f42ff85f7156e0a642d8c877063b02bc2fe82a11d790b2615280ae853304ac2fb8ab7015e0a3c2fe85ff05923b1c38b85f30d961a4474b82991d790b2605785fd055a3af2095c5fd0bfe0b22057c5fd0bfe17dc0959593063a21cc55b8e730b62105c05782c88b63101402095da815f17f42ff86131d8e17dc0959593063a21cc55b8e73015e18542fd85f90b5a16c42d0859f005a18443ff88051006206c43887e3116a20b437c8275157212e237cc0d909a612ac08584ad0d621acc09386f90e524eea55bc5a107fe0f32309c5fd0bfe04acac987db015d184610681de863b17f42ff86130c22139c268831d1d8d184605785fd0bfe04acac986111d8e1c5c55b4ab9802e07e255bd31f2b2520b616282d51d2e035c13946118c2600ec30846158b4238349968e068c2316b42d886108c2717f42ff812b2b2602bc2d685b10a9e563c3ed803d04ea3b1c26786118c224e0c1d78613277118462d685b10c221854a51412b905a17f42ff812b1d8e1bec28b87930f0a1c6c0838b7e905b1e4c28b878502561c6c0838df08fc339cc02d9534825717f42ff812b063b562c13a412b820e1684095831d0a4633aa18ec31d020e20b42ff85fd082e0ff42f981070a2e16b42fb802f041a077c40287e30fae01e455b80050fc2153c02194fc905b02bc2fe85ff0b6217dcada8e732636016ca9a82c51d2e037413988210fc6) (ReplayFast.packedGroup 6 0x89a1cbc3970e4915262ef854895731b9455c4de38bba54222c6c4c90b191f2614e87c894df1e7c5374dcf8bbe53726e5c7a128c505fe0e1817e9b771e8ca0f4da98e8650ba6d2c58b282d21fe290887e91d7526447546f583861bd2308c5e10c21128601c84a081af177c06b4d8386f653326b8c535289934562bd933a958717b45614cf9840e54c263cc03d1e2d2fe63729492970b0d7ca3f4b7b8b2251125b4c1c1274523763a088dc91af0e5c46b4b638f620e22562c59f24dd2b0e01e83ac9583056c1a544a98bbe12a255cc5d30ba2198c01383cb0a252ade2b88cf8954f0734a054aa380ba100c97f4a878dda508253ec69105661b2a537c52b2ac5249636b82d090fb21f45514923a45a49142a3923891db05742b4488f8e76223a457c065079d0f7e1ef8f7f07b23dda450c1ab0346062a447c15d095e16442b448858c7a10d243ec497092a120c55d487b8b2212f243bc60307a121d603081ba90e714a42998b6e90cb21946d3852d16c12196294853317012156154829720b920b608d818a9007073405e81ba8fc7200c41687e307c63dea416c82d10070fc4401482d8fc63dca410c3d907de488a40dc81b053a0a6c84b481ba0b20abc8ac480387f60f948f447e387de0f647c047e1856206323ebc69505151cb60e381468dff074c1d0860b25751bd62bb85aa8d8f248c49285d68b1b11042a395d90b1a223c43a46138a5a160c85445b38b66184c66280ff1691184e0828101162116ce56a8bb102062f5a29dc53b0aee2f642438bd48a7735c42438d828a6f1a4436244bf8f661c6a20ec59f28290a660e7839484e7070c0be410f887a11cc6de41099dea56a474640d787ba4e2a03ac12b035206c420e807501ae390c02480f300f204240c580491dfe05d45fb848718090426ad195cd08ce3bb40848f0281af01d4ac5812b0b46035c7208ef90092568cae6846700f23bac77d810988e619dc6ed40d78b4604ac03a84ed01ae03cc0248e452b4638fcae5956c81af04ac27685a10a9e01e46eb84871bdd02de33b847309da378203ac41d016e01247218075016e153cac780490b66177c20e812b0e5e38cc72095990d120374276803d263901d609583bf083a16cc05b874f0a9e01d440782d52b1e101c3c987850e46177c39780d71e063acc01e820b05324b4a06bc0d70e02510206bc5a11d5e3adc27686771b5502de2d985df083a04ac3978075077e01e401d83af10a21f94403861301ae101c05b95910d22043c06a80d9021203e4954820b1d5e0b541598288821f01e42ef803b075e212c3e0812b077e4c5408781d92961043eac8879328d502de09583bf083a035c20386130b6601e439785df00760ebc426888510a21f94424810f262a043c03c812b053602da087c0d5097e043a05bce0910e21ef41cc804b0b42167cac58e9b09da14dc1e183c71b5212ac37a80b700a61cb429d40d78c2601e42d985df083a04ac39782731d3a035c14d931484e7184c2d98079083a04ac39785df2b223bdc06c82732629043e06c80d71d3504260878109051e035406b84bf1d361a4414482a305aa3aba314c521190512fe2d0859f0d1e12fa309c613083a390c11c8ec28c2701e420e812b0e5e0efc20385a10a46367a2d9c5b32b163b422d9c6130256107476984ed00f21cbc2d08d9f02560efc203441d883a16cc2fc46158d221b1a309c0491c751076309812b0c520fac02786ff00f200b420e85db2a0619dc4578ddb0fae122403b441d8dfe18a4a54861300f203cc09581b9035206c406987e108e61854ad1959d0316118c724841d1e0d185630a8e3e8fc30fac0259537156a1ef424c88a90bc2188a37fc0490e9e392402486290c26176c095950311521ef4a9b84731c7e56a41188e308c5352a431486f980923852314d58b2952388c70a823d1c521be4ae6959d0c511be623384631c2a18a671395b11c41189e63c8487190d18560668a868c2716cc10685b7295217e675d82391c7516ce2d9820b0b6617e409583dd0bbe01e401d83af10a2201c25045f980921d3c71c823b1c9116ce3ed85b28b6f386c11c8e148b6738dc11c8ea68b63121c5cf44a18546077a20dc5cb0cb5105614d82a91d250b266ed848915890a6642587c12a0501d62d882991d0201e409580751ce20f7401e85df075e212c3e082c91cf24c7c37887172962082c735429980f204ac03a8e7107ba00f42ef83af109a22d420a8e77059239e43408299055a39ba20bc5472ab2541a03ac4151cee128403c80f3059239e4095859f082e52a470c802d0b6639d4239841b1bb2176c2a38e7f00ea39ea2d9ce1901e606e40d481b12b4639ec0c58e2f01a610760ba95a08837013c1cc804b0b42167c2398dd71bb254dc252885d10aa002420e88a0882f105473b8079059239e4095839900963a042ee868107c6106c73a84731b26101470c84172a6e18a4a78441bab5256747328e2f08c608dc73f4417805a04ac02784151cee1a042ee84a100f20e64025859f2a6e376442e885500122284047841d086a39d220ac079059239e409581b50b421e4c2cf83a5093a4b34178958b263212e455385cb003a0bcc21a8e7508e6375c68986db025a4e2427a42c982560f9c20a841b1ce216c403c84170592386220dc41b0b630124717441b807a177c20a812b07ce168403c83af109a))) (q (ReplayFast.packedGroup 6 0x3ada919c517299927764ee892c8c2b17bc30a48db8c0619d2469c6a10a561604a0e4447888e48cc46d845f08b647d2383c8d30e0d553696a9460aa8f01540f652db8f3e14d496d5535862614d4a105531a1d6175a1acc6bb05810d5e1ab835917b9209e40b8826a99b1c2c6d6418381fe060a54fd063053644da54cd51f004d2a5e07784bc94eb09dca66834694cf29d45338319060e2a5a53aca9f14ea0bfc54c552784f61a72969c78b0f224b4a9aec8cb06022442502d1d307c646f24eeca0505fe27723fbc49526b905be0b787f6a59716249654e1182b638441a355218d7609ec15d551f8f321e5c0738e949a8f15148b545c98b92173c33a4bf59a8e2fd41a98bc49a8f3bbc1a88d46aa3b17c4205550d9ffa470c22291b2952b2a5429a85211705542627c840aaa0f180c1ea55058d220a2265dccbb198e34cc1ab8bd8aa0712442438dbe9df32cc41808b4e9cfb3be473e54ffa9fe0fec1f18f7ea9ff3e2c1f2921e9a431b5436b8d20a9fb072c0e181c915a953ee6c3837117b153e65438daca9e7007414554f18c060f329f8c5b929e135ce6c38bd906be34ca14fd17320c60a7c89b4d0b824e0494685470ba7061c2a1b1c34d06c60d945e7418386c651549f881829ac735cc24384911ac553c62dd8674997753c45db8351197553c61b1834d179550362e3940ca9df18f421854e78016003406254e380c20f42a6ec63f044d536e2c38c6ea9b3026c0dd4b798a422de2a6ac277261a53360d582eca96304dc9a782f0a9130c1ca4441998202162c3d1852d033136ee395835d1b75386670c86f4a5db1a8c3d492eca94b15dc0a9928ea9470e94a418a5aa92718fc112548d80b204e2a44c79f2911522e07f8103177952260df852f02021a8492f5487972652160808c2891c71ca4471535d890e2d5a4e5c5450a2524962028468895f12bc2c78568922f04049ae48cb922e0c1c4e54829924a20a4411889b0fd6232c473814709ca1c12a3fc791026e51eca3083a124d2074c0eb82f0a8f719c43398791074a4d3c93481d305e151ae1b192dea8c7548c203545583820d8c1c5544daace1662959c5812565512e2e285cb0ce9497e09286d724bd51161858ce6a85f05446c1413385da0bac09992b68e4b0d143928346a85b058c11354218f4603fc2c48198a83f1e2c3c882832803500417854178f5250560929338a81b173433a540ba71e16aaa00c1ab069529be0e48a6ea7df18d432d53c582b609dc1a353bb83a6075c1754199837e16ac44b88950fd21fc40cc8146a5db4bb42d553b98f161e0c3b553b58f321e5c0c28113290206ea9d1c6350cb94e8613f8346a14b1e7c3508704a11b4294261908ca7171e643cb927f022d18c618581c701fe0d8c31853898a22143409a83d0a7070e941d0850ca69f075c1d2869b0bad4cee13d82eca67314b40e4810127224d2a3bac3d500ca0bc2385c6630a251c1e38587750e0d4c760ae84bca633163c2b546a78d4e1a8c64552ef83c6412a976c897112a233446287050eee4bba771c5131dc614326eac097044d337e6ea86a719bd4b4e2b681ab0a291fd60818ba082fb1fd40be52cf8d52339a966c6a30d4230a2965d40129214ace1b28e1ea51b04dc47248219042484c1f191ea830304040c0526f8b264e8292fd28d0e09497613b929ca47304dc178522d837e1e7c2c48535244750043ac5159a44645645db522381fe040467751598206301282cc3230e393e0e3d48c929ee7013ca5a877d8efa01da78bc8c50eb13c2607f81469e0f216c73d482b86f21b6c415947a9dff1e8c2c085aa9df30c6417f8d229ddf16241b58e1e9dc704c425e4edd803a05644164edb84ee4c3276ac277261a3b1e0d582f09d8304944924ebd8ad615940b093069d770d6c6204eb79bce11fc6e94eb58daa13da757c125028d3aae2fe93d49d47148c6f743b1807a0ec274fd27f02713a7619d81ba9d371b5c18387088c5f071c07f83630c5e052274ac0eb03753a4e92f8ff11fc6110c7f34e8d82ce057c25e4e85826e0bba740c03d03bd39fe01780351e4539ee300955a913b07041b5889c9113222441e4e79a8a612f273bc47f18e539d620285f4830306040ca8182829b1e2c3c19526829305340cb8148833306640be4e018ada166a54acb8b0a463802545cce509122a52542ca8b090e2a12739c48718a139c618d8b4e9cdf018c0fc4e6d95fa316417f8c3a9cd7071c9da4e67a5aa0bc2732c0590a29397e57e852d190d3646326864f1b2138de71b8b8b0a5a37ea6b9cd6908fe35ca72ecb510a5a35fa72dc1670695396603392b69caf120c6b94e55815e319a727c717065d388e0318e2298ef19343278c768ee7013401846238bfe11ec3b9862295772aec23f8ab29c9b049c0928d209c6f14d42958b7c87bb3e0c7ca83dd1ef938ce29985351b6935c66b8944a981f303c2c18dfa9c631f4403b4e2f844e38b60068015011138a638b85f49c4f016c02c82f090b7203442d92a69c470b6c0fc4e2181c60a2270fd37525662d8a70cc7312609385638b85449c230ac40c44031806201dc96588909c1f213c254425784ae19d2706c0e70511382e01883f5009a11ec405c80b00ed38260e681889c0f31cc3288c949c0b01741e84df7aac20eb26f8cc5d06e62e626f6c78b2a4a0d1c0b388849bcb005411347258136) (q (ReplayFast.packedGroup 6 0x11c3c587832bf258643b6856f2c83032c72b4ebb9746032c75d55f984c202fc06981cd0f16093c9cf83492c12011cb088bc32c4155c62b79330a2271fdc5ae4d8b9b163632023c0470c6a4e7caac91130be216b4ab886bb0d7e523c7a2840f04ba236aab8d1130b5a44d2a68c09529a1557626384d92481449626f84d7098a42827d1d025205a13347d15113808e10427d5c239045a3eaa80bcffd045e4452788c22d1e213e2627084c91f113cf679e82011f1d3ef63cc87972ab90f1e09b853e808f0f5c31a828f018e1e2c9cf9609008e1b0c35d86bf0ece1974b1d948f1e8a09740e893092ae2034c29f82b707fe118c9bd84eb0ad60f1c7868f35174716c45d243c7a49e2e8c9279639078d3ed60ff8fbc878f0f1c8934ba3a02e58e47b991131f6a05e45d0857117453ed67da95f8a227444c1178ff6a02f08347b99017045e44927a2d609273e558c3c5879104c2093c934834903ae25c4178832d1e6d011e0238f452c7f07449844f458f225824ab1804705de0f5c14780c704c2093c3c187910e3a22f47a2480b809a202a89ac78b0f061db27a2d1351e2608bc7a25135a26a57ecb1ecfaf2c4f08bc85d4047ac124e7c28b80c70f161e0cb138539064a098412180bf049e034c1a481cd0eda15bc2d6840b2a0e005c023800b022d011e14782c10976011c7998f35268516b623381eb8be24e8a023c4bb249e0f5c2059507008e58e49a1807720961f443e99275100216b40f54f359e1e08bc79a4f0f9e1e080479051358bc217ac81e822f226958e685f81dd2c7128965228487144914ee29d936d0ae2254a6dccdc5090e36e2b1cd5fb041a08bc7de56278c6a1e2c3c196390eda4fc4b1384670cb958e6b1d82f32c12558c3c8825d065a0bc40eb827b2c7158ee1d0839f081558e63c587830eda15bc93486570a2e032c6b156098c0a5824129931583a2098279fcf3f065941a65798c750632313a832d06520de133c8344f1f81b2134498a49739e3e072c4b95637858656c415d563585863cfe16a82c09e6f484479b820b03fa3cfa79bcf371ebd4846104820d03fe433a2f3c5e10bce17b49085633a4d20982b18c605256d58be3c5876aac5b181412992b69e6f080479b562b8bfe58a610093d4ac4f18d4ab84e0b840e382a8ced62709ce13448ce5627a306134c8bc56258f321e5ca2984bd271a4c1a799d6251e523cac2678f32ac4b589427384d11f1158967be84d31ee94d0e5d0934318a557ee0ff95fa9e9b0bbc45e4f359e9a080479a56238d021acab10d6211eda080479c562183fe083486f485f90be1082951c1ff2545587e6d184871b251c1e30d8706ac3b0aec178832cac37045c16056198d7e15129b5d50304c12eee3d6933897572f8c5d592ef177525c64bd898b0a5625ec4b8893126d625b27c0d4ff07ee0fe41f08f80ac2f1afc9dc56158f161e0c9848e150ed5584e86591a1040e3d6ab08cc6718c3121c6304d99892211fc6cc560f8a6214cc57f545b83c6516ab06c6bf097d582e634852b18c55826129826103ea0c7c9844dd398ce31842408c5e8c3b187c30e8dd2a17f08340ff90beab5b56b47a483ef1e9956b61fd95acac0f581c7b683ef1ec9581e1fd83f1236d28f69338a3cac0b08c47885603847a08c47889601a54657fe1188faaabfb3d3cafe95ff0bc244ce1179132abff178481d4f4f9e9e3c8aafec28f2bfa08bcafd90c0abfb3efcafdc04d149509fe31f822504fe175a9d4c231275117962ed85e524094a8e02692a2abf3178452555778f061e44abb55f78a462dba951c5e7149700bc95181de947b292c2908a3c9533075c54c4e7990ee39e400b84bc9f6b013c0268fb4a5d700ec27392eaabeb0acc3b555f38d362a5aaf8d127078e3d341178f20a24f449c1179018878f013c03b87d10fa61ef440083c70b5b16b40ef55ef845a44caaf6c2312201540e3c587830ed60534a8155eb8d8617d25e1cbc317a20d6c6944d698f161e0c3b74d579ad2124424a8d56abd306dc12355e78aee370a5e1c367069e2f0aaf2c78b01a64e7c05d94dd06914ed608893b4abc73fc421f9196abc3475411e8ffcabbf08f48d555d987de0f8c8ba525f860e497a72ec833102e091a5a4ce5d0a6a2d22aebc23d2001446e801822f22354e363cc8797252204dc9c655cb8f321e5c09b938d28c11c1e3d58707071d571e1ad8d2aab8b1e643cb95c1a8a612e2a78c367069e2f2a9c4c213048d39e63c88603271253c24eec7990f2e39e2465c8cb13b956fe85084cf211109ce0a9857704e556e672b8d599ab2357272bc4951cad56de08b82c2a6bb1ebc1c74d8b890e362a465d35d0632232a969d2d30a7d342668684871a1156ce0e38144a5a74b4c2cc55b181c6045aad6c3f1224135662438d5884ff09fca164b498a562d22122c2d3104e0912ad1c5952b434e7ca4746138202184a6b4cd69091a3572acfc76d056e0642accc1ab014155863d5838f0d9e0c641b39560ab2322ec33d55898f5e19eaac1c7830f2255ee35f871caaef1afc38f53518f5e19ec45f9350aae3236c2054b798a6a14ac5bc542da6a650b4986556da05e0fec78e5563834606cc069556195ae1254570555baab6113421d91aeaab7471421c91b4aab30e841cf84088eaf1cac0a8817d82fa1d5aaa9d51f0519553e14682c0aa071aec93454cdaa06) (ReplayFast.packedGroup 6 0x27742b081ba975b43647a69333175a08bc88b84e320a143661eb93b70d5e2eb27ebc7a926712eb683891b5099a4c2a4ffc04704ae033c03f825d2c620c9418f81d1080a0f5c31a82f30e8e0a3c3c587830eda2eb470885950b26524c32e85bd13ba3f5c86c8f4d13fd43666378491190d3f5e86c8fcd8d5e08e41168fcd099e3f5a86cd5252c0a580c26790d8aa4b0a3ca7f952508a24edaa92cffb099e4012a7fd111045e3fd2821c78b15325494aa94bad8f161e0c3b68047010201fcb18940d080610141eb85170e8e0a3c332879127e2512c9d1938b086e163c160853f13ba2a64aa9851502c604841a482112c1e189c4ff8bad180e17b45618239109a57fc45a96231f6e40a61009028980f57f40b99042975b2ef45d694ff180d27feb0296030bd227fab07c3d72096583cab69617276f17b401e93b6ac2f08e48098f9f2c2b134c804560fa39e412498584d320e155b64bc951fac1e0804470543d9aca0d9c5f64f4d847208b47d582011fa527fe01e83af109a22d4b1190d891c3490c26890b88d5f08b411c8fc684af011c03f879104ae1afc19695f10d5b51fcb184257808e03440678403010201fc20296092b1244d412b82b10d5a165470493a302b216fc54c46ad84ae547c158856f07ae145c1798747051e1e643cb8f4d065a1bc429c84bb027206ec356956702c6166454c843711c21abca1e956d06ce27faa1ed04b12f250f4b07c4cf09ce582e10090a292f3412c821820126c6484a357d6052c061abc35a868120ed23864c4848712f11ab625d856f0c6a1d1caa9867d0b7a197421b858f11c21abc8e685ed1586213445a86ad287b08e4aff51cd847257f2357d605239a1abc463884f2c0617a41d451cdac0a412ca1e9049899e139c83b48e1a0923aec06588e09e9b0c8413d8f4ca1b3473410090d8ac0b477c10090e2ac074354a1ec201236d095e3cc87970f220b0493f8257271614e41908185287958063cc878b0f2e57147de94532832174c013400782ea043400380aaa087410c100908aabff3f04100903cabfb3ecc100900ea1eb493410090f48d6b17a401d84e727021ad2ab6c0cb17ad39de73b8f3189223cc2a3fc6c30d7651fc29f53a9ac1e582a45fd3a9117d4d0e3c58783056e1daa470cc3126862bbc6208c5511c2315a7b9cf7310f14d16190956ca093032c5cc4f0d9e1a0834b1093451f6a05cc0ff90489e7b3cf410681ff21e54a8e951832cab9718140fa533581964cc417988bd062a0c5ca6a933515c53936726814a9d473a8c5be851917053a8e2968ea29a0334041818b4e9e9b0cb43c882571e9a14fcae58a96abe30acc12b55e5989a31a418c8af0a76b09dc9a950b7a4ce3e0657b853519113d3619684e9a8c214fa12bc32d247214fa0a6c60504ad011e023814d2c123cda023c0470f161e0c30f814d2c7e5624b04828f0f2213a47c980c71e9a42dc1fd912e89d30534b1f9589276905360a686bf0f161e0c023876a829b0534af2804709d2097484a8f809ee73dcc7c94f818a8a35c49d444e9abe213a4023814d03a2034c05e88772c2a3e04b0855f984723f52afac5e107d6013c52555f1808e585caf2d6092ac6011cab6c78b0f061e44196876b25470acc1784c3595e6313c17f8c34a25f442c11b8fee829b55b40a6963f018e1e44b049589225e0f5c14792a3047a3c4a951d2a3217608dc7d7559f9ec243448c08e0b235555b60a6963f2ada56261278260aadb05349dac0472c1244343c8963f225f560c7a6510d9fe208bc8864f73847a3dca87bcf8b04023cea85bc23d2c0142563c587830c7e524cafa942c89d3011cb048878829b1e44274960d02993e4e11e96049ee707fcaff4e779cee31f27a2c43d08ae113c8034f31890e31b245fd12f045e40c20a6c4e92ab21e0cb04939f07ae011c14780c70f1605343b588bf0d760acc7a2930d04ba524c79883d7051e580cafe4f4188ae10f480f44e9808e1e2c3c184e90c3f1afc3b544e98a2e58249cf9563008e35a42b783d7051e031c3c587830f2258ec0a6876b117e1a7c35d82b3056e3d14986825d03a2524c069853f0b9213ac30f83a707fe145424e84e91e6358e479a487990f243dc0ff8f9290f308341008f4089d3493c798862709d221e444b8f730cee57c27b9cc93174a1ea49a54f31a49e2e8c88d90951e623dcc81d8173216d425680d81732129187e9cf9563008a102ca4084f901e1011e9da861f2c7e1e4402395f92c1a58247a68d712ac33d6c1fd91a0a76b187cb1f8791008e57e4b06878b273e22fcb048261049e0d247a6961117863d54862820722dd187e3c895f92c1a22fc30f4d0b8f161e0cacf48bf839a558c9cf80d31c12063c05f940d0b924ed230fc2f30c3e09740e8831f2c12342c45f54ff8dae078c1224d3d8f161e4438594191dc5342eafc80470f22558c06995e5017a21dc2898dad29fe444ca20946d1a161ea499c8bcd86b634f245fd5f9008e1e44ab180d3017a21dc2898dad29fe436c8e98f69040e584230fd5f9008e191c3c587830cca1e44ab1939f2c1209841278349017e034c0de832d05e20acc3b685ad2ada58845e18bcd1cae187ca789561117e5622ab6d6112c0e583c11c956c9e9b558c7a656479926316418c8afcabf3011cafc9645ab061512b21d3f1274557e6afc8325008e1512afcc2f30a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dac85d48b39166213c56195ec9a8b0f5c8c090d1276e350e10091aa8f2f095c02380072b0601fcb1f84052c5a1e5caf588d504c1187e7a2861e97ff41a46a18bff1ad5350e18b831b16891bce42491030de642ea69ecd3d089e115c7f14d3da30211447f84797808e01fc068962d019e101412b80072b0602043c88d3d0d761e5c238846d0b2a14fc9c583a31d0a410c15c47979a7a1aec12b8047080a57ac003963f0f2d28165d5910c8f2f0984ac48a051d2616b43cb4a0587462814a774d3d84ae4ee2690c7a90b5516b6886867711a1095e0238635000e560c03f963f0f2216b436186bb0ece197412b9609019e034413095890ce6235469e929f1a420e7c200926903ae28f415c851324c25492690c047010201fc003840708d60e8482192690572007ca92888513bb0574a474257808e001cac186c30d7658fc20284030a7e033c068826108d60e8c4ee926904ae007c44245ad808e18d404080070f161e0c69082bb0eda0b0c07185ad1a8619742ca95b69a87001c16182bb01c6011c040807f2c7e1e2c3c885b90b7a16fcb048261080e4ac474295229a7b1e449dd898d05d6541c13d8407073e175a46ac791117a23549dd82eb04f649a2690c047000e58fc3c587830f22033c06896092b120aec3b682c30a7e5494742859527c6554c2de93a29a17433410091a6981f08047834bff862a2db2508c00f002e02222e4cbab2235001e5ff85c9008e1afc0038a11181e097484a8d71117d303e35f82b30f220cb471380890022004c9b54a1197fe58642e4c5c9008e02040038d690f225824508839f080258345ff86c30d76214c2c78ee3181e097484a8bab22363d3485b88be981f1e44b0682612b12540c51e88be97ff1e0c003962e979b08f41188fc694231e0c2e48047000e35a43c587912c1a1dac35d8a11019e034420386032a462f34196825d212a2eaa5e6d6252521284600387910b925834b0483d7051e2f34196825d212a101c30192b908da187c73b8f4d14212f36023807f063e4d1409b924496d708049db48d1847a08c47e947979442287c93446ada26640ea30fc61f087e11448fa461fa02210e481145c9808e020403f800726861e643c8861f039a4ee435f853f0d5a57c412e940d0b92033c704815925811ab635f878b0f2e1e0c35688ea8c3f001c3c587830c3e2342502c01f24d123460038047080a100c040807f07ae35a4179828f0f161e0c502940d0d12425413081d10ed60acc468843716d62eae11d823d04623f125b5ca111e9a4edc3574a11a3722e8c9db48d1a6a617243cc8599142223940908e77179a2eac4688b6a9757115c22795fc91a323443d48bff090e2eaa5ffcd4306b62faa5b5d603089e2fcc75b8dc517e23f5c5b54bf38cee575a5e6cba3179a124423f8eb71bb62dcc7eb8bfc979b2344af787a90c362eae6e28bf126722daa5d1d0e104024772508c5990a7e53bc01384b125a52816003878b0f060974196947f0ed52636a589290891b125424684831b79248e0088019011120868e983ef236516968d98971276d14ee2438a10800f011c29d89ff0b4a263432b8791000e5834179806b1c5a248c12e81d1063e1a24a259437019e0eec6b8952517461d9c2c782c11dc612dc5d58821140a4dcc7a6862697575104b0892ef22262eac3d4848727c2364a5d1c7912c1a35c43c587830eda11ac1598ded174628147a694411ae2189c8558e54974735c4b08911312e251b43098bcc931b165468549238a7616943c880072c1a011c4ff832d150e36b432b82f3131a15bc4918d58931b1e44b06832d0f161e0c3b686bb0566389c0448011002658ca491c7912c1a56245028e57276a4cd475d45a5a746169412e93f08b4b4e8c3618791000e14ecb06878b0f061db42b782f31ae2355a29dc007008e01fc040853b04ba0744192831f281a033c2d248d19a8a0d6c5f945a58d1218d4179878b0f064fc433a944b0b92197430184070b5a118c3b68d0b1a7a3af434f82b3056e5804a1694930b4a1fae54a92670b4f121c6ee853516dd169603592a3131a25c42d385a51246303c690870511a21fac726963916f9248e2438ba30c36248c817817917f52e8e6ee858317fd26363138ba31f4605d44c652a3a05a08bc8964a9791d24dc426e84c3214d14ee29d9609000e1e44b06832d04c216b43b38a96a48b541c2034a97817e19cc3c8960d008e03442039523252204dc9c6961d04f62a5a7ded001045e44624b8d1d30402436a29dd609008e01fc00387830f161e443b686c30d761afc19692a31daa06ac0d181b3026e523c7de856904c2541c203839f24d225c451e853b26164912b1cc58315c1585e978846a8a7714ec512530b840243b2003c0072c324c2a977cc9f1b464bbc6864d578196355a985d30b000e15141928260ac1f01044555525807e4e2a985c00704ba1e2c3c1876d0ade145c17996411ab1453e1ec83ef237d35660658d58975b052c1c3d33d070d27fe3018e048d13016cb1842578f161e4428a81ab0ad1001e02385170c6a0a3c06383d7080a01fc12b825d03a20c94b1880cf13fe1b0c35d876705660adc9d1942d086e11ac29f949309d627745d686271e9a580c01e8ac31092214443887e50fba436434491cb000e3fea86cd051045e3e72344c0d909561a248a780071fb527763cc879709fa) (ReplayFast.packedGroup 6 0x152e376923889530fd42a584a8aabf17fcaaf5609ac124cb2b39d3030c4959c6320855d086559be04f8645044d59b634984bc9caf157472b566b8be61b32b34c29d05560abc82a5667acce0a6c1549154accf420414b90608d4f0a3c353566586a24d7aaa6d54d253952e62dd85cb0d994fae17f93ea86af52e41b183571781598e3d8964aacc3172c25e53db8b424f6ab2fc31f03f14f2e34a828c82ff20bc2c4815127960d7ca48823702fd597612892b68a17142c1ea565ba8660d1c39e86ccacb307340c6559b9cfa2e2aacbd59b2b2d595e0d58346a7e71e940a9857d27e5595637382ef05e209ec19756538406081c3844fb5841a3ed29d0c73d274159463db964f83a20e52099c223044a0074099564d8b7217143664de583ea07cc2e18de4a9b31edc14c48ed8f6e23b2977c69f0ed94b3e111809729b146b619186e30e4541968ce9064a29f453c8d641338b86172c1458132a59b4b346165215a42a40fc227901298eb31d4673831b184931d6187831318e9337e97792cf19bd4ffeaf99460923b10149ff491b923a246c0135479893e51e2b25c1492c93071c9fe445388aa114c808521588a2115c90a56459f6e133c7e051ada36e0f8c8d64e9f9d3e06eab20d6411fc610e47f3564188a210fc8bb4fd5845a3f52b1cc4512c6700dc1d69411a82202aab18c46b208611c2abbd577057540de2279036a66b4e0c28881bb01ca52028abd33522ae0a6c847461d8c3a31d430c8c72ac5f130c26d902aa45f115c227900a9ce30c5c7384d8597160c546c24f419e8240c421f922eac4b46f423991c2ac3b11cc42f560d84b609827a2c1d51e895826948926ca4772a1c5b58b7a9d2b0e040978e9522471b8c1764ed784f20ba275cd3ed03112f365e69123045e4042743ceb9047608b476b94bf1d0d40de228844d206d47fe93f93f8a15b4234856920709a248ea846d08d09ba131c8ff53f1802a4fc2762c3ef1c8d217e21c885f1585391676282391c89488e3b38ffea2b71e8c91144ad8d0212b282dd15b20c2133c82d515b89ce13448ad56018be253029abc571156e4fd49ab55f18dc21432af7c3830ce61e6a234c16508d157b6a98947f0ad557ae94e95f3252119662f7865891db0c8c14c468d8d1a1a3c47655d982ce1d0c1a341838616060aadbc40b0a89560e0d18188aaef17042e986c4aaa7061408b547f874617bca3f446982c2009a212c4250b1e195423453c1a7820e2a9d7c167275d54f6323846caa631cec39f85d6aa4b010c93b552387ae1512a88c0110046045aa81d5630a2952c61258b6a82fb04040be547f8c72175a437c86f10ad378e1538de290c321b4430547b8dc21c6a9b9c05d26e550a600b8116a81b101404553f1801a020a9f2c4f9096d4f4600e84bca77300fca8a538d8486098a9c5ca11022d4dce20080888943082c250536b873e0ecca985345808617c49a1c46310a502ce2ff804d109202cc93a9428a67b0e04371879aa64b019c992533b8dc21c7299ac2af053a415a992c60b07a14c2e3748512a59f1a8496746938d2e1a4c3cd52ef9b92335c3518dc6a4d749ac19c4aa196aa2a840378c5ea5a71a34345879aa53f1ca42bc8750a4df0da436752678222044c061526581724c92759c36b04e53ac67598eb10375491636f86dd0bad490e3db83250531149e36a85270e1148ce99e92aea3eb049c36a87ab071e20fc3f48881119a1cb4a3c84d30e093ad609385271d69460699e935ca2671cdc39987890a7212fc35e8ee307924aea897c7b5064a55ea886c319255d42ae0e680d2a12b1adc25f44b58dc2144a03ec4b50ad901ee03e800100f518be185862ea0d3044c0c850438c7210d27d1c6070f351a9e3538fa2a04711bc2358fd78be249da7e3c4c909c2490a7d1cce719121aa464b4f4583a6096a760d3d105e13aee2f795110cb53a4e1d1839f0b9a16fc32d84689d0b1a3c25b4e679cce0d841a78cb89ccf499466248e191c2484a732c5b90b86196a72cc22904b51c1e18b87069caf19042164e4d8c6e196a3fdc137150e4a445b58e668f9701d472344a3873a108443487cb0012128c3fd4ded86a62e5a6e9d53d1c1216726b5cb9918ba0d7c6204c1186a630426acc7ad0f46361a605c5830ae2302a6abd5d922fe0f648c5487f8ae221fa0a6c63f02993516373933a9a070c1c7604611805e18425fcc73724dd2dee3768e8496d7182c72c479782622fe2316c73f16f5095e1c193e4808f01747324007800e18b4abb82572c7e011c3c88e2d12461e5c020808900b6017468188bd246645aa3cbc04704ae1e5c5b58e2d08e211b42c7888496d7011c12b8e2d000e18b4abb87972c7e53bc30f8bff11ab35c48b547978c5a001c12b963f04c25624b0495830f221e5c45e88d51d0a195c6d6848d04fe374a459d1a10402432a3cbd5831ae24a7a316c257000e59122d6c767058509fe10581fd21dd095e13f8257000e560cb1f862d0b59194e18a831716fd18b63c888bd27760e7c9b545ad800e560c3cb82572c7e562494f85ad1c6d10f622b843d1fcd09fe00380472b0658fc13f88bd0f2e095c03f87912bd618b4742929d252204dcb18827b28f518b620386032a4509fe12b80071a7a011c3cb807f07ae1d1c147962d1a8a101caf583a10c0618b40ea824f04fd18b689785db0cee22cc3298bcd0c5a)) (q (ReplayFast.packedGroup 6 0x487e51b8a21106a070c22e87a9149e160c2d5889f108a0d445b183171321360e0e187a9202e0ddc4518a61135e280c1a886ce94c319ac5304835aaa22484aa88e19146e1e7c3958377106a2684501921f1076228cb608a48906b5b0c0df8151279a20d46c18a28aaa30d7c51b816b0ba216fc51086c5004a0e7c00983a50d42045c8e74a339fea11047fc4a2194665b1caa84a199442286270cca3707420e94b2b4a33946e0e841d296cb2aa255645248a5910fe15c4529946113b63864b5e8a03135219bc51956bd88ba0c041a78e1e9c330e841d2887f14a651844ed86d706ee117470c96d512b15566aa89559090e28baaacca3708ba5564334866b1452267443f85711406273c18080caacaf1b5436b96bcaab35b2c2438377146e1174514887f139e1b5c70c96d51295409e23f9026aaa3409c23f8a20a07319a433789a89443121c51050279466124450c4a5da01a409c2679038946f29742438a36a10711cc84155478f460da49ba930f284d420e1cf83a1212e133c841509187420e8c1d2909908e64242139c0ff04e5514643894aca7e75b244fe53b389061254519538f8f521bd289ed38f1a41266e1bb837b133521662ee8859111507160df81c511e9405e1d083a50daa44f27e7cfcf202d4d9e093872c8d8f17442df85cd0b8e0e841d286d50dae1b1ca308910a46f0c3c18d8ce6a43f0c6444e491587460e9448a51ef86be4d9a4e7c3a1074a273ca308a2aa3d30e841d28127024a5b6289ec6d72db1268e1d083a5132e51844d1510d87420e9436a86d72aa1293688689fc942b121c505492d86d64fca298c3f723d11176526913d0a2e48dc298892d08ba14d450a492d873e0e8420389188a6314cc28b92370a6224b289eca3f0ba216fc2e685c72279293628c8a4d124144f629686c6a21f19ac519509f8dc61c7a84dd10f045e3fca7e7c239045a3f3a795c1b10f35283e1cf83a5141e3cac26684e323f1421e15b811a941f0e7c1d183a5210e426c84f90a90a8e13245074e818bda3a0287bc6e305d543be93a8600a15f280c4d04f858f8e0ea27bfc15b068532f61ec83ef243d283e521938328363ca4527444b85560aa48574363997a0d8a221d451088647bc225900a941b44f414e91a489e31e8ca52445d873e0e8420344438886117480f43df873e0e841ef84f0936b09dc17582e90f12595a2eacfb9047e436a278d55909e217544da8a0d12ea07fc8774a0d841a25d24dad55921ee25d2278d55912ea283427887ab84163e2a278c3a11efe55641d29461141e3e1427889b51eb60c7c19089fd123228540e387ab27652836aac83a1074a518450789b52a8e5b7c18f832113fa246450a81c723ea2832b6fd5592a8e0e841d19191230e11cc5055547841225d24dad559136a07644ba5225873e0e8c1d291ef099e4892300c6012a8d5b761cf83a526e24824b6dd0af09a248f2b6cc9e128c22952b6bc37906f6265ab6ad6c700420e7c2ca9630ad8f163c9c14a978a2e2a5a9fac6610c3d06761ae819c9a2b16240e187a30a3234549fa85aa94075b1c12e89fd93fa121c50156d3acd2599ab68c2dd03f1245649393af122952463269490ad9f06841ca56cd904a51a247fc8f311ea4ce447f56cb8f521eb452e56c9839e4c22b63c39f07424c9c205887cad8b26441cf83a5264e24bc0378f90aaa324fca3089509e233c4478a538387460e94aa84f298b1216044a74947929e3ca44a352478a7248de3709382a4070d7ca4850b18b22506a7c3d23f09a242c27bcd2372406133c9234f2b873e0e9491b920309a242a2794c90707ae006c1cf801311ea02140388f2b1e523de42688f2c9e5313342648f289e570e7c1d28f2b1f0e138c7ba541b82ba506ab60c6691451300e1cf83a308d616fc2e6839f0746300c50d47e18f6a073c3f04a4d8a6a148cb608a4d0dc228fab61c3a1074a049409396bcad83145c2919383147d1f863f08298ad7f09dc89156bd93a2518451f56bb82ae04440c656b98d2e12da65ec36b06ad0d8e1ab836319795ade18d831716a55ad60c88168ad670d4c46956b186424972b57c5ef0cb95ab63b2875f0f355aae3608720ad5309dc19743d38c0e1bb41e94c038cba111a2c3c5730b0e15fc60156a7813a10d2b52c6070dc20f4a2c2c5850afe322a618c30b05f230c278bcf1710795a8e31a86370f355a8629a8125060e5172b4fc313184154d61b89534931b0f24376898cad371aa4296969aad3b1a3c366505da15e0a7482e569b8b02456a74ec2e11d393e062958f80ad334564570810516393bbe6028d7d1dde37f2b4bc2b7065d5a563d987229ae75a2457e4d538aae166a608c6c10be92f2e6b98c1117960dac6a94c1186a23042a70c5bb29c131f62448c7cad27152c0779290ad2304c4b3c568f8d1e12f2b46c7910f061c8ab45c6b70d7a175a8d6c7b723595a26649831318555016a02968920e2136c840568989ba137c8dd56878706030404e81baac5f1b84376832aaa671ed4a995025ac5e40942679032ad0b089c11196838c860d1ab40c09f08d959fe30386e107a959f6228803707594e069c086b2acf71b8c17856798dc21442218c0bb086112ce1d083c90262144425985d6a9831194a6047ed8bda1fb232cc7670cb159de9db900aaceb12245b94cc3998e121c66152d78a5a331291cd2d70cf5) (q (ReplayFast.packedGroup 6 0x1b1e2a88195024a049c1994475874a0e8c9d78a370aa211d418c86c7146e154418c845d148615dc0654475874a0e8c9d78a370f52154422e8a0308ee1b1c23a8a432d862684a5280b914511b1e51b87a90aa211741cf83a127c201acadb83de88ef280c2a88195146e0bcc183831b062625ac9bb84768aa328dc2a8890b0c3624aa2a8c921146e1ea422e87550aa2065cb6a89072696225c46681c32d8e1a940128013022e1b1c1cf83a1074a1c0c384937105e614fcb1f946111951d564798489123d1a962b8858312a915e69d98a151425154619a802500360084009891a89a700940098117128d11de4b789b512cd11d61ba837b215d065e0cb8a29090e29220cbc4d30af213442a8819708ea11dc2e885bf0d8a0654012801307420e8c1d2859b275e27ac2398117212d15e62a8819708ea11dc2e885bf0d8a06541d083a3074a486c23988448aa311d451b86a109a6139c2678025002628ec08b9090832f11d426985d10b7e1b14012839f00260e942a885790992065a2bcc02500260e9492084e3022e429a2a8c02500260e9427084cf09ce045c8504475866a11d42bc8551283611dc2e885bf0d8a28dc1d083a50b0248849208473113e127c5174579873e0e8c2358a228aa311d40ca8a370d42238c4fc447589a628dc2b784750d42133c273892f202e11741d083a5039247a447388970fd222040a384f5060e5b6223ac4770ba216fc3628a3708ba0e841d28475247a486c239853f09d6227a23ac5790b2e11dc2e885bf0d8a28dc481856f073e0e841d184731dce11b43238475090e296223ac4750aa2127c35290170f524c146c146a587420e943cf929f11b2228c36b848714a651844ed4579866a06541d183a51069134e19a819507460e943aa8579106a15e423b8a37073e0e841d289110d42296c269891523c5134e350856f09a61a92488c5d10b7e1b141cf83a524020e8c1d092fb120728bc24f8a37113f28ec4e7889f123d15e63aa84770ba216fc3628335073e0e94a0d857911c6483c90085471d262872471c15b0ba216fc3628a370d42528ca4789030ae25b123aac4770ba216fc3628a37073e0e843aa88e30af22444350895f294615ec8f3891588e628ea488c39f074a483c900854712aa162ca5145798ba216fc3628195146e0e7c4fc89f10d4215e490748e38ba216fc3628195146e0e7c1d083a3074a4ebc4fc89eb0d424bea3aac5d10b7e1b1451b8025073e004c1d2875524021a844af8117125e040484247558ba216fc3628195073e0e841d183a50eaa4bec422c59b275e27aa3aac4770ba216fc3628a37004a004c35084d31476045c84144778ba216fc3628195146e0e7c1d183a508ee47b48fb86a10996134c4fc93af14b61a9624f8a5507420e94a3089e108ba24bc6c181c923d20c1c9c844778ba216fc3628335032a0e8c1d288450d4a48a4264875508ee20d62c893af13cd11de2e885bf0d8a0e8c35283a5245213243aa84d107424864779845d24620e7c2cb846d0c8e28dc1d083a50a7e518441a8a370f3e11dc48889d703924a7c98788e688ef28dc3cf81950dae227c48f891508ee238c94f489f8dae227a41ac45d125e27843d481c924bd1a9651b845d07420e8c1d286a10d4a138491284cf242e20d41ec967d125e14fc42484eb28c2360c3de89e1112e4a9cb664845804a004c1d183a5108a133c2738117213121162e885bf0d8a009400983a3074a48a42688117213920d61d183a5099e40723aac39f07460e948f89227099e48d219ac437204d0cce1d083a513de51844e44331a36a133c8e543018f121db20cac195144210dc2df85cd073e0e8c9fa4197822e4caa0cac197066a28dc41a894f0d423ca43cf872b06020d744698755032a49aa180c335146e20d44a788451406084c49b41978602300ca0d8a37106a17442df8a210d8a0cc401280210b9a1a842c08845032e280c146822b22be44c419991da86030c0441a8a3714361a84012801b0042004c6dd891a913f0c1c53743018ade28dc41a879f0e560ddc22e8591032e227c70c89d10602280c51489a10cde229c44d85ab0392565244fca37106a1a8444f8dbb0d8d227e2b7889f0d421e7c3958377073e0e8c45188d92a7a1d4244fc845140640e4887899c908b1cac0e596b286030d4c1808e1e832f28dc41a879f0e560ddc22e83a1074a51844228e19148628fc0aa8a29032e229c33789a1140613de1a99330832f226c44188390b564e6c0cb847309ed211641a8a370d420e841d29461058a1e7c395884514a205541ae88d30eaa072c46c8a03105e4ef44d14845906a28dc1ae887f0daa1a843cf872b11a61d540e588d9140652544d2866f145d20d619a8a21146e0e841d28a4f12be20d4a308a55108a288c43f90b114b52116510889e906b2114510833512be20d451b9017149e0ddc3d48a6114b615c46c18893114628ec33789af069e280a530ca21066a29844af484594420cd44af884514c3506c2c88a23113f11fc51d48459442296c4f0833512be20d451b9017149e0ddc3d485711b06224c44f88a314c22114501830116c5298653089ae9b07239c0e4892e906b0e8c1d287270e6254ec52d4335906a288490f8a03135e28dc0e1845d0f52293c2c185ab1126227c4228d83036e554419a82471475554641a8a21146e293c0a88917125d) (ReplayFast.packedGroup 6 0x4494544f79326075c0118011022a59a2012c167004913c60eb81d526a513a60ea85c889a719c412d449f8a6a4bb2242c31f0531066e109866b033619ea23bc7890f025b3c1a34475a6f20b02140c2810695117636b81250fd2209446681471a061c14079947687bf055439883390482204441943dd9b7e121c75b43af8a464d9a1d2c24b04c10e8e38687130f350e862958628873f17fc2f082010c490e1e24c8a90838b1e443c1871a837b1b7c3064195a6e223a454b96da810f0104043417b8f4a4efc1c4412d89b613148fd407389ae13542609200804b075c0ea8743069500862b685670e6e167200dd39f0311004e2bc81bd004a00840ca86f100360e7c00983a1025a280c9bb838700e602247ab8f591e6e373c7af4073870e04b44fe81c5039201cc3d68021032a11740bd8487093228ac093945d0fd2225c2d583a324863ca447f963f14750e8e01289b8870f04b44fe8073004a06541928487137104b60e281c900e6008422e92af0af2121c41f817b258e28aa08ec1c723021cb2058c5e9075d009603984872766282c0bd80b1145215bc2b88025145d02c60398487123e28ac51480730f5a008422e81c9024e040cadd4025a706506c14780730ba200942df8013023a1b342438a291296369451d407380e64ecc509407380e6276c4c480b1004211740bd8a5312561b6c096945d0fce1fa4411883f05a6078c4d48847140502c6035963b016106f6035963a8163284c03581bc80e70654058801306420c8c4fe83a1074a5184010845d00360e8c04483df0e2e11d40e38a5313122704509812700e6052c1c3839f07420aac1ee44758026006c1d18089073e0e843f1891887470654058832313fa0c841d083a528c2008422e83a31242243c95980cb125e15bc2b89383124d0e8e1cf83a10816071c010845d00d60e8c41f87e90292052c09396c3020626ea1d1c021255d02c61d083a528c2008422e80b11256294c0938a490f62032c99c856f0ae22564a0d8a588163065405889fc804300840e2c91f090e24aa0dec39f07421f8a010c1c5037a071422e802107be0e841d283a328c214f21d1c9db060626220e2c0212c7506f624a8a14832f4cec29e87208043008406881970b9a0e8c179819508ba16fc1cf81bd0cba196c23587b32daa15bc1ca89fd062a25ca0dec39f0746187c2368a1880434c9c010417ba48e0652010c45d00420f7a038c7b32af5008601081950a72065c179845d074a01c40bd89fd062a25bc4c0897d257a4d5c499898528362b142b784f7132105ee0ca838501631edc50181bc810b068c1ca407185e606540428a0313fa5364038408585fe0c544b54071832e266c01081950a7211740e28071060627244e988f913a2265c49f812700de02c40a88101282501c60e2899b08ba25bc47b898112fa258c4998127016205442c181010f9a1f9c3f78145019a05ea010c021032e173423a822b0036004c042839f074211dc4b788f712ea258c03882131e960f647a4447788ea4ddc00d8013010a0bcc79b447594060e1418a930111ee12144ba43359f263d3a0cbc19705fe0c544b5819706160c544b38197062a071c0ca82f304ee1b8ca6a83a507464ebc22e898513221ca42ba82bb06d21a7ca0e419785e6065450189fd0f6e0e540e8833508ea065c47b80b112c511d60ca87b7037b0e540d193770665065e19a82f3140627f40cb81950f6e0a640de894f2dae274409283a507464ebc4c8845d09e2261219ac2f3140627f40ca87b7053206f41ca81a306064ddc4e883338dc60bba163c7a30b5506f61798197032a27f43db8a03074a0e8c9d786f1004a006c1cf85c700260e8408b82c7051e0e54352859b034606f4080908921263e1cb5f81fb208e08146e741bd88ba00940098117032e0e941d193af13fa166c50781950f6e0e540e881bd1406257c49b895509a623d477f8539112e224c4a88881036e127c09384f50ef61b6c464893f03c226d2163c2f3032e280c1d283a3275e0e8416394610666040c18780250026045c2e885bf0d9a00842e6822713220e7c1d083a30d52423c84e909720a618cc04a83d92c390cce4e2893b137a34544dd42c78ba20bcc0cb85bf0d9a009400981171406006c1cf85c7074a0a240fd904b06660be4163893b20b6040482b43338ba2009414482f3032e16fc3668013022e278449f89b10d5204041489060832f06544fe87b7140600842e68739072a06841138348832b28dc2a88195063211da0cac3a5074606549d784750aa2072451b87a908ba00941cf80130742065c08b894f221a1a9447388970fd2209446687090e0a4dc429f9461127e51a4b5082071265065e0cb83350666286c2ca8c02866706540cb943304d21ce41d283a3275e15440e48a3708ba0ccc27493c50d8e275c42185711136239a274c45d0ba200942df801307420e94365811b051213a4b6e46c7832a056c0cb94330e72154419a8a37278a27342ca87e114990cce0e487a90dae0494414419588ea15440e48a370f52065c19a819508ba0e841d289ed13ce250c36396c70b2a27c42b888e7112e1fa44668703028e03cc507853f09d6228419985150dae1e043c492ef0e091c0e2a88197146e0bcc18c93f288eb28dc3d48551032e0cd40ca845d08ea27b44f3934b2d8e225c4f888810d8e4ce418394790665)))) (q (q (ReplayFast.packedGroup 6 0x90c0ed80c2890b0d7c3ab43978f464b2a166c03d072d060e0e3818285970dc4a10426f841a57d210cc4df2ab9085e0df92da83d31cec25740258f120bc200cc2cd0d0a031c137801903b6075c2e081d303aa0b2c0128213217a43f40f181e904d625942e3898b121244642f0861914963d1c2488535276e4454a539110804b09bc0ed8213042e00943da8219090a006401180110fc2259408d84f0843309bc00c81db03a607544b4821304310b2e137801903b6261c10987e084df00940eb81d526a609bc00cc685042e009400c80110aa20b2c2ca948f01124e7a165c1d5175600940eb935303b617042e782ca8aa307545d5802503ae4d4c0ed85c10b9e15e4165c65d059615422bcc217004a1a140eb81d526a6076c12185d30046007c0088595291e49840c8815d273e58c42028401144a12f408d82610a1e171c2bc896d130625fc43f898a8aa327cc24889e4859f209c16744f183ae075431490fc8597084c2a84249a86a204c1244217842e076c109822d03ae0754012935304df09bc4b6421783ae075401293530596085c4f185cd03aa075c01293530fc225b210bc1d703aa00949a981d3042e185c7e28f4d12d9085e0eb81d5004a4d4c0ed81d113e64c243d6896d042e13c42e3831f122627d44e3853528b5085e0ed81d303aa42f40f182168597076c12182610c1e0d6c342802503a24c2417982cb042f07540e990bd042e07540eb90fd004600444b4831f12ca0454314c29b20a10b2e0ea835b03ae43f40e990bd03b6078c16589870f5a242499c897a8c1f1a140eb81d5004a4d4c0ed89570cd6183c1a784f1128a171cb1f831f120a256c1798931127a078c09286d70489183e3f089308aa30754afc4025804a15422dfc22f1ffd0096307802503ae07541b483730b7e3dfc4a2460f804a075c0ea8a070c1e0d3c1b389f71efe2572307c1db03aa263c30781e313be1d544fb8213042d183e0e981d509d342f41178fb0867314b406542cd83b6090c130402586721b6c2e085cf0cb6076c0e981d5004a1934274860f03c61992012c025067217042e7865b03b6074c0ea898f13ee078c10990bd04764302012c3390db617042e7865b03b6074c0ea8025131e078c38181db067217042e7865b0db600944c781e303aa074c7d5402583ae07541a287271efe009416281db0cd6074c3d0864d059a18a4332c22d21810b360ed837b03ae074c870915303c60b344c18931114615f446c94268673076c36d866b0b82173c32d81d703a6075419c80251efe1d544ea893d12d2277c2be83730f42193487082010d8d0ce62e085cf0cb60ce433284e88fc3074c0ea8218867317042e7865b03ae13a419c85c7063e55da36dc5c10b9e196c0ed81d5130e297c36d81e313b21d544f9835d0b911d560eb81d303aa0d141a187891d8d1b6e0eb81d303aa1b6c4f98f7f12ae0dcc381d0bd0462438236dc1db03a60754109835d21791b1e91c94268d4b073c9f44685a71a076a332c9df06ba271a314c1db0c1e0dcc0f1893c8c2f250405188fa8c1f075c0ea837306ba25b47bf89308b8f490c2e345d18a9614fa2e3c1d7064a544415c44f189e20d541b6894089e326cc1ad893886730ce44d9835d13850ce61b7835513ed076e0ed8977090e261a0edc1db0672285c2438a1e8673124423f8a3083b7076c2788499067113c60ed8901091228c219cc48711f9076e2e085cf067213c432d81da8aa317042e7865b09d1076e0ed86290aa1159e2c893e88aa309742a885d10b2227722aacd4321a115460ea911a89e3076c05f8f45000e13c424381d9136d13c60ec89be8673076c12e86a503b602fc7a2878b04ba18a436384f1039a034c00f85cf086a170400883390ade58c4237865b000e15440d585c724ee1e440e984050802144c193968d147a2c7c45945518046004441644f183ae0754560433983b602fc7a286650c52154427887af06ea10dc0e58487286a4d444788a2d13d2210c41d860f0c2e05543988839105e228c2aa92ad06721a14a68863327a513c60ed84f1090e159a2a8c1db04ba1b6c27885508db7295ca1a8843113624a455b8a248d8f076c05f8f450ba21a9436386db03821c0c52b94352786210c52f87f3000e26fc96f8a448e0707040ed80bf1e8a19949a8861b26be210c3f981c12662121c28b8a2d146a4f0c0e28a390d7e2894a3589b68db7252424389568d8f1b1c4a9857112991b1e2bb858314811a964fd8487140118a60ea8baa8ba313c42e6894506b6278a2e6c34f06ce25022e3c1d703a607540d581ad1d8116fe503835d13c5159e1a789e88aa328041a789f289e3075c0ea8343068a06b43c58f4484e33ed4787426f83a609bc7d88201200109be0e981d5045e086685e8217840244620edc26112c2243410b89950b7e13c44cc88ef0606076c10c83250acd076e0eb81d303aa44dc87f81db2189085e10b8323043316fc2a8421783ae074c0f3c2eb05d21e0404241dd8f4219343a941db8432085c138826f03ba076c0f345bf92c215e60e981d51e99159e4c981d912c115464b089ab03aa269c30d8fbc89ef1e84a4844f183ae07547bf893509ee0d0c0d083450efe0e5448681d303561e24178899509e226b419289ab2912267a27bc1d703aa3dfc2e985c113264d4c1a181a1035a06c427b85510d9a075cb33455186fa) (q (ReplayFast.packedGroup 6 0x168405b8ee50cee3a8a05bc023031a3914ac594a92b6a010445585f3077a391c93b80750092131c06c839d00661f2c1eb81b10b42247c02a84ed125621740048dd719d610643f280930566032475640758b42390c7248e3f1c8202dc71e402f8d0223e2011c5b7005e008c0d88e470096083498f84a707ae1bc49ea4023837206a403a80d307e61164769831d1c4a06347228e4300463bb4ad495d1117d008e066802303620634722823d1e06119cae68aad1e0a11cc2f595fb2b25008e721818d1c8a167c22b843f1e06008c7764459863a38940d883a70bda10241df95932bf6033472143f39c4a0c7472381b108be08342f08a4b018e21f218ec3d70f1a391a03ac075063a0fdc723431d87e638ac49b81b10de2391c3e5845900964f5401c803d1c2e0c7470e43f38f0a16843c9869f07e50c760c68e452b5e0c7203ac9370de217340d887850f26391c38d804b00ea1fe43a6c02f27a91cbe28c852d16b51be66cf852316b117361fe8e46882b0b14a5b43f38e361faa1d0c3d707e61cba0d8c1b112721efc1d084150552153c024874d0b99105620a8ec9047a38e220ac7bf051e063472287670df21054348951a8df3063433643a18742386c15486f887430e843df81b10e9e01243ed8e428e9f1efc0d885a10552560476143a19c8e0ff43df87cb040e012c49c85e1125e03cc49a874f07421894454927519f20b1411d95d28743081c2d083a0925f391c1fe845f009616842a788cb16f259ca3dfc7bf1d960aa40248e4a8f7f0aac1578934836b007411441b1925e1e4c3c2871d0f7e16840dc81b5035206c43f5853f1d6124be3df89391d2206d43c987cb03c20bbc407892e92730a5c1348415126924ae1f3892a926b012471c47bf8f7e0a941508eca8f7f1f2c3df82f3125d1efe1798793036a078417787850f7e1c7498f82f30f2606d40f082ef0f7e1e1449a871f126f16843f547bf85e6203c3df4935854a3c12499d37d03f1105e9418871082d24c62c48575176924be4978e510542394a497c2a305523a9a495c4ed123e533ca56492992520c3c1848b4292532bc41858c4c822b00fc08a47d58faa2d82493c2b105aa0caa3c6c3fb07c61e34712472f8e5e16847698ecd07fa55bc70e43ab8076043497183aa923f13b495349199d9e56a474449138b42167c750957f1df51f5629185331b5d1e363ea8ee088b3391c3fc87ca831b249c72387cb0402063422c859f0f191fe60f087f88f1b2e842bb8c8488333a642398e96831b1e3448c87850ade1dbc22c891f124e562c0c681b9035217bc49489131da2118c7208eeb08e63b7ca63804901a610641ff887c9227249cac5892909c6244a494c4cd0e9e249e3c2878d0ade1db448cc459124e2464ad549278ae2167c490c5830b02303248fc91f0af6167c2c18bfa923f167c2b88bfa923311642cf85892ad100e601c9628876317a49c383b081ab16842cf80d501b212e477e4915801a007408d49138092390222cc56f2af90636489856f035206c422c89151232063222cc59f08b2248448f857103b231c2490ccdb0ae2335a48ac4590b3e245248fc1d918dd246e9648b670a5a370248cc4590ade1e343c285a10b3e1dbc3b6958f2ae64dfc35f8dcd263e3b4c77b87491dd9245648a85810ae2374248acdc90aea370a2a3c547099a370a489c4590b3e244648885832bcd24465f7857117d9243e2e585bd0cb9116622c843b121d1166aba8458921f115471f445f809a013c0954459ab3a116476c845f1c75116622c845b1c91243625e868f0e661db2274cfab09d111deab28ad306a62b52042c31f08ee29d4176877f0109242e2cf80070d7e1ecc39b87690f36242632a86571089241e29184872b912416192963e9207145c481848716fa38dc28c96791705240e28b8b6f0a3214ac5b8967916e9240636086b90bad23fe7c08c890a5a2bfa47ecd9b0a6a2d5a47dc0e3056a046a255c0d909a212aa47cc5ed007a133c9c048f7aace0a32085c10b0262143a47ad2ab275d23ce2a583d490b70494093885a91e3084c72e93cc913b16440ae9658911b1644213846a90eb019443a418b90fe062a012d3c504ee1c0c0124593839e1ed40ae8ac50b264dba2a9c15306d6154c44e888d027e4d6a44ec1530aa6222444e410b8a1a2a1c372828880030004002810a91df3e341f8920691d31cdc3b5448f8bd21ac497588c7091e4a52473c7910f061c72471c0432955216e42d8600919700b4a8c48c98c063e8a009c0132d1522ce00995ec9143004ca984469802611a244fc0131d7121fe00993ec908f004c89948458026491241cc01324cd20d600993b0905b004c54c482980262a9a413c0132901208e00994709027004c93447ef8026501a3f3c01325611f8600992d08eaf004c96041938026064a3aac01325751c0e00992708cc7004c33140278026009a2ebc0130bad008e23295728023008c008811a8a7714ec50446db838e2eb2363c5692c611a1601b83aa8ccb08bc85d8201221518a67d782011fdd18660d78f2a8c2f075c0e9967a8c1f14fc207439783860e5a27bc35d09ed04b626b812c8b9b00fc8434363870a0d8a059c20301650a060af82808b8f0c84b5f450b8c0e142a2bcc737263112862f084a08aa304bc76b416188c6580203ec16100f913c636e9094895f1ec46ac40c38026) (ReplayFast.packedGroup 6 0xd6c699496387de3f8a4b0d10107de442a4afc6610e66175a4aec95f12ba3db24afc95d07ca46fa4aec3e307f63d9a4adc3fb1ea92566422871c92af1db43c4860d0ea9255620585010821254e944861e92a325044a7c78900e12536377845892971824b684949923a196a4a3c1e11cc605c417184590bad251627e8943804216622a3d1af236a41c42a391b092831afc49fc7b30ed524f60af8074927707e443f870300e9060e3d8818292731e243bf871c91f324e447c8bd092730da41b38be8926f24dc1b48367181124de6c0837317ad0e1e1c38cee926b3cfc197492f9be20d9c1b48ba890df21bc24d492b827201d248fd173055e418a48ec84501a924663b081b0922706c42eb48f986e63582475c501079d23262ef8df6915b01342ff950083f7036c0fd487590fe01d2434c5f32d39217e45087be84430884013482b8cc61452402c4690ad11fe624a87f89007039c09c47ff9cfa3be4acd47f98906345a3f7c6630a1d1f9628f852315e11f8615791d68fbf05c4144474f8e9e120c3a7849519c91f6e67a848719c51f5e340914a8f971f2c80d822f22511f2e118823d1f911efe32084348ac7158c30c4417914215aa086c341045500ce06c81750066105c3ef810c8f3708ec3c9c23920611e36234842701411e160b180268eb34174157829b22b91d3e6698487199d1d2e0f1882a8db3058c0af80268d2b027421940f1825e03c2349c82701a519b6ab395f28ca3395424a8c60810b09dc042462ba65e18ec23646258d42162c3ac40c38186096a031c06300be01d2310c5dd24e517e606880748bb70cec03a45cd8a2204c408d45b7807e03222dac5b50b6e429c27090848b6f1324265908e8b6b56fc85a45af8e721db22d0c09b00e9167e37190588a9f073c9c244ed9b2236343288db6898f01d443f80c8895b17bc255d4b90cb5129e37085390e45129637681370ff65a4c013882702c601d2251c60707a100060008874891f0004a01447d800223221d1c0010745117e000968688b30004b514423800259b2210c0012d5910660008e9c8827000474f43f3800250221e1c001259d0eae0009334874300049e5439d800257ba18ec00123fd09d60008e9484af0004ae041bb80021f5a0dcc0010d2506c600092d28353000499e418d8002200a0b8c0010d2904ae0009448821f0004a29410980021fba083c00104ad03ee00093d881ef000497e40db80024c5a06bc00111d5035600087e08193000494540b7800249fa03cc0010f3501d600081ba809714645a5404984ea14b42918c82804700040e9875b0ec2195498b85d68007177435888ad0c4900060008049000500162d78420800700040c680030cda3922001c23b1c71000606a8e47040200040c68e452ba2104c3e580031e16392c11b81088007391c03c812b0002063472295d12b52008c00180b7000a1bec0648f02804701d401d8e4701ee108c42688b50dfa378c34080048007145c0019579000b063472280012ba201d401d8e4701ee108c42587c10bbe012c06b81b10c42123c33b86831225000e000841300ea00ec72380f70846213445a88510fca212443885df01ae008c03581b101f5000603a803b1c8e03dc211884b0f82177c02580d70002000c77886770c421bc406d87cb000903ee06c8681252612b4b118f1f095606fc9ce812726c1036e723820101a9001606d8ef48007391c06a8003040204aa001c001000a01d401d8e4701ee108c42587c110921ef402580d501ae06c433b861b073e04ac3e5807908e63c2c1e2848f000616d442f400580ea03dc1d3847308da36f2000c0fb00ea00ec72380f70846212c43688510fca212494187bd0096035406b83a703620634100812b0f9601e423983c3078a000c002805300a2000442f841f075616d40a9874b0146126c33c861b091e148c709928e81f701d41d3874b04723afa07bc07508a210e471f807508a2113c0c68e452ba2392206bcec500e9035603a8ec5036201d47408805109e17b4b3e958d0fd902de03a84cf0bbe035c428884d0fca22d403a84e7007606c40c68e450b3e4a4c23e96228123129436c84f480eb008c0c68e450bf20104455810f01f6024405b84c5021e01d43c287931c8e1c6c37d8106816f02442fc818d1c8a02dc23080232b6a01d42d08ee91e163bd427684731c8e19dc6f040918bf2063472280b708c2008cada807501ee3ba47858e4b1dea3bf41cc84730126563ca9680911cc2035443480331c8e002402a807881ef043c03a87850f2603dcac78e470a9e1c6c37d84df020d043e2fc95c3004502de08785f90f0a01d43c980b70e36391c0b886771e161beca664171821e17e43c280750f2602dc38d85a11529043e2fc80b70046391cada8ee11e0619dc0878eed2b52032674582371c8502de48e802281231684afb8dd680eb01d471d8049012201d476985a10fd601d47698e470742012c3e581b10de200e2048c0750122012401980b68123024c0488918816f562c03a8ed101b2008c7808ecd0f9601543ed8ea91c8e0e743dd87ff094101d60c68e452b16008ca5495b5008217ccae688ab24ee0ef421b83d71c8e1f2c0258075009200cc06480b71dc23c0c77680550c56176c33b809308e6128c6ed40c9804601ac0b88eeb1df613cc23995bd10ad02de011818d1c8a56d402088ab1c8e))) (q (ReplayFast.packedGroup 6 0x33266958bd306be35b24d6d32b135a4d942da4b578cc613e40344a31821e108a4eeca3119922772439cd771ade2d1c5ea87a327c1184e28b887316ae364c3098be093531b84b4a481b935201e21cbc35f072d0f6e40d83db22ad366e0e987891302035a6c8c84513c21d6c03c442f813a10ba6c1c063256d35e634782c09acb045cb1a49d782ba275a6afcb6b0815356639b807890eb0734067807f010221d26a9c1110226009a4ebc1af0c32056c4eb4829803220a26a1c4eb0c1d083e1078d41841608247b6420fa2de08347aa4203841e3db410190de841f083c1028f3899c7338c10581fd21bd10c62318430894b0e04252444f889e115c7fa43e79eda0f9c7b34d378ac2156c8114d298356200c20982c09a2f46841068f5a9a2b00fc9c54d05841207f479d4d03834e102a4ecd4830976276267ac1e103ea036e73180da99d3152c5b594608c6718cc5a1831716bd22b62ee88ac9463332480643e5847228c480c83e51e4128c61068a3098d731ac2c48b9a99c74314100916e999f00640c78191007e21fa65ec3c9079625fa648cf6b041a4762647cf15045e3d1a498d62523a224c46744c85847208b47e849218ae22482019c4cd0065320e6418ba1a8ea2e82641c5710b023242638c1ab01421c0a342c03728221a125dcc239205e08047dc4bb193d22ec41b48bb88e8b026c5b2469983561d1434c82f098cb02744954c6190fe104a626c35b17612f161a783671789303613b834298070ccc29f4befac422f8e79a90bf04663ed25eed607045a56b25e8c2c1097606524e4c70f13912f3e8b28f5504de45ba5d7c34f06ce2eba5dacfe1045e43fa2dfc5bf222d2eb62f786c4955b1fac7e74547aab6161c2a389ad15591d160b281630e892dc61c08703004e01d407582f0805f3fd4802802f1ff52d9e71a8ea504663a0a5b2c97500e92d8e1008fbc87c759043f58a1a87b3453c11683d904720f8c7e44b6185824e141464b5b8b122f8a5a8cc5d060634125a6d5630b8d2d2e7ae820d234d2b063d1931095772d345a58b531a2a2b52530d39f2cb10f6653083d9224d272622c8900834f4e7c0d389c8956b323c2918b008877115421d844d200d2ab66b2891b01952a9e05b8116925703dc4954a9983c64992488c5830b022ea22c3c58712212a560658c4f08fe3142548cfb51e3514c62988b9d0afe2e82298c58329b50f861f08cbd23ca0f8c90243e187da0f842984a2398be288c64e4a6fa21608bc7f74a57a46e295c184831116a1295e52b8ce694c34484117900e94bf01049b94a5b87da4a6a4d1c6e913452966863820122fd295e18d83171621295622684511fd9294e880822f1fc529462f68f848db7049c36d4a4f8b3658c2526c37f00e928f600c8a3c9497292c1fd83f122fd292e7ab83ef1ebd29265b28dc6948b0bbcb5482f084db180413692a89487001c1974a41858a0c9a51fc71d29521c8a51ec0130ed522b610388ac9477172411c8fd494731e6c7fe49ed93de27b403f889e946f10d42af8470946b0274234843494630f8c78c4a2d87e228b2517c28f276d28b62f681ff0ee528ae18d831517b528a621b8852944b1c0c196486f89e611cc437463386360c546af40958c660254239927b09e5288e0f18d06944327bc2e44a1f8c8608924f7c9ef13e62f041ae8bdc943b2a1c3f54a1b81963302430c4732a5a218424d47938f26475221ec43d2bc5286611c8ff0942f08ec11e8fe0942b026c0134a13844625d41e14a0f95e2148c6324a0b867a25ba475c00111d601d2504d0e11ede081c8ee4a07870204dc3768075068201e2501c54b264a2a1a500cdad13724c942a549f7870227da4fecae915de0c3457f49fb847a3c724fccc2d16020c4c64b49f7826e176c94e49f5ac4208ec43c49f3869e0da45e749f188ee2b924f7c36706e60d6c69b49ed93da35841ae8d2893db0da41a78d4093d706c40b882c093d30d841b6836f17b9279e34c82ba93cb010c7eb47e58fca2be24f1c98105e11e5e04d822889672ae425987968e832bbc2918c548e131e9c384473d83621b2a1a5c34b0e7a1d024f0c8450e35277e31c80a093bb10e481049db88b2196a4ecc7431cb5275e22c874493ab04dc03a49d38a06101a4e8c5ef29c2196a4e7c6570caa26024e6c5cf0b82196a4bac01512e9272600083d4938f06e4983449f8392127a4e2d1592d322df22cfc7b70b3d270e03181f28f0b0b6403c428185021e124e0c98100f126fe371832100e126f63d981a893770bfc61f49b98a2e53e24dbc0db03f126d603c80db130207e24d9c2dd00f1042e955810a936335ec2b98d64935f138c2da49ad8b6a139c99549ab8c6e1cf42eb49a9a7b61ba42eb49a78aea551a4d2c545267614f2025c04b2b2a148c6bc49a387921832025c52d009526860e4969a933f0fd41f591e323d6132c8f3499d8026239a3a0c7410bad266e1c1847d258926662438ab4932f155cad349958b1e11c24c9c4d109ce40aa4c8c10f260d26267cf8fa9099e3e824c3c59d1aa611b24c2cd7d16fa0bfc68f498388fa0f424c0c6eb0dce175a4bfc8a112fb11a42b54493a57e124a320c64100f1124e2498aba92f71c3c38a807892c7258c7f749778c76175a4bac01d027125ce970807892df1c4438c807892db0dcc5a9496b800e4fba4b4c4590cb6001c4a4496797b2) (q (ReplayFast.packedGroup 6 0x21d4553842f08da0274013810f1b9110be16a96350bde10bc1ac8022885f1ee44ed43dd84c2090c0ed826701020344067832f065a297c02e82f300d63bec21783dd01e602dc15880270a96541c12d809f0c3e37344ee43dd885e3bec130826701020344067832f065a100c52f805d07ba090c0ed828f07ae001c12d8a150a961fac67d879b0b490f7644f82610486076c133832f051e0cb41eb82f307ba541c12d8a150a5e1c0c10d809f1de914bea3e946287bb5a4c09b854b004e01d450a88e507b910be77d826104ce0344067832d14be0b6c03a824b0486076c040805d08d2100c1eec42f2b2e187c1ee88bf0a5e292277dc2610486076c133808101a2033c197832d0806297c02e865f000e3bec12d954b0b72285477ec54b28c5285616b80e7142a01d277dc32d04c2099c06780d1065e090c0ed808100ba0b6c7308875154d3bd630f8ef49df306acac14ef59b9a3bd277bd2c509a53bd65fa85a49de70f047604ef18cee21ba776c4690ad929b653684992ce93bae3718b709dd31c445b88326987339b42438c389d33511c1464c1d99ce3a646738c1d060e2ba2773d3ff0a7d3b96145944b0375122656584891bd124f649e80269b77009c073c0e71b753b8628384fd080d259ea7889669dbf391432f4ed9a522100ca304ed79cfa197a4d7c9a30ea91f3623c87cc935b074c16d84c68f0f1e543c387228b6b26b42da84e5135d3b4e371871a9da331d45794ecf95d60bd457743db87b61d6274cc31b1d313b36611831315e130c61878c309b3f17bc22c875b0cb52a4e645852d160129965328523152533ce58e852319e52fc60f881bc968b2d145f845638ac628c25accb591b3e148c36d4cc1a72e4b525f8cb15062a3302526c0eb01ce2934143461d8c3a2fc2765c4a7009110ce31e843296670bdc5994ec9a46e0be461e4ec7861e0c2417b8b249d8b1ecc38e4b4f968e121c5a74b45861e0c245a24d598f6a3562735c1611cd612fa761c6cd0c83512c0d8463d8c7a190275fcc05093229ea75cd66108692a06540849918553ac6b4796789d5b12c4b3c48858f7e22140d447f7a2261fdc2418b729cd717cc9a14dc3819633126decceb176633bc58c8cc5024e1eb41b38e6a9b17155c25c4cdda57e2acc2448dbc99ab12346c54a8f99aa121c66e4a8b951612642438a8e99cb05240e4940a99c3309c2438c2a997f11fc67249dd9ac6598cacb49299b8624a44ee8cbe8db7369c6ad8d9f19a22d641b286da94af33842438cee93fb295c4fe8ead06325112756d69f18b53aa64de83269d4f3a84ac24ea5835226da750c4f11026361a665c01901a929ce1b983671995129625281d70a9529b6539848714d93a7e321863f12f53a7618795949d330c145864e9787021b8c22c4e958cbe1ecc722871a9d271ecc4ac4e918f661db24e0c38113812cd618a82fd16693a2e77187ea9d134c8c1604e83a05a05cc8544e81aa2a518273ec007084139c6a77967100f1398632f838112963914b1a49bb93762d4272ec33b29ea0a3272dc55d08d9395637188228c57170c2dd85cb0c55394e7298b2c9b0b591c7388d849ca7012c024831505fa14645974be98b0616045f44e5182b634aa4a0d3791281217e4b781bd10bd392e3c4877f0e3521868ea91bd1ffa21848e14cff930e11c2622d66f08d9265e236899708e11326264923c98732bd461b82ff18a12cb661c8b2d19fe0c0caca4c35988a314c1a98c8a96532ca461a4e49955e12646e24219843244948404485895e387c43984870909364629689f09b0f1ecc6c84c09920e56525ebcbc918120d4c5eb4adb920e2b6a4e4c715139134ce2de865a98fb51fc2354a7f97fa122453f4c5f974a32541cb8c46950b2a1463e849915092fc662f8d8f0c3636325f5cbf1090e2faa319c6332bc912165a78bd91b0e34cc0df81010b161212723c277068e1e245224e458bde1d8422c865c9c8707c42eb4ac7930220d2245c61b158e122c6ee4e41801e4c8271fd1d720f213948e84e3d88022872154ce3d05520a5c82f4e3da2a20a6c83e40238cae008a3a6c20d0e99227e00c889e8a37071c28d4dc99b924c9271dc60724c5366e3c08d9a975f0d845d749f386ce27ca71cc69111ed38ae05d80d2886318e42184e2783864b9a2d7c7b50b5d1cee01e94728a170194285407d8e7601f206dc1e101b538960ad965a8a37146c8fa4e1da46e5a2220cc381083126364c68a868ff71bb43fd4623840e188a411d3bb1045386e872843f1f6500e62ff80389c3344b490e90ed012a48aa70bc2a9055641ba709c0c500e9254e21b895299f748bc9038451206128de51b846c965333ec5944df79c4e2dc26f8c309061e2d4a6f6c5290e5d277618a8b12889b11542268ff4887710ec4ee49af899a26bc9004de386322e626e8c5c3002a4ada6e7cc8918a60c6457b4dc9880658226e3c317062a2dd26e1c9291845370634d8e8d25a920d69dd883496ff0c4c6bf430d861a0c2c5bf4dbf94aa36fc22a8fe28e3f004c38f4dbb81d601d261ccc3915ed2ca65a282fd16512cb618a82fd1659332600c882697eb2fd46644d6b9ad636ea6dfca5522f92d465a88b52937726ec5804d6b9ad60dac1a88c4a9b772ea46f68b989b5f07046d2c7a52781215642a907905364532137d1d31ed209bc8de4d6d8cc61442695c09b0455) (ReplayFast.packedGroup 6 0x14e49fc832108251216040807f0032034406780dd113e02dc01388292b5e21fc43a80390142119420393f907520cb416f8ed6875314e41ee40dd810201fc06880cf00720f5c179801901ba0e9431d8261049e106c12081bd080a14e4388896f129216f44c883a92512197c21087390e6e0f0400e809b0a9a24ac2a385b50642399a1d4c0cf01a2106c13087110a2e0e9400c864705e601ac30b8657064e02347748a15013e086cb69846b075215bc4f6848488370064196832f142a0eacb0d4241880e06f42f8894881bb0064040807f01a2033c01c80dd065a0cbc1d58027048204dc76c8e8111ca57cc16042418102033c06880dd065e0eac19681172c6a090420d865e8483020406780d101ba0cbc1d5832d022e58d420d853f0481106e003960c848310dc0678039010201fc00c80d101ba0cbc1d58027065a045c16082d700ea027447284bb04ee58d41eb82f3048212bc29742819f3a10fc83a421993ba358c3d487af1d6d037600c8647010201fc06880cf00720f5c06e84050be2392c0e284c71156214c21b846308360c9c2db81a9137a31c43ce807508d2095c140832705e601ac29782d52da60ea434c821912611a661b1835727c22aea297c52f0d323a8c0249605224a2b6c2d18fbb0d5708048ec441b81ba17c40408039019e006420284c7038a01fc06883210756009c08b892b0582058c1d0828d0f66106a34cc9711c7e189a297d4fd00d635ac5e5852f1c32121c56f887326ba592c42181771136300477f8bf68a5f30248928d910b0643d2263c6e1096a1c2c735959881bb0064040807f01a2033c01c83d705e601ac130852f0cbe243c3d984070a2e14e438880dd132211643b6865d0f1616e412d931b05b60b5419084c72da616d46de452f84c200e43788019010201fc06880cf07ae10dc29785390e321c4430b8327011a1a643a38657105a1e2cb168813283e1db433e858f2b8a1aac7e691cf209253fa355ce670c4e5814b0185ed10221aaa416cbf101a91a66193801913b609042de846b132216d452b96d305ae0b5434c845f1059185e00c832107560f74a46802708d6239473e859a8a5f00e42034507abe22a1ca8a869b05820c9a06ec01905e615bc2ce8e7d0b321d1c2108327011a559c234962d058a01d463882d70aae5b4c2978507005e114406e4507892232ea1eec01906420eac632802684830064232859b08d2028403a80270e060eac193403984ce0f74283840300ba033c068808100720c9c12081372522185c03a810f08d23ac2120d32d07ba01741309507019e3d1401c80d1064e02041208a5f04b63bac04f895308da2a3c3ebc1d91ced00e6067850707ba0c84936801900720f244808e9f09a6098201cc0810a0e0adc02e80d1113e0f74190926d0d721afc1208a5f051e033c378840307ae2644130950704b625ec4a986b108e200e46dc46b18b36396c6e9450784ce141c193805d01a2020400c86b110ea04bc3e4c11b113d1ac620183dd1c9607142838327137a00641208261010203440678a5f00ba16dc35882d5074a0d1451046b184b63bac50a809f12a65b4c2368a8e8d0b5b4c547450784ce0f74190926d0806071452f8241019e0344040826104b6100c0e28f450642392c2fa805d0756009c10f809f01362114236861f125601d41e485070bae1a7415881951b710eae05b80e7058109061ee84030032090419386e307561c542f78e97098b098475089da87570f7412083270dc6099c04080d1019e0064323840314be017417981c51c9612fc1308e6507560b6c16a83a5135a21d41a296d319862ebca0283a88757096c50a88f28753331465c8cf117660d8c39585891b5d09061ee82410d821c3c38a86bf13b509061ee832104ce020420183d705e6071493680cf0032098412d863b1d4e017406780d124da0714130825b0f9210dc1088e4b018e006432386f114be17642de86570fce0b0405b8027013e086c04d967f08260eac38d84eb0a0e1e74a32808f05820a3c2a6816b04820ea426286850472404a342d633204913163428239201613148044685847240921d4cc350d620ea4874820124250ea61d48685109240aca288fde8d6347341d48685109a22d435894a10d023f72120c3df0482230c26d84c52361090612088110d0a1f5c8dd48c3a37658149db47d78d6252843eb4811918e230c42787c1075246dc1cf90d48fcf039c3f347c9acfe3a52297cb1519b2148c50d44dd8a5e386a1efd50d0b4900e601c83df09ba08e480544dda39a01221efc3df17724eda1efc04909ba130cb0590448073169401c84dd098641da1c4c04b06d24b0c6f94039a36e41c401c90d4848309044088841071235ec1ef8d2e81bb46c48a291bb2c063fd406e80350f9127763f58d632c96565a49ec7610eb6270234cc2d701ce0b6403a802708b21a6403c452fabfa080421f91f287bb0cb42018a5f00ba09841338243019e034404081db07ba14bc4ee846d1dea096c04f92f10e0624f277ac24303b61e44a838b71026e117a4eec26104ce0cbc1968ef51cca27741588efc9deb090c0ed89cf000e39f476a961704b52776130824303b6099c197832d13ba096c3c893ef2a0e2dc42de9693026e4a4447284bc93bb561450a85ef058114be1ee82610486076c133808101a2033c197832d14be01744a582db00ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c4236855d0f7d0f6e01c8a110abe4fe41938e2d085e0f6c3d9876b11d21ccc39c8885051611b430f868487b710bc01c8a110abe4fe4193808b01a2033c71683db0a0e1f2423686452ade28dc4ea43dba7f2141c4a98cd508e211b44cb95a728c2164429e83da885f157c19386e3007228449fc808b04c203440678e2d085e1e4c3cd89ff137a108412d87370e720b6cb5a80748f371ecc37184bf0a7a04dca3080751b82158c12982f08f270f041278739137910be01c8e651c0a00e436d865f1422157c9fc8e2d085e293c3cd879307811e6eab3828b0d635b4c3a7442f864e28449fc808b0322227443d94610a7a0654217455f8f3600e404580d1142238b4491855f0582042468a818508e21ac22afc79b064200e40458a11056225042af87c99ba61ac62298cd48abf00e40458e2d1422033c06883210f360ac44a087c908e211b44c3859b0abe1ac447581952c3e24dc2a346b18072022c13083210f3638b450880cf01a20ac44a087c908e2261c358846d0b36157c49587db0dc2248c2868e2910be093c28347db8dc249b4129896f0a191f265b08e090322172c51b8dd28f3700e4130879b0642022c06880cf142238b449180070f920b0408495dd1a2a096c0ad83c08f931ecc9bc83a101ae01e412d86e1067624aa3cdc039011603445088e2d1246197c3cd82c1021234540ae81852c611e6e01c808b0db60c8473280d1142238b41588b61051a38143c9c65f04c2293c3a19567049e25bc1f088f9280a587a36dc5cb1a65115e22b8bd72a1e360234cc49518b10f6e238856f05e601ac67f859b252206542af8b5900ea55bc34c82d707b51a666e185d18a662c622d4c7f701fe51b22a3c82107da494a217c64705e601ac1f086db1b4e33446ad8da106ca168c2d493c281bb03745a18d5d1ac21e842c08ce481bb032c2b885811b6500e606e803904ce033c06880810a8e0cb419782b3085e09841d285d1080e17cc34c85f30032185c0408a2907ae38f43c946998032237410d86988f27031c978952b0f2628e433b823f10c117462a3832d01ba0cbc159842f074a174234ec239047640ea34cc9811bed185e2f7863b2b0a25ac49e442f8a0e03742a39697065e0cb4133807f019e17bc130896b04b60b742178e608a8f151c13045f594ae15c43ed454781ba00e438b84070be61c54387824303b6151c74f824f074a1834489454781ba1c5438b870f0072101c2f9824303b6141c262c459098914beab6904a898f4a242834453a06e114a22bcd4f17ad114e229920d08ae4032244c79b2bc10906825824112f110b6244848709322afa06ec0dd04cd106e99183dd807e061c0c2848e875708047e043578dc2001c3d9884700f1086629c8a8682873a8c4838902825f14e425a40dd810201fc06880cf003208640a1832f064e1b8c50a835700ea1c0c04f8143064e020400c80d1019e01fc10c832f0dc628541ab8075025e1f2406e435783560bc412592a5274d037603f8219019e0344040801902860c9c50a85b72da60cbc37180dd05e601d409b82db06ae2a3c30f84051e820d8e2488cf286af5b4c035846d080a12fc725871b068e1e7452b8ce1075625c41b1835727c22c421d5ca571d4614b41d4c487162d050e10c801901ba020403f80d1019e031c01c83d70756009c04d809f00ea050c196813705b614fc3f58f41075208f43c943a9a06240bc1ee901e82870ea4040807f01a2227c07982190032033c1d58027013601d40908039013e037406383d705e601ac1908d2909d614e437082610486092c20d871b0f3a050a20dc437083610b411e8bf31ff23ec44378ff6885b2e8c8708f072381106e11d823920363efc607903a8287358cacb81c727fa050a1eed0151de23ee21d4c0d1019e0864040807f0072106c00c83ab004e026c03a83211a5214e4af882610436530cb0d4219810201fc06880cf098e227c05b811b01ba033c00c807f0102131c43f80d1113e02dc01380a110ea20a4130803905620ea419682df026e0b6c6c5825b0f161a744098e751052020403f80d1113e03cc179806b0a5e08621d4c01900fe0204263887f01a2227c06780b7004e0284414803904c20c841ee83a9095e57c42ab842d0a5f11842034507975628ea263c0dd04c2006401c8507065e0c9c37184c70f661dac3c584bf105a101471444c78a0e033c068832701ba098400c808100fe14bc01384c7013a117c16b8343144114be2db80e7021e03c40af8a208a0f098404080d1019e0eac283832d0a5e001c6b2825a8a5f141c19680810032033c06883ab01ba098401c852f080a17d408b96350582096c13d88128a5f020403f8019004e098406880cf0a5e0cb4543826105e601ac263845f05ae0b040798218898f131c050452f865a006408b96350582096c16b827b1026117c1d9846c8a0f033c06883ab01ba020419085071282586a283c0cf01a20eac06e808100fe141c20285390752187c08b846d1b720b046e984bb0b69141e19080cf01a20eac01c80dd010201fc08b82c10a5e1b8428388f71dc514be19080190756009c49584c782c62882257c5c3090b4c6c2694241aa3e4eda06ec0dd010201fc06880cf0072006444f882910ea21fc05b95af004e12141d2863b04c2093c10d8241065a0cbc16f8ed71cfa2234ac287b912e5090605b80190482) (ReplayFast.packedGroup 6 0x1c8e073828c8d3f285c3914141828204fc34f47c99ae21fac206929d24d91e6e1da80448e4746ac1068f608d3f082c79745298e421ae435f96ab0cbe196c732863908ce0ed420780672c1249b44bf93d11ca90ea647f82f70752397c390869f0d7e012454986e10c9a1c8c3db852915ee2bbc2c0838d06d23c5a294c6bf152614b40a0813f165a314cb58929d06d2575479343a985ee1c8434f86bf0092397c37087230f6e2a4c43987c915dd0bde3cd82f707522c7217bc2f70f36339c29492370a6a345a426d6c904cd1e6e0ec85288f0f2a248a1477984c217360e680bf01a514a617b85cd1ae614a46b98487184d1a3632681c90f52162410b8373245a2b0444c86fd0ef25642294c2f70b9a27f4294868d15fe1e6cb648acd06da0a8c3c3479b93f20dbc32686a323ae27448ea468d85ee17344fe852906261a34b648ba706da03fc3c3c08d20f11a3618989f906de19344d08c888b9b45ac294c2f711fd0be617c8aff05f62baa17cc3131d910bde17b8ce10b9a4ba4b4682f7109a14a44de888d2d92023417c8af7159a0db4082907885f326f444696c9011a0be4a4582a120f114a642685cd0e420bdc294878710c22bf45778b010c9a1e6c4d3856f0b122bec42f868d159921861858c5918ba19341b788848f0f1c843c3968d0a521edc0d8885facd61042426d16b0b9b0bdc2e688608e83087413045cd8a520bdc39087410d3e1734461884d15fa2bbc5808361071a20f4462885e909b0c2c3e4c52d18a51d063d98eca8b9b1c8434f82f7118e213446382f71cbe14b4390869f05ee14a43a088d50b9a193464545cd8dc21c847b0813d04c2099c8368243018e1f24acf886927260ed42e648d5895a1c82463c2f70a52230e3db8eca916b096c131488d98623b3a442c9a118a521d612794dc90c32ba42968c28909b2bf4577887316011d063a0887315690bde29482f71e6e4fec8d6826104963f3a3edcec70fb62c4417e8b0c8fb70c541818caa85ef0bdc29491ad0fb5208610483348613121c59542f790425a3497482f7109a2c4417e8b0d137a2c841b4820e85ef2084974968d06120bdc1878860909b0c5496b482190421edc0ec852910ea14b429188210f6e0764426852890431c8434f81d90a52208458e8b1110e62c843d98875963214642538b1a90e74abc41e88c506d2217e2d18dca909b129c67548218a523cdc1d287c9196a08b41074811a4da39bc25a47dba7f63cda11ac235041d1f26207841111c658222e8c5d11a2d1e6e1b093308a5314a43e4879b1ae2174442f84951c391f26294879b109a48dc5af831116251e6e29488d48d334a44936850d0a1e182473745298d3214a43cd8d172c211e6e34c88110d32076441046998a52558429483f907ee3d7a06ec37d01b914a634c85d10d3214a449491ad0f921e6a294c6990a5221cc13387b7235a1c8c37087da90e7099c3e4c7b7235a1c8c37087c88a53174429489290f573cdc97488728ba308243d5452990ea14a42e8487585ee0c3c1848f372d1a4ba44398861964a26f443048738f6e46b412e8cf490c337c41b7820e8d331a644948c2315e20be48d68c328d331a6424a8c2a8d331a6442fc49515f91a6617c830b0d3246b424a8c3a909b3b34634482d8f6e099a410cb130a5a3342408caf10a5a318a3edc7db0a3e2c6a3edc525060632ca3e4c30f05ee2c9c28f8b2e8f7f02fc6ea47b981d60d223cdccad16260c0c611479381ce0a2a342cfe1047a45c230fcc771c0d158691b83111665157e7aa82391e250f6e603960287a70e9476a43b988a246e2012c02501bb0e0c13040398dc6157a012c039011603445088e2d1246009452f804107723f5c01395db01ee0f4c19683db150e03721edc5410a96518469b95f287a700e404580d11c5a248c50880250082009c07b8059077616f4aed8fd707a61b8c19082f105160cec28343d38072022c0688e2d124628440128041004e03dc1dd85f30b76576c13080cf064e0f4c0e28e4b04b608a419d8e111a2a0b021e9c03901160344716892314220094020802701ee01641dd85bd0772297c38883d30a2a34dc25e43d3807214f2012c03907b60cb419780250a8a022c6b889230912185c7e740dd9b5a1222012c3db065a00e404580d1019e03742a28d71004a187c1e981370ac22a1a1e9d56f07a5187e04580d1142238b449181091a2a06143b843d399f60f84b0f819504ae265466a40258072022c1978007065a09840678e2d004a58d4160825b04ee0f02012c32f065a022c13080cf1c5a248c01240dd87b60cb401c808b01a2033c06e83d313fe187cab781370a2201d43dc85628c3f00e406e83db065a1504280856193fe0f4c0458261019e38b470293250b86291472c455dabae4772276c13728c201d425e84c58ab6158423540dd8072022c1ed832f065a03445088e2d12460bcc03585451ae22a1c1f0961f17a203cc0848d1502ba0372012c03f0562577468a8a25004a3bca1edc039011609840678a111c5a248c1ed8715098a0c9c9fc84ed13fe25ec0d88e050b72170c0f886cd04b61ce411444ed8e2e1c542ae870f150e0f84a7b961f215a13b435b86bd0abf204c41644ed89da10bc4bd824f175515762f78e971d4212b2262c03901160f6c38b87150e1e098471689230d820adc35f86b9098a204c4bd87c9085f)) (q (ReplayFast.packedGroup 6 0x19b40ca4aaf8df658aa0fbd26d03ee2702549c57f0ae2359a544c075067e1e4a53dc7372d7129de0b990348bdb17b42f585e1242526be3c589ae94eb30ac6138481184929c614b82ab1ea608348b04a6f9e7a2996270820d025929367c8820d141d29260dc9312825b3f1c524407380e604b2524d1fd0996484a507d24d2416133c91f43318662476a270cf891eea132c7be44c999e215d4676445b99da15cc66b44498892116c8d7407380e613242708a0e899301cc2649208948b15c42c08cf6947715fc2b88cda94531e045144a39865a4a443f54697aace57cc34b412d9ef204b490784c324811a5e1a283430d2e3a32514c7890f22206a512c2b10cda16d22b1cb6b03ea270cae58609035606b42b18514944357ccab392d4909f12dca25884e94370c940124a198f121e443ca881a8d2b18e434a4a17949a0a2250ac31f0049283e26591f88cdb19b4a6149ff88fa175a4fdd5f31af212f24f8c1c50fbe5b4a4c9cea3093229924c4d26d080d238618b8ae28fcb371c6ba831b0fc90cf647093632146133c84541b58c860cf40da83a0914322842b646a78d4e4b34673488f9312264cb0a9012854f2f14ae38bd2852b18b444785d685270a4c153829520a90a4e840829322a927b6a6187432be5279e3aa876a932b160c06545a1812e16824b6c96d132a2b524b6c36712d9277600789c6918f13fc46349bb9fe611448c14815902a20643f4819f028e053c9a349ad84f622624d3cc451409268629e89830a29266e1b49442932f59bc235499586d22b924c3c211273120864108b9d01462a0a4bcc9e70e5d25ce4a98bfe9283151402542eb85d60ba44c081b30c7231c2498c1b318e124a65d383071729240e5cf8373190123ce5da88ef845a3f0a442c36d173921a64348c2c86c3221462e8361185923a663a8ed1162a0c445b648af915e22f246ec4fb275d22be5bd853e9007200c2ed488d8f121832442c36f06d230822b0c37306ba2e5a17cc2f90ac23072434c37317252196524852d0a562db2329cdcf0ca6565418d8d7e909f06e425b47e59b8e2d1a397c2bb29d20b0a17cc2f918391be639786f88fb71f6c446949c8d3f14ac673447788ee27c45a983511681193e5a88b351375029632780a9014a29ea327cbed01462aba284c50913210f3699283cc8c3f039c14445d59b3e01e22e8c1ef04c114661e58068843f087c12d44439d6a0efc20742f7a65a266c269404b8ba2012c17b84430a3217c439086bf0ba9110e17b804b0886174439086bf2d561756ac28fce8953347c2438d128887012c17b884f0ba21bc402582f70e421afc25488850886090c32744a98fca3d6c8d091a3219645ec2ff861f086e12a22e8c04b05ee1a7c02585d50ba214642f880191f9e45ac31d9585150a58fcab188bd101b260417745d585ee17541d4804b1f9d175602587c90ba90f365bd83cd115e181c1774623a86e3f3a2eac80d05ee012c28c86230fca3f3c2ea863b04ba089420880850a51203613382f700961464311828f1019217eaa593a304b520363e486331f9e1f9440684370cbe552cb6485ef10423ee48198c790dfa58aa410c0a9014a29da319c63323a520362d282392ced18ce11c902e8c471f947ad91a11fd6432c8bd804d0bbe0fd42f2824304c60984063963f006210dc32f45e588f6382c40680a51c1d175620886328887179445f86230baa54a44fd885f04860fd4410966f0885213e1d488be8c9f23bc32746238c4654a44fd83f510bd193e9248f8d240e40c487885df1042029470546238bca54a42ea89fb0c4611ec406884f10be193c448485fa01608fc8d94821816622423f2cd052c251f263e48f8b07de3dda3e4c3fb07e24812294c52915e11eae181831b1a1d1a7e1d48fce8a5330cc1838c688a33012c24443a9849623541308085044a3744111414190422812074ca0f0a661f92025c0e90fd635c402588690d3e0ea406e82f71e6e050434c8519253a1bb4543925d2be6083c294959511ba14ac5c7835d167d14a65a48317266d146645e88d524da10342f994c511d2530c15c40e990d20bdc35f92e9075203a48d686e304ce098405f820f14ea42ac4f7438986d20d3c5a040e987521a7c02581411e6e21a417b86b911aa49b41c486e10d3212d477180e91c720ae21c4ce530f56217a025c8690d3e0ea417b82b5041e14a494e87eb0d7e46b40258389062a0da428c8b868a530ea44348f3705ee0ad434f85290f9222f43f585f300861a64a8a96c9298914a617b886907523cdc936869f11aa083c15a92e90d7e0d14294840d10ca0da41b9835d11e62044732882091e737b40259243179114a6b558f370032010c93b8529104123760fb8d5890d30ea479b88dd0e421a7c1d487eb150e52c443448dd8752237479b48eb8a221faa46ec2f711ba0b0a474d30903424bd246ed26d0e4223742068d7091bb1a7c46a82f705761c8445e80430fd658dc34c829929861dfca2348d584963792467cb27060a2d7a463c07908fa1bba461c00b285122664c082ea90bf565428c885e910b098cb28826090e7098413380bf04b521a610488619e2208e4647485f94e212645c14685942e2864342469f87521a7c1d48f3710be17bc2af83a504965614b1f826290bf0ea479b82f70576157c31d95490496233c00a827703e5157e537820d0abd) (q (ReplayFast.packedGroup 6 0x1a40258267083623dc1619341007e020c02c93232d920a649eb86db0f022f4a47bc06904c6299c34f8fcf049645ac13f8a808837124c233806917ae2754133806906fa106c18f83910726124c2328467058229e447b858f2be6065416448f79cca1b6c2cd8411080e518c9f88e4111ee0a344cc8505275d29e62ca86db16c1106e025841b05852756249826300d2099c2338a8b14ce0e441958bd708965b4c16489d5152d299e02584ef09c1266643a8c0085930b2424c8998895312a48b54a51a78e16bcac2467d83224f5c48a83c08bb74e5c39b94190781122e117911c87b713845c491428557138471091428483464c8c49109012a4332102d065067a0814825406984ce01a41558493003209042f88467080a0ffc1da84630a7e58dc18f83db12aa2eac28a8301150a0464216858914cd0f6e1d48c232b090906131826706fa01a4155849307ae00642ed86570f6a29e432b86550e8e0464542828f086e00643af858f0a7e206c129824f102619f45f78e4126460f6c4fd824114a2122c85c95ff02e658122edc2ab00d2046454282671cca1b6c216837314fe0df455d831f07264c6c5a885db1d112d465b184e895774c8c1614a7f8816588410780672cbd29e62d7913506021db46ac875508d658c4978800d003a4fc4061860b0815299e2df83a91e7924a64948acc92ab06ac0d98aba907344d49f7411994fe126408c445f984205e40bb8f9a823329e453f406984ce073c29f82ab0a2e124c00c845f063e20e4233840507fe0ed435293d70322496493096bb178201a4351801503c214541e08301157a2a1421687a9023216042df411982322af241cc2ab04ce14fc22f831f039e0df424988390d4a11ac0c786392d4d20e624980190b2a1b6c5b089551072098a22fc2ab09260064b648299058639941318781022220e422f85f108ce0ffc14a8a6688bf073c1be89550d4a4984235845f2c61299e93086a30a291ffe32a85d68953299c24c87fe8233565424581190951243679b8a8485572434155808d18620cac133849316a60ffc2318b5118692d4e545808d0a7e0cacb6982d504c60e4455e8a8513aa2d4c76c8f0c921b30c4195853f05560234133849308ce24342c78a8b0a7e5b4c16a95f31db22a1455e8b5306da5882486c49308ce2a2c046832b2da60b54131839113aa2a1455e842d1db22d4c1b89620855730c4195826706fa124c0e7853f0556064492c86a5122a02dca1c96308d474ca436d87b512190aae09b837d092616542c886db189a245499483dd157e518403080c5151609443518a8505565812626c1cf0a9e515c1458c35ada62a2a618c267186214fc61a837d032249649eb81cf2d920a6448a83c1016e399436d82630f06096c08d828b00164a740fc4c4586fa44d42d787b5037530c6133853f186230d604684e1151530c6249846706fa098c54584e107ba2554616ca8504a23cda5e0c87f031d2ebe1b68baf06aa2f022f2cfff1ed646d486e85e523b11ee63dc846a984f003493e47b9a5e2027ca419042850f0a243dc828698470df432a91350f6a2d02610d06322da05d47f04b5196a214fa60ec0df0a29303e92b918298134a7429f495587ba255455f4a6592620bb2526ca651499110611c86af045a11047e54c078c7650b49e346ef9e9a2d8a2edc2630722093c1268c0107421bbc28185da96c3515c5b04c01836a01e25f6c00d286d2d1e5c9835b183d2c6619e820d1e6512deaf984b7097a152c128810e947718ec9e38dd50c3e50b2075c289050e03ac97a4a21975e313465b49d58702288425d8dc1049a275212cc2591ba9116e51d845a8b7f32142df469f8d3e2d1c58c491f84a61082270c4e11c2e247a50cc78114312f966af8f3697af101c208805d267d2f4e177872e97a3094c79b4bcb93560d22270c2a305420a94840429f89c23e42149c293053d1f8607382848897112c3f0451d8a56323428e8afe97930f242864bc5a58a4cb412d4bb3801e010caa74babaa2a19b633682c0855f41ec15791da974328541964b9f82b2028256bd44728991f863f0907887f30fe4669451f8a3e2f942918ad6810f016c0434b9d839e333a5c7d071055e46ea5c3c37f05092e0e23488a096db1534a8a8d6c96bf06f46654b59863a0622586cb0d07de0fc47ca4b27964e064226ec4dd065523d647a82868917122c1644b539d7e29fc30d833c922324445d04b51a8c233047734b49839e227a5a3c53519cd11168da844523892d0e0898c60968326bc40d4b098a4214d458447058f521c1259ac2b12bb12cce095822a965f24f41964b27823603840c74b258ebe01ca590ce7d0eca286258dcabf11852c5e6cc8cd4962b19043654b1380c60b6c709449389263372588c1ad034a062204cc0992a891f2648a811b0e06038c17843ed87da1f22544c2d705b22a2430c807485572c441558f9503fe43e2588c2ab041a08047a14b0d9efa0fec9094ae5a9f6331a571cdb715bb121c6ce451f8a66147c56e46a3885a1a8c55e4adfa4a23632141c28326a50e8607383a095b71e0c30643018f020c0253cc48714f12b063358669182d29c65389620951b286428843f989322a3203ec07d05090fb61fc83ed07ee3dea55fc187030a01d2548c54b14424a4226ec53f0a962884a30443989ba114421c8a90957702843314ab58582) (ReplayFast.packedGroup 6 0xf0c5d7cef90255297616b8a5d00e92eae2438bab178e0d3c5ea4bab86b60d9c69644178af2399420b4b978a7e54242a24b8789fa2642010c4210b3213ec0104b65acde22fa5b1cd3117692d866648abe96af11fc6ed4b538b361e342ce47978f2e096a489cdd52d060f0a38ac5f30e2a3a7c4894b51918e50dc5f14b4b8a9651f41ea4619a2863382086c09b0c32190c0864b47940a2c6610586ac962f4ffc94e4adb86b632e255dd16922e6133c8b14ab5956a16042c48bbc956b346c2438d24947b28f45a34a97841e2a4eadc836728d92a462f99524951f00645e54a7b9ade121c6be4a73890e30da538c25d0b5e4f1a104c2091695122e5da8fbd0dfa122a537c7a52c6126ce12989b294bb026c19d95570f2527a650c851485ef039c17b414d829a01e226ec9e909b90aae155874e8c3f301cac242f78c3e512c17b4869984a326465781e309d11f1e52288688bd317a43e349ff8f121dfc6cf49e7975e28820fec1fd1a15276e356833507d61f2a48fc36906ce304a47bca8f092232fa39fd48325e208a439f856491a3034c05f8260918f141c46a89f4911b17c4aa546ad91a21ab23c7c78f0ed50fa603a80e711ed07f60fe90f287cf0f9c1fe83e9237d1f7e1aa836f18951dd6b3785068e8b181c1ea444f869e0da462543b9889e0ee2375c22726f61d12278c76b111a279a1dcc3b92005042e543810a89bb29cc5d844b994ba08e419842f7970e1f7a0dac0dd13b506560da8019032a17bc38b87150e1e0bdc3ad84f1080e12ae06e835988b227fa17bc1b5032a1c5c2f78411143612aa0cac1b506b21ecc46381b509ba009419182f709de39041ac87b3293612e40e289f1138e06541c344b9836a137417b84ef1c820d64a4d871104c60b2425c86eb150912e653d930709723a442c7890e8dd714bc48f85b489bb137413345939cce588226ec1b506b21ecc17b949b08221c4422c853906461dd4542808d0b26561c0e7840b24da13742d78a6f28461baa3baca85036a104429c82f705922c6425d8c3486b306d41ac80250f6e1dd4463c53928f51dd654281b506b20bdc012832309de390436d8e65260e0a2498d96d30a5e0e1a1acc35904cd1bae538838689bb0614000841326f62fba1acca85036a0c8c20882f7293614e41c8840b24da1b6c73292c50c3e29c454542f7836a0c9413341b584c6037403485ef15221d6c3b08019036a0cac3758359080e0bdc2e586e70d221a3c0fb877485ef1bac2f788130bae1b1c03c86ed05ed0d66463826700d2098c00c840309ba124a0daca9100d21d9c06e85ef0eb61d8435d8359080e11f436381b486b301a454887610032098c15b83590925231e0348a910ec21d6c20885ef0032102c06e826704c6231c1958a7d0d9614fc2e581f70a95231e3ad876108fa17bc35d831f0bae204c4634a919d7601a253fc0dd103529e637784e894cb2d0429f494d86fa0c7c4a64a4586da0dbc5d448c78c6e231c22c47ff88fa1ffa375c6eb073928f61b68355172d13761c984dd056e0d6226ec5ef0656274432a893d049e094c26e43598bde0acc75d875b0caa0d642eb853f0dd20e7225ac04912aa12d2507c013108a0e72503d16d052e44fa4ebc6e314c927563c08ada93631e7c3a84775a5221dd24c6c22b1a56025c5b2497787fe14524a3c11b295630724a2cf27041a41f2355c6ab21b904b60968a0e924307c487b42098412082c7c744778b1604621bfc9210556450c1bf8170806747448e48ffd238600cc83c445788ee14b422b493b92620cca264ca45099124ce02196368f0f1e1c27044758afa11d224fc313093d2486a1d84e0891b123458b490b81c2554a47bc09b1cb923ae3398bf091670c8472a451b8632146a3d2c37d1ab1087e3d2926e8183030410f483982623ab212cc63f04b1111e2b784468d8f07544bb417f8f4605fa351c1d312751176183845c8cfb002c5ab44b38b7a12ca2d2c1ab1289154e0eb89468a13163c4854475838e154a225c5ef1165106e3d98a3c881b2a4c4d84157924255aa08fc48b200901a6034841b01ba099c47b83930722055c2f88839081a18ec9bd958514ce0c042d78d590eda1ccc1e0811f1462153404d8bc900ea1fac4ba844b063e2a2a206c41b00d206d67e785a30b7d055e20d8267081a23dc1c8806914ce055c991841082af106c13388f707221034131824f0c764dec0ab831f0726124c06e82c113d606d460083a104360cec03a85090d8d103620685a500d211d49918fcf17de23fa23ac8f704ce055c18f8069156a0b22206c8f704ce055c18f839301ba01a4936937d126610344db8e651c824cfc23a45a591ee099c0ab839100d2098c20d801920d25aec0c892610d4a2f04351937d01861e444758fce82af099c47b8391072601a413180dd065619f431d937b0496093c2d287eb02ad1696b498a070376152a0abc2630cfa093c125863b26f6055c04688f70656099c1c880dd083601a4249843707ae112c2d28657060235644c6825700e60e1a2d2c44b0b4a2ee4434467d82ae023447b8069065619f45488aac8cfb0cac16a96d30d3e3f3a0abc267083619f447b832b04ce124c034826301ba106c00c815715221fac5eb844b1515055e1c8839304a20b7416d825300ea055c4ea86db13ad299e9eb818f02b20f024eac657188a1db496e875491ef)))) (q (q (ReplayFast.packedGroup 6 0x57ac3f5430dab2a29bc1868b7e94df339c18c8cc49477006c50bc1cd010201fc44f478f8ee22afc92d878e8a234ca42884a01865e3b6c19649b19626270a4d7c9fd134335c46a349478186098a31fc2290446170c31f838301a91da649c87688f331e443cc91351c8a35a2493c3cd28c1237e38b8a7c914b0e4403a41fd9a16082c0fe4871845e442a413ca3b0fdf29746034797a67e005402b805b0782096c3c182988eaf06b40ad87968ea32a2450b4749a2ce45a48b6874922c51cee0a993548c5f0c541c74563a73e0d2227ec0cb1ab9108eadc87f7288251b43a787a90c5d052631c96ae823f00a40e8837d02920fca070c393003200a41be80e101ca047c19284fd030a21fc0ac815d105201742a2870b0fde1e4421144fd84ba039408f831f292e0adc15880290032038441384eb02d600440e8837d018e042403a808f1c5a0f5c2b184fd080a2a8c2f687570ea257f439d88490f7a21c44528fb7295a3eb2452c201254e40623a8c0c70ea11d5e2f687270ea358e411c96028e4f57fcafe9645099e40a22b1c0e504ba047c18f9497064a00442958bb912e114ae71b85630a56169a2b1c5a7090e14b45ba434184762fca08fc0e10052046a072c029003203840e8869281c3097400c8011005207441be801d002e02dc08880e501c6033c674832b0eae20ac29c89268023004408f80e10293496404640e1821a00461a085170292097415b8325063e047c00880f305e60e4c0708af118ce30545cd8c3318d20dec33581bf024a1b5c3d3845d028e229463587270ed903861c983410292006412e82b705620c9418f811f005207441be853f0a9a045c2b18663016e038448985bf122200643b8876d135e195c73b4341864a23fc0a4854d04ba188a0a4c11f064a05244148544829307440c7815904ba23fc311411f805203cc0e8837d05e615bc1a0831f064a0ac412e8019023e04444138b610242158447f894709123f3c32393c7180e384439380d300d6260c40e86270d42052446f8750928f047c1be8029068204445b083250032209c29f85030cc61514090818504ba0adc15880f3128e1ed4a1985951cfa1dac50f8e5712a9251e19288ff04ba0c7c2b781d106fa0bcc4a386471dae42ac232806b0142207431393c713061a840a48e1111be1c9c4d841498fd223340a490a50dae2baa4c1c5ab1601251e73b90ab080a11b404f850690f328041ea45618f5a3e0a0a3c535039244f40a3411f823e0d041588325063e00a4179811701c2158443c8afd19262e946439417187521e63d68879261a251c4d089830c4d2686566835b15d9260e09293390b61251e5ca835b185d21e65808c8b1752505461f45618682047c3a3859b166a158240ecc930bd7121c63f411f805200441a0828f063e0c9415b825d103a006415881d106fa242c4e1854d022e198c05b837d03a2033c489886110f217ac08f4879818e57ec274481da16e14fc0e8837d018e475c2f58117118602dc0f990db2bf6033c7b4434186821d5c12e89150092188a3abc02929564a44195969102350d0601494ab103a09741a0832b19d214fa1a0c1d106fa00a408d80b7011a097448a890b00221edc1918711183a033cb088e770a72141c2ca95af1cca340a086c02903a20df41f940df87860d04086863f0e49004643c83d70a8a21e438883250f6e260c12e83d7005207441be94df023614f448a8011011a52ac3ab80df128e2684a7186430b7254945ee498390f20f5c97f899f29bd0f861eb83e090f30f5c014887907c20f5c43c83ec87c3022402e83e090f309740148fd724ee16ec2838489044e4ea41928914805300a443c803f00860034005825d2c221f8c428ca0107a100a66318879072600fc12e804300520034005837d130628041ea84ff09f20eb4a6e864300f10eb65b583d7018e141c43084e908b2013473b862711b601dc21b80790fb2367c42885ed1f9a0eb4a7f4a0186fa170c3038603044e141ca758e65084229ba4c1c043007e104243cc03f04ba003443c8b6b047d249e12e8b6b124e190c5f7492787260df44c146238c46122243ccc63007e0974006800b18e231945a88927047f09c4b108bef047e50dc43c492784ba003400589272a8628047e74c65807e0974006800b18c931c6631803f04ba0034005854518cb0c8c5a8c1f316a25882631c03f0086102a630c3230049314eacb83151ac530963db8260968b2d146278af306163092626cb7b051908c67cc82311f4d16ae0e481450fd2225c2d582c70f5a325238fc7b31212195438f43db851e0f6a625c7f72b720bfc622c7f91a1120ae370882a986f022c02540658a02019261ac595032130c602e942494170cb4505828c98470b740fa499f864a151214fc29f133e04b2600c06312950fa61f48e3b1801053616e814c983b2664b424c1380ee4c0ca974bf1ab9e36525d5cbab12cd190e321822683f701e416e81fa97c707340c7811102262d825edcbdb28ce3a0a5edd0791ffa05d48e84bd3803212fc7258909127d2d965b28f40976f12445db44c9899216fa5e4c5ed17912f2e29f83cb0a892f26b0393b717912a3e7329585151d2f2686a95fb1ec9006e0e6801a923f247c6c4837317b52f1e2418de0869739942f889cd2b0a0d2a33ec603257104e633e802680cb019409c4bbd803a09f41e04bb19df2) (q (ReplayFast.packedGroup 6 0x35141308231096e3b62118c08100fe033c0688039000603c40af801929a601d42348c570e6221fc5cc806b18aa42dc2bd865282bf00e418c85eb1b0903c6078815f1892310418c8aec82bf00644fe88bd04ee1b6411840f1803227f445e94d303ba09dc13d8027016e043c0af80f084f727f445e827702c608c61d2834283bb077418a831b1a69077659f8317166d000e001803902fb361424387e481831cac0df81510b1605f2039cd8509222ffa001c039117a27f404082f30aa201fc00c802703ba01cc1eb80c1192e000c62441dd84f60982001caff18b6071c17988bd16f632340938d850f4227f4147806b0e560d4c367883f107620f43f48881118a19340ee84f704620a4c00193510cd231fa001c7a10006199c2fd94948527323457f81270d0219fc85b84f48463147427295b2818302041798039117a27f42a8807f0032009c03980c118ba0bcc45e8b7b18aa1b544fe8d8504c21934118827b18820d7410c427b8276086c13b87910f165002118c66918a1086639587a7292a22dc46c867b0dfa1d4a060c0391b0a0c644904073807227f4003807303aa21ca039c03913fa22f417980730b9616f44d64073807227f4003887304c200e44fe800701020bcc45e855100fe009c060807311321b0c15d407381a202041798039117a27f42a8807f004e534c2d082e5000e2dec329930704f61fac10c807900e6185c2444219807227f4003808105e622f42a8807f004e027c11882190c2e10aa13dc0390a7d08c610c8b250855086652f860d04321d52039c2f3117a27f42a88b7b260e194c04f853f00e6297c4ea8b6104330ecc2f88f4117fd01ce215876500e500e617980d1019e01fc00c80dd04c208643d98039094e1f6c03880070dba0f7c15e887301ce200c146421980320984149824f0462086406e808100fe0344067842904f6171473289a3037a26442018a5f04fe254c751891b08da027c01388b3016e193c596864d211909ee040807f019e034400c8219046210a406e82f304f6009c05b80e7057109ee040807f01a2006410c823104c20a4c127842901ba0bcc09d80c112021c8428b84050a7225d487b84bb04f62d84608865f0f7215bc1798ce3071208e4393442980320bcc3ed86e30f92227c26e8ce2852708c410c801904c20bcc067887309a619cc4738901095a2d1a118c07f074a08c40fc8e650a0d08c600c83a504c2037417980d1019e01fc040827503e2009c11884c908520a4c76c44298102006403f80d1019e0bcc13a8027089e240436086e307aa53dc31e840510a610a449881431f9d18f610c80dd080e1c4c22c863d08da314a264c2f3074a09840f88231089e020403f80d1019e09d45dc438994f60c541c49330889f020400c807f01a2033c1798275004e0374283865f0db61e343c989d728fe11941ed84c88463020400c807f01a2033c1798275004e09841d2962d089d086600c82f301a2033c03f80811872086413a8026843308c4130807f01ba0344b1683df18720e940678219089f058c083834287bf006417987b300723a944a787da84330074118826101ba0bcc068807f187207c410c84030e420f546e48293826e2394b4742199872086400c801d04620e94040807f01a2012414985d9089e0d842b7891103160bac08d4293810201fc61c801d04620f7c1494361a6621762149c0dd05e603440678bcd06c2046c3c9829319c12f360688bb981ba165a1efc3a50db6141a118c01904c20374040807f05e603440678c3904ea43dc7758b7b00720f7c118869104f6046c2708ce087bf098403f83d70806297ca83872110e604ec04f95a52baa0a3c0248a171ad60f7a118c2f3003203741308c3900722dec040807f01a2033c775827504621c84473930700921014439813b013e23ac2368e7691d7197c3dc856f11d525ce57e8921890e2bd2475c5d9089e4cc22ecce7318b108c600c8261010201fc06880cf18723bac4758b610bb20bcc87b80dd0bde1b043c9813b04365a34040807f0032338417980dd04c230e401c836101a2033c775808f04ea031c1eb8517080a046c490856f12e62f34998816b2c72189c577810304612d862eb8813018100e63718ec52d2a1adc35e840300710af606e80d1019e01fc04080070d7e0d5c4398975004e02dc15e497396a65a042ce492188a611c45a2459785760b0cb1b82e116c2333a215c46d12e50bae00c82b505e602042158bdd0a0e17bc5dc82ea88570bcc068965126123aec28341178032009c15a86c1137e275c35c8921022e175c66784290856165a5eec261019e22f425786c10d7e196c2834bb98102074c03f80d12932033c05b80270bde0ea408b8ccf173e2e6e3b394c0945309849d393091cc925d64ba85a093bb1e243c080db18451cee3db8323213d15ee09381bf0af61cec080939492bf1d9c32c950b29da18d4a7284a18bde12841d1463793ba214a286ca290a19128631b895e82770074006821b018501ee10684a1027601ea25ac4b511fd01ee950807a93a317bc72693ef12f627425cac63b1baa4c540694b7f8be2118c32e4b518be2529a516c451019a28b2589c6e31d892bc619182608bf30a3c18e96d285f73f7c11c915483db033c2fc41df8bfe21743de87cf100e22a40f681df05f60e7a0c9c07907464fdc0c94a8996f62dacaa64a6f8a2e) (ReplayFast.packedGroup 6 0x18a47f28fc31f5e3f8c04a8ac31fce212404e815e828b0f5c00180c1022e075c06880cf00fe020421b81510c523fbc7f28e351f5e17f40738027028a36fcb208fe30c72027432c8ff3059a057e3de9275254e180427582c51255054621b80030182045c06880cf08a2294c32f85f110be4c24130414581025322099c77f0f160e5443940c1a932034403f80c1074a092c1d495430b4223541ca93a705c20b9c3bf85c30e4a04ca060c003140a0514060800300fe02040a8840514be2a1c2028aac82a3034451481f104ba58b4a4c81d3019e054432f8bb502be2f043518465173d057e26e89ef0db230320a8c1d302a2333c6df8bb5029e0a9c32a8657127a175ca9083db144105460e9856f0ece108437689cf05ce0b8c03a82bb228611a434a83e2829f1b6497a4145828a01fc0fc86090b8a07cc12e80cf095e0304068962d2932074c0018081022e3994a758421004611ac6678a3525ea0f6c3978ce71442122c7f0414580fe07e4304926d0182074c0408405028a00743858aac828b020403f80cf0006074c06081f9080a18242e2926d004e045ca75878d1d1645aa08bc0031409041e7328a048183526406880cf00fe020406085c503f209d40a286b90b2d03060a2807f01a2000cb1680812ca209841d280c12932074c06781172c6e2a9c15c80e7004e2d4c0a786e304ee041c234809d2be605441d18fcf08ae2ed20a8c77f25d2367c51f8517124a34f45fa8748829f039c3f3828d0efe0cfc253892a822f0514b2883a504c252640e980d1019e01fc0408bc1113e02dc08b89390576165c74c4117a93202dc0e9887f021202843608117077a2d0c29c8988828b01fc001962d2ca20e94060949900060344067808107e6285c26e8bb4818352643d98ea50f1224e46cf8a0480070bcc0019651018103c607887f5172503c607f94848183000c17980d1261203040788b8b090e2dd2078c0c101e22e342438b7681e3000c06882f3072a1dfc3cf814f060a0064060825d00fe02040788b05166219ac326861b028a19ec59188b70db20d240db8211048e2caa078c14f0032000c1be82f301a2033c03f808102fa0dcc1ae80f1253a057c6dd40f180060344188801901820df4067807f010203c436c808500ea2b4438189150a9d03c600182f301820974068807f0102054459e8ad31676186c44f80f10a42079caca853f11f61a84925417d829e0064060800304ba0bcc06880cf00fe02040cd815102fa03c4671419b872a1dfc36c8349068e1064671415f800609741be82f301a248ec201815e82fb000c12e817d16162b8459e88f116e505f63cf830500060974326861b02fa2c1c569866b0cf622e44628625167105f6326800304ba0bcc0a28b05159e0e5c28b923b161105461888b03163a0514587414f818225ca0a2c64d0f4e19ac1ae872b02f9030600180c106360c1c0a2814f02a2311c2438c4282a302145398c3a829f034400180c106360c4c0a2837d019e01fc0408965183e1b645ac80c11c3a0c6c06882f300060c4c98489f90a6a1a345c941458006030429a82f32c7e0514060831b00060344067807f010201ac0a7835d0f3e1cac18d800304ba05445d28b910c9a19ac0bec19b0dee08620a8c00306fa0344067807f010201ac414889f0ade03cc55f81210b55053e1be898f175221fc03a8bc1113e04842b780f30b55051606081510a6a0d6c48b80c105e6000cb1f825d0636322c395815106361a3460c8217106e4ef2060c2f3000658fc0a7814504ba05f406084871bd50306179800304ba053c0a2963f02fa1e841af864d018237744788ca682fb32a470193cd042620cc40b82471bcd051600181451c3a324c181827a828b053c001837d05e60344067807f010205f467382f9246e262c62486d900ea048409b8145261227e20a2c0ff037e01ac85b81450fd2225c713417d82fa0c0c2f5417d85e6000cb1f814f04ba01fc118817d03e630f41b98ce282fb000c04284871a95053e00182f301a2033c035814f02fa48dc181819d04f735440428d22833b000c0a7806b019e0344179817d246e0c0c0ce42319aaa0214693419d890e34640428d4a82fb31245d396c927ae153c095856f01e6048447f85aa829f000c12e82f300fe053c6498c1b174e5b2464b87a102aa15bc5ce414f800648dc0a782f32c7e05f41ae8ce282fb0bcc1818d271bfe2dec296853f04fd0556335864d0339053e17980032c7e09749d383a91cca2c62078c2f30102000c12e949700fe4e9c3048823003a0ea41be80d116920bac2cb4039837e50ba001c03902fa020403f80cf01a200e400180f1003227f46c288bd29a60bcc0aa8aef04622be4376929d026e208c134807511ca053c43f8afb159a1cc41a8966510620cda118c0391b0a055457f8aef010201fc06780d1000603c400c88bd29a613ac36a8261049607c411880270e061a8c20e8acd15f65994421889b216e4e3a118caef069e08c456690b72ae22f02118caef2cca20ec57a8aff0f4e0ddc334848111462ffc398878d15f5057e9468b1682ab072400183a5007236140af8c5b0f4e020403f80cf01a203c41bb8019117a08c40908703026e315436a827b17fe1e3462b8c5102aa1cc433492f9114e220c23c8eb484f700e42488d84846300e400c807f0102034406794d300ea11a44fe88bd05e6))) (q (ReplayFast.packedGroup 6 0x2a1c19581f3021e268c16085d701ce08841d04133880a17c41d988650911043e040807f019e0344001802506fa097406080f901f7038455340f98032284c4ba86d910065a12064c019004a0e4c1be8a1b06460714725871b0ea258bc50986d9068d030604a8053800600942028a5f0726097403f85071f9e014c4a594970e362a1c556409d812a000c012840514be00641c9825d06fa01fc04085cb0b7a2784a2581b90a1a1fac04e82251f9d027600c86d901f502560018025072609741be864100a2000c012825d0eea17cc0408853000617cc52f809500a20094202839304ba03442378507013a0c9447f8e37040219dc1d480a1a1c208e47df409d86fa1b3458a858f06461c3c74f8ee30dd502560288405091101462f98003004a10141c9825d06fa0344067807f0c8200240288fcf00a7045c2028a5f0032020427486ef09690146ac2861f0566209a004c94b274e367c06d40038006020404e800900a2101452f91871156168c8c44051800601447f7823922dd01460298009013a0254060800301a2033c04083d700a23f647f286291fc6100c01e8feb01f23fcc06480a1276d03262f78a5517365902028c0530012027404a800307ae014421b84512c8236fc01a9139021e18e432c80f91375014604a8003006a08bc0288239226d014602982010012027404a800301a2033c03f808107ae01440878ac3276e212c14b829d0f8203741cf86f10192463c20191a4821f45ec201917480a3014c100809d012a000c1eb851700a23a1c88081d50c7603e48c185ef2b0a301c0a2875b0ec242dc127881a81f30a74557405180a608042ff809d012a000c06880cf00fe02041eb8051276e1524147829705361bc406e80c907e641ba064c28f297a333c0648a9e80a70304001815e80a31a0c14e86fb09b60ec2004c0c10006027400490cf0bc239a47d78e63077e0344067807f0102031c1eb963d021e432421f809308e603e420390c70a2e2b0cb1c884910961ef4941886d1116107c24d805100a619e4a5240f9813a000c06084050be2432caa584670b464332004c09d012a030400180d1019e01fc04083d7001238d431480f9021e3f9c279885d0f7a1f3c4248e7b048650dc9e3809b261a0d2cb208ac31fc503e6001800911e5028671a828f05360fcc7cd4009813a025400180d1019e01fc040806b07ae02848a080091d1e043c055c22f21f50026100803500aa0e64063913b087e024c43784f308e619e442e88570f7a2bd43ee88070012218c45480ab255203e420f839f0a6a15dc67240a1813a030400180d1019e01fc04083d70142075431d80dd021e04cc20285f12a96196c23385db028a051c0fe82010b4646820a3c8ff2322467c31384730ae231ea0a2d68d1b0d04ceb20803500aa0e640998ac322fe29648bb809309e621743e7880704da0022099c8490f7a13cc11c9166821f18ec0ea809f25e24a240138465021e555208bc63916fd028600180a1047243fa050c00302f902760018684812b000c342809d012a100c0eb80c100060344067807f010203740738027022e1b64050821b04c259448b5811d11fd045e0eb80cf01a2039c0138a5f022e18ec2d08225049e142c0a3842108d653ac4878144813b02540eb80c100060344067807f0102062c5b380e7004e027407381330692045e08b9309028f399436d8145989a0f5208bc0e710e6541c5bd8723050a16f44b5409580060344067807f010202540c581172c8210dc446843c822f0254060800301a2033c03f8081018e0f5c08b81512bbe033c068818b018e08f48c690d1232e0e6402a809309e611cc0a2885d0f7a2bd463680350fba201c00488a910b611bc05592a901f20e7c2b781468317075ca6b809f1b7505460eb8fef1fca38d47f88faf0cee039c4378027013e3f9a0a2c629047a155208bc0c10006045c08ec6290472338a08bc117080a034404a800301ba02040eb807f019e039c01385a1028a552c487865f0bde2bcc6398517024203440678c6f170e467408e963f189d051608b84050a2e025404081d700fe033c06880dd01ce009c04f85a108d6051429c84bb12ea0b940a886910bde185ca5d4151810201fc01380c10b3e3b144738261027623aa0a2c09501ba02040eb807f019e03440738027013e045c202846b0ade045c202851701a2025400180dd0102075c03f80cf01ce009c2d08121018201ac1eb853f0c4e13ac7708151028a057e7d78239218905468ba9185276e134414783f320cd051631392a71e0e1ef4121884904c24c2475d85ed233a260c40e86a11fe659f48c14117812a02040eb807f019e034400180dd01ce009c04d809f0c7603041eb84070be25614aa585792be614344ba82c513025a5453791a1230e432c8c882010c024a1c27940958182000c03f808107ae045c0a2809502be18a204ac3d7010201fc00180c1022e05140a8840501a2066c23384630482062c47f9187220e432c04a91908317075c39092e92d1a24ec407897d037a062c38f8c828337045c1eb808100fe000c0608145299205420afc1512c4e17c4100910b231602549a1919482a3033c0688b6701ce075c01381510cca057a0bec2331769057e0eb80e702fa057c162819b09d624ac36c8a2f0fc1066e0be8ac3045e1bca0bec22f2201057e561822f109242ec877910282a3) (q (ReplayFast.packedGroup 6 0x38b40f340ab86fa000c3fb828f03fa097450880c901e6040c2a780ab07263b9429e961f05520fdc42a40ab83fa000c06480f30a9e38b4508825d2d92088c1478a050db60a2c14d80ab1fb1032600181fd1c5a033c12e80c90286153c7cd8223045e413a0a1c28f03a20df418e40c9851e03240fe83930006123412e8e2d019e0df477c889d03ce213c0a181f283fb0a3c0e8837d000609740678e2d0b6e079c0fe81d901d107f606781fb84ba07ce3db828f03a20df4b288c6105ee215438b96d283cf150c6d6862283bf12545e341c5890612546f441bd81ba4dec125954911aa098404d82db114906be3268dde80570b242c0842c800b024c01580cd000a38c202ac2010bc201540ef84f2833b3ea411c908083370a4417d407d855e5b4c2ce859b08c24aac47a93af00f906360278a692969062e2a1929d0aa62dea002d2830f7a013c2398005078905460a88c0f235105460a8919b099e45f20a8d257099645e208ecde3174d046e01f811b27e239049a0815102fa099c9eb811d045105f613382990f06251a08ec5cb0b765b24a6c86c482370544930811d007e000c0e6811b2bb64bcc23884532baa0ba40be8b290d0905f60018e2d04ba088c283411b82a207340c7815d000638b408e9631023658fc32f411b82a2498401f80032bb6073497995d505d2063c0ae81af1c5a0474b18904308762ca408d4151803206140c381510006284471680dd0211054612f83dc823b00fc54880030106016402b811d04be2afa08ec03f1522000c041805700b24e4c2f9825f023a11bc13396c929b2073c35286c500ea172cb53411d8006054208dd261023604740018bd682a3099c13193d70f2d0476930803f0112022c02e818d07c20574a4f92610a1e1be48b5411b807e2a8c08e8a110112022ca9c85450a7a046c0c685150d724c7208ec003268213bc147811c829f11c4249411d87ae04748b182391fc5047608e93b681cf1fdcadc8c4b2c9501fe103880919f1014e2f8841080a30b744ee825d065900be521887280070344001802506fa014c03f80cf005e097473293a7072628540288081028e152c191853f28c5020631a867480ff039c0018025005e2854029805100320e4c12e837d01a2033c03f80810fde053c0a8817d0f2258b45b8801d1dca00bc06780030032020403f805100a6039c0a8817d0f220344b168025142a09741be87ef05e224c4232964282fb1d7c0688025019e285412e837d0fde0fcc00c8393028e10840fd85f90dda273c373899102fa14bc53a417d94f230a20a8c0d100060094067802f00a6285412e837d0fde039c19183930eda44d439b8147146217e476c869f01f314fc7e740e7800600940178323142a014c1c9825d06fa17bc58a402f8006009412e837d01a2033c03f808101ce03e401783250a7e2ab2017c0530006009412e807f03e6020406780d106fa039c07c84e900a200641c983d707e60cac50b86f102a200bc36d817d132217e40c58c291936078c658418b8a5e223c19e8b93014e58aa017c003004a0df41c9801900a2014c1958151010201fc06780d107e6285c12e80e701f207cc1eb8747029e1f842fc818b08061c44017865716be44d42c7825714ae14bc670402f921e21a44c88bb70152223c56d802e83172f4c7e7836310d105462f789d10eb61c5c35b870f06b2101a073c05300a2000c00c802507260df4073832b2c5e14e422c84070e360f2400989d081cf000c04080cf01a2009407d8a1704ba01fc0f9805100320df40ce815109d206f416080e7004e1e340c5859b0b7e289448881570aee2ad40f18ca28317000c012832500a20e4c12e837d01a2033c03f80810316001c0cd41bd80060094192805300320e4c1be85ef1d7625ac32a8b40833b000c01283250102033c06880fb142e014c0288019072609741be807f29d6243c32f800703360b0460385ef29ca05242df897f0b0d066e00c80e7051a4de436c92f500f201d41f489d281f70df407d418b800e27aa0bec01901ce0a2c0a386d9279d057e32a8a6482a3014c001802504ba4f1cb37805101a20df4a1b85a11dc24ebc31d801908d6166c32b8b2080a70144001802504ba141cb37846d1cee014c1d48133813a0804050410f96862a9a029c003004a097402885072cde11b43eb88f680a310140288053086e043c4468fce821f000c202802500a2014c12e8b648193009404ac37d01a2033c18e405380060094029832500a210dcacb85352999014e0018025080a297c0298051086e000c012840507260df406880cf065602540e281470bf223da04ac08100a210dc433405386462872028c0cf0006009406483250266285404a801904ba0df4068807f01020274028805301f25614528863b164103260648095000600941c9825d06fa0344067810f028e027402985f10c3d051e0b88750821f025408740c9812a000c012840514be03241918a870fd618ca064c0c9012a000c202832b038a043e028809c8193025404e80c18be225aa04ec69d0ab902560018025080a297c12e80d1019e01fc0408095013a03040648133028e2a1c087832b03e625ac24480a1040223fa050c0a1047a08ec7d84147804a09741be80d1019e1fac07c8a1514ba187c244410f812a020403f80cf01a2000c012825d080a027406080c90266297c00c839306fa) (ReplayFast.packedGroup 6 0x14c2f883ed26f642ac09c88f904c2092cb10961082730744069410982720424012863b0006050e12e8e2e8213197cb1f810f02aa04e4390800300d607cc084815b06760aec0a141f3800638b41e04109821e055409c8721297e000c0ea80d11c5a284408482c3135d04e6087954b00a61232087c219021e07ec2a2410f8272195c0fd810f03ea092c12e824f02aa18ec0ea822503e608c450c853e84630e0c210823105761862118c0030cae4d3c29f8b7b117a189c0a883ff2a05089600186570c76075419695632caa07cc2eb41fb8272055431d81d503f6086432b8e92844312447364219821e39da0fdc10f027207d4125824f070625bc38887390ebe39dc1e0800d25e2195c5af961707fe408a087c1f504ba043c0fd824b17560024b1041fb83ea0e0c127824b0272002439c81fb12de3cda0fec48719f907ee0fa825d027200249cf8a0104963cda0f9c9a30a7d04560ea81f3022904e60fa824b04ba0e0c087815503aa04e400180251c5a034450883c103f6338c26e81f3058507ee0fa8139000628440688e2d0db609741278383021e145c0aa81fb12220d820fdc3c1004a075426e81fd03e70aec19d8108827304e408781f504ba1b6c125824f0706145c0aa81f303f63cf41b081fd89ba07f46b541fb821e244408781f52b0a17c409c865f2c2e07cc36d824b04ba093c1c181551e6e58840fd84dc83e707cc09c810f03ea56142f886db0cbe092cb0b8219122202349948b351e6d086609c865f2b0a17c423581f52c2e086c39f95a683e704e4ac285f103ea092c12e8243021e3cf449785e48273197cac285f10db607d4125825d017e043c0aa856f08ca07cc2cd8139011a15341e093af166a52bc79b840b0ca104e6125825d008a02fc28b81d50432086c9d795d901de04e425d4219975658841b041fd858607ee1608bbd04ee282a0f9c465000638b41e080d1000638b401281f3149e14f468a877f02ce4ebc4fb82c3279107d65ca863b000638ba0f3c45f18423fb40b9906a821f18ec0ea81cd03ce52fc0fa8e51044e4f1c6ea8e0900ea003400a92f728664bcc48a8ed704ee140c08741f583ea073431d944e83eb05540f3825d0eca17340f9c003004a26920f3c1e7039a18ec32f86db1cca513c05f81cd03aa034c0018e2d1422151429e8e05078221ec415803f175d079e0e681e70c764dec06941e780062fb431d853d03ce073400a80bd026a2cca0f3c00301110556004815483bf52fc48c8691049e301a0aac5ef0c760754ac2815503be079c127825d165d079e0ef85ef2b0a055453e861e83bf077c2f7958502aa1d843ad94bf0c76075448c807910361b1c303804b0c1e15020efc5ef2b0a1d84b279588838b521c57441558d7e07542f787b30c761d6c507861f044e0074a828af1029758fc1304121968a2ffc4df8b2882172b7c0e8837d0cbe243ca75963f04ba0484666810b286e02ec413410b82160db41aa8bdf27c634e2090cd8d04ba3274335963f05e62d54482831f1b1e18746838a2303ea1b5c09290df045a0912085c10b01162a84430410ba9d6197cb1f825d1f7a1874085832303ea13a2085ca230646187207dc7a102a90026001848d01f6011c0128e2d04ba042cb0880ab286e002402d8a788013011c0018089007e009412e8e2d091a03ec08580ab286e58441c980dd14f2076400494972c6a1d3a085c003091a011c012825d1c5a03ec055943707b2017442840ab8eea11b2023c1c50216000c023965118961a12023c0ab01ba011c09080cf038a042c00187f700d65944adc8261038e077c62585172466052a0efc00312461c844d485ef1cca1b6c2eb86c70909011e08580fb0156000c24681ed0dc2000c5088e2d1246077c28a804707a221dc2e18a371cca1ecc2ea8ec483bf131425e968f1d7217142e585bd11ce252423641c58156042c37080fb000612341c0813705da0f34493869b01de034406784ec821702ac001810b079a2a1c00185448217000ca2080fb0fee01ac716810b04ba525c0e287f9060e355c4b1805d07a2170c717822f12c107162469611063618a44d394372c4e21c430d8d0d03c6327a085d4410fee56e445e87a9038e0e3c41f87e9188a04946b8814a81f7000c073c7f701f6039ca2081f31341039e07d8003008202ac07395db16f5039e00194b301f61c8428b80ab0dc228fc3db879d077616f403580e701e60b0c15540fb8006010405580fb026a022207dc003077616e470285bb2966010405581c50dda1b84a9c8d710a1e042c5d080d1019e03ec12e8e2f0cd9042e3a7810b11c61d620e2c003077616e470280410156272c28985151436145ca55874f019e07ec01241439ae2108a064c1c515c502ae055800303be312c3fb95b906325104185874f137e050c064946d03ce07145b488431136389a0f3c0ab0006077c3fb81e72b71077e00187f70156077ca2081f3863619420efc2f32ca1032605580030fee03240f995b903be58420f9c003019202ac3fb81e7862a5842064c00303ce0324adc41e7800602ac3fb865103bf0c3c18d874f24865102064c0030fee02ac18a80af892a02ba055c003015656e403587f7038e03240a19233274903260ef8bf08157000c12e80ab1c5a050c29e80c882871fdc37c852503bd03267f59299045e50dc88340ab800602ac3a7825d064a))))) (q (q (q (ReplayFast.packedGroup 6 0x24b4602415782ae15dc2c185891bf10c160e393ea85f7093c30f42f7837e3aba176c0dd035a093448942eb87220cba07fc0ff00610ba6046803085cf1aec36185d685cb049c3d885230c61077e06e8ec2828703744e84031806241fc11e8f9c8063077c0188f2702860a060018a8483bf00c47938143000641f4105820120c64104173805b0082020a0a1c2e50062022c79340319f3a43640188143086e22320a1c03302860674066907d07f600c42f8820d03be41d400290732a96119c83d887d05920ffc26b907883bf00cc2318a82828741f41fd80310be208340a190d903be41cc002811720e9050e22a8281028605820efc0dd13fe56140ef876108fa1b1a018d07d041a178483883f5019a28b422880312082436402794b120e5052e0a5826285cf0654172c03321b10b86001840103290b667ce82a31fc10b36a9f9541207d045606e8114858f0e1426e414d8b7e11040a68a32857b010c23842bb8006558a03fc5ff00fd0abe0878db885572b3414ec10515d10a6eb24872c81270e6c04987c2852f177ca07425980b65774001933e8427013412c86fb04250a4e0128391091d09661fe88ca84274c0c103862082ef1484690403b8076139c0584175842605dc0ba9000842729dc8ec41a7839e06220b7ce3f09be13648ed415f8006020a0a6c449088902c62f480b0821b0fac0278c1282174bc4aec95a681df0fc444840d18d66439c46b409980fa011404c800913e902661be81d104ba0e4c00c809901a22354321814c81a3003400e8e2d0d2501f604c8011008a0e4c12e81d106fa034473b800901de3384069966f035a02ec9bd82592d0a3824236864329722444522878500f903be00483931cee034412e80992cde004402281d106fa0c9418f88ff01a606b40d980bb1c1230741e1846f052e166c46e853e81cb2c445d840d181a202641be825d03a20024069939f01764decb428e9f05664fda068c045072609743b59533143e02662838045808a026432840c187f6584204cc0090066074406980991cca017c5f7409981ca03bc06880990036011406089450b521d3a077c03304ba0aea068c3e500664e7c97a809900360114a36835b01a234fa072c04509190266022801101ca0264067829d02190266a7581d101a6026402f94e326fe10e43f1810a81cb0044019839304ba0df40608293021a033c05e8bef00be2774b1682c6808b0e4c0e8800301a602f402280ef01820a4cad7840b011a03942ca8e6507a903be0e88003273e00cc12e837d01dd0116001801b03a24e7c0198019072609741be80ef01820114191815f0b8a399497a80eb0556189c51e821301e243620afc00301a602f4040815f0e2214e422c81a72a3a25220afc053081e2524b3f845881df53ac73b8d8317dd0116060832b0006493c0e880d3017a558c120803300320e4c12e837d02be119c022840b0d262dac5a582d901de08fc1d6415f8656000c06982410066057c00180d3017a10442078fcf076a2dac25287ea82bf00cc2df832b00064e7c00c816f17de2dac02f840b0b7210c40af84170be905be019800310c20cac00d939f07ae10dc00c80c719c2057cb18840b1b522dac14d8a3d09d217b43b98b8e82bf006421885f107fe105c58a8ee72da503060198019072609740e8837d064a0c7c15782cd053a06442df800901a64e7c05680bb138605bc15e85f1018223fc488815f0c4505be00488610ac24ea4a3687f7288258440df87f907f60de4092845d02de3ef2166c31f08ce0af40048467006609740e8837d01a64e7c4e182cd0fc62fbcb0842cd817a538c2518877058f108473242bd855e00cc1c9825d03a20df4001824104be102c069924f16d602f45f7887909fe13e41d642bb96d62fba157c011053b0c7c019825d03a20df4004829c8557000c14ed39f13862fba14dc64113a227fc2f787fe852f12240198fce8527047cb27426b9a1a021469f421395da2ba45738aeb159a084c135810520990016027800483e7175c3aa84590edd007e00f81f28377172c0dd427b838e18ba13ac795180109b6373952684bf000c20842578c8649e209cc5810271017e02f965c848b000c8554241800638aa118c28f13e1089e2e38e46844b073c5334219aa222db20fbc1d303ed07ee2f9873c83eb14d434641f3802a1e320ddc5d3096505562f7893c82871d9c83d4139839214b416341158b42089a087c49116ad0426248847f17f903462438d3a8137099c019c033000618ec0a1810f0066055404d802500061c844d7409b8066000c31d87bf297e055404d81cd289e00941618113157e0164044409b8066055400194bf004a38b450880d1058604541e040338c761efc0848437021e055406381bb051e00cc2f8865708220fb4855813911f20e94b108bc8806706ec31d87bf0212043c0aa81d52b0a25ac0f98bd300661d7c3b289c102720cb2019d58502aa0c040fa809b291e0424ac28155060207d404f85db021e2f4c0f98a71013628040dd801d051e15344fd8a39175600ca0fac10f02aa56140848bd303e606eca1b83c104ba0f4c19641f3821e012a0ddcb9504ba06ec0878327009506ee0f994bf0c764dec0dd963f03a209743f741bb821207540f98657139e558c13094bf0c760754127824b101a0bc419787b3137a1ce41e0801d037507ce087863b2b0a) (ReplayFast.packedGroup 6 0x1e2c4098e790c060d54131807d075f000c7b9438d8e2e1adc3d992b50e1e1afc35e801906ea0c9c03c8847070b026443e43759dc604dc3fd9291102657cc03c86ff05e10d561c0841a860b018c0fc42e580d21512169c3c306590b4628b87211ae10a6e5f48b5b1b4d051e0a396d284f70e0c10dd3ef04ea3aea0f7c76704ea2eb20b8c17107624ca427d855900f107a63ed912313f9079612181d98b6a007a02fc00900bd072ea58850682ff05fc46841af8cbe243c35f872e82ff09749cf834682df0f4c0d3405f839a1de406980bd01760bccb64825d1e6e017caa18e65028105b6680831505fa2cc2098c5ef095a1d840c9410f82de00c2062c4730401000600083ce811f090c00fc62707c6023c08780c502da20f446288431136076c1f98355017e0d9c24887af0006121c6dc81af1bbe2dbc713943f0b12480c28b85a7120e37646a488390dc204c41e58411076a009c10d801e821f0fcc0478355017e043a0b6c7af04f60e345c0410f890e09145fb40c5818a05b408783e303b6023c0e5848702fe076452b8dd717ee0b945b741d98f5e0e1419d89bf165a4d74421889b1bae2fdc5b78dd90a461bd20bfc4911b71031608781db07c60fcc00183850a721b8425f80c507c105ee0e6800311a105b60e683e307e6000c1c288d0821f043c0b685352b2905b61f1808f0e8e0e1432981cb255e20fc46688411176043c30d87af0e0e1c243bd86d10da619ec325864902da121c513416d8ffa23040ec86b2821f023c2438ddc811f329405f83e316fa0c541f9838503b605b40478ea3048a3bba047c3e303b60fcc652816d1bfa0da405f8b7d062a000c1c2810f1b8a09141f58eef0a721b8402581310796023c1908135a2b20ba2047c3f3000614e40258dfd194a02fc1228c050b120f8c1b48b7d062a4abc42187f3070a0c9c04793691d6635346fa8b350061023e1f980030a72012c1f18385064e0a3c5be8d1f024a329405f8245180a16243788369062a4abc41e88c510861fcc41d81c7148e076c079813d01fa03d40f48135011e05ec3bb8da502fe3e4c10d8d4c82f74abc41e88c5107e20943d882d305a207943dd87c51182207c343817b0bc652820f4c0030f3504d637080271ada20e424e84751be904c600185130812068c09a8131076a0904013416d817e2df418a8003070a07a468f816d048a07bc28b8e3700960d5c19341ef96fa049418a92af107e233441287e90f620c1414d915906ae37eca3486d72ca505b65be8125255e20fc44088430f6202fc0e383751d4637bc065829b275a376c23c819f048a05b460241e996fa0c54957883f1102000c0f486e30dda37ec6f7853f088507a6001838503d2145c71b80c5097d07a65be8315255e210c44d87b1017e032c6ed810f1b8a091460286f51bea07a400381d914ad07a62b78737283202fc1228c050006558c957883f11021fa441d8b7d070a26f46fd83af1bde07bc1fa83b5084a11c49cf80330cae07a4721887287eb009c258880483df07bc28c43af838e0dd409383af1d6a05b43e643f387e6368c2418dda87e71254b0f40c58d6e1af440986bf00961c3c1a78327018a1ce40f88592867f267419f43eb9c6e3bba1f4c36d00610f96192965087c729ec12e83e1994a0d562438ca0840354dc027877c8217042c2834005a33200148c740958402022c202819527e239040128095063e0e4c1c8850710ea098c12683e1085e18ac03c8a3700ea140c1aa43e18926080601280950006267a04ac025012a000c04c41f39f2e08047d240dd81ba07ca149c0dd0525051606e814487bf037431b40df81ba037a1eec0dd0b41064e06e819283db03740f643db81ba257a1ecc0dd0941039606e80e487a703745f1414781ba051a1e6c0dd1225008606e8020878f03745c343c581ba1c521e1c0dd13650efe06e8d82877b03744cc43bb81ba263218ec0dd06390ec606e8a48875b037458d43a381ba2c821d0c0dd157d08c606e8230873703745a041fb81ba07ea1cbc0dd138d0e3e06e879287130374219435781ba0d5a1c1c0dd13fd0e0606e8e9e86fb037473e437981ba3a921bbc0dd1dbd0d8e06e8d8686b303744e4435581ba24aa1a9c0dd136d0d3e06e897a869703744b7434781ba270a19fc0dd1239018e06e8062867b03744b4402381ba008a19dc0dd0a11000606e800085bf037423e427581ba0e8a12ac0dd084106e606e8412836303741f9418981ba0f0a0b8c0dd037103de06e81b081ab03740b840c581ba035205bc0dd016d01e606e807880eb037403a409581ba00941c8833b012a031412a8188818b03740128391067603dc9f880c5031301d40c48323078d062606e8e41011600941c8833d0655025606e8095004a0e4419d818907264fc40458405032a053c72082df04ea26c403c8251085e01d473882db0b4a24aa16fc08b080a0b7c0ca850685bf037401283910676123c1c9809527e2022c2028195029e390419f8075028e0b7c630833d8a7224aa16fc0dd032a254c1c9832b05be0cf42178078867f0934a73433d81ba152c72489c70a5e0cf49fb886a867b3924297875d0d910cee0458405032a4fc42498a3708da1914283433784a61a2204ac025066e02542774337804a0c942a280dd007e10140018293032a242c0a7431781ba26d20fbc6ff03ed0c466fa8dfd1afa)) (q (ReplayFast.packedGroup 6 0x29fc040808d048602c400f403b8ece1d9401b86550032195c4ac89a0806f00ec3b3803705a245aa01dc03703da124a01bc03b006600dc479403b909a00dc7f0803b0be2552c477403b8ece00dc7f98fef01460bd43a38fe301363fa401d8681099e09fc24985dd00060234789828f01a1026e24985990aae00dc7f080332c7e1a5cb2082a680773fcc7f08fe31fd20ab4340803a806f1d943b38037267615143b38765006e4cec04d8493121e02a4121801f014a000c9cf80b1022e07ac01040b1972e4192054c09b006e124c001964304aa13ec27f939f1286045c20540a580661d7c56b8767011a0df4376872e81371d9c3b280372676026c4d28003014a28ecad7840b2c8613fc12a40a5934a000c2e6409b8ece0b9201bc0372d9214fc04d876711ce2c4c05293e3035d02963b2876706fe23da01bc7670a7e2c4c47382f50eca1d1c01b837f011a09fc37880a502e60422052c2fb111a2ed2051c7650ece269201bc53f0ece239c17a87650e8e0a3c2d695af02e2028c8b991691576458c34080370161028e3b287670a7e239c2d681710466029408480a301522ac45598a6b024e2eea119d5af0ece00ccb1f81090152426c119943d2202133c88242fba2e61ad48b142f587ae0bd41db916b14b60fdc8bf42f5aa460f5c3b38ec5076e355cb528a4a840f081c4fe40ed81da4c720a3c28f028e138207dcc81188603ec60b42ed9d520cba0cdc2a503350716018962103890bae0ab85be85af0e0c32d829d8ec201e2143c03327e2552213fcf9b0472418a062c3fb01890676354819c84cb5adc580831918b9088629f804a840f2c4c3ed4121840e0bcc0728b1304ca5b24090826700be0882132c2650cae195410380e505e6006474942658b2a081c07287b305e61da2103c2f32d92081c13289fd0b2a5b2400c906901f2002c43f948f04cd03e69ee80f90601099617996c900e5084e3ae876300f1002e00580150ba220d2103c2f32d9222f20fdc1bf06263c220f6c0030095032e06585b283b719c4339824303b6239c4ce85ef27dd075e17287b7134906e613f89288353081c109405780ae01641d64193977e2b8417f8bd881e303c4566829d15ed061e791823b1e29045635e86b7102626f2084c10917d503ae1598691030e0e4412e80eb06464f7c0c381150132000c46f8410822b064c0c3839104ba03ac16b85bb022a141a0c9c045030d03ae15986911c1a03ac19583810229061e159832f05661a4435e870f0f66075c0c382d504c2069c05f81a904b61ce4a79863e830f0a24075801d077905760f6804a8263036c95b411f849a088a08dc691023616ec361811f051600741148506823f213408f880f27c6046c36185bb01ca0bac16b937b0255047e0ad80e5109a153c500411b81ca29f442640dd8ece1d843ad85ef01f201e49d1819101ba1a44aea81a727ae4bdc13240dd81ca03e43b3819124c2057406e811b0261037600c85ef0eb61d843b3868f0a8a4c4c255930b01b9046e072875b0ec203e403c815d0ece06442f781cd12d6047c197811b1281047e08f8394826304c4131415d8ece49643ad876101f201e42f7824504c6069c347869102632b143ad876101f201e42f782fb28661d9c92c926101ca069c12986bb1d8204c40e7832b072904c61948b1f15162d8c50340f9826203e4249413181f21d9c92c81910d161e4400c89cf0046203ca19813125e222d2098c0e50ece06442f780190caa286429f89cf01f205743c88761026207ec15b96c9095104c63b3846a81f31d9c92c8191032607340c780f90caa0914b538a9108d503e63b381910066064ca4f926102ba1e4400c85ef0eb603940a4865d030e03e40dc8131105258620dcc1b90a1d07a643982d304c1064e34580190ece2fe4562947f0dd24f9c0c8415d81ca00640ae85ef0caa28643f5415d8d1600642f7876701ca552c0ae860728fe175c0c89393030e064c0dcc3cb0919064e0a68dcc830f49645cf81910032354c9fb415d8ece0bd428b80e5080e35c2072c0e500321d6c3b386b70d7a1afc3d9874702d605741a78079032606a4b6489a90dbe2424363947f27c60a1c5fc8e8505ea061c0dc82ed03d10bd69bf819085db246c1d3955b1cce130c116912a83d346d4116911e8373116c2068d310e920bd40dc84d5098246c20dccd110ae634720c3d2a308b634c48e491b3238616348a6415d81ca1d9c35b86bd0d7e069c13181cd274630d4a478b27030e05740219630834f090c0ed8812830f003476e4185849e524a072c6b70d7a1afc3d98019030a1ce49f181870326204c43a8263122a07340724187830a50cc35f93e30e72061c407891510ea26f20c3c1850d6e056c39c80190d7a069c7048187069e204c1324187830a056c0d393e300321af4b4a8741108906160c28355109906161aa86bf0d6e5b240c28ef9162207341c781e90d0906160c280190d7a1afc48a863f0a0d0616aea86bf0dc24f743718185030e537c0dc81b305da141a1bac32703e221ca1aac3550e2e12221aac0190d7a1afc1aa83750eba1d541c683af004a0c9c0f889f500910ebe39a81cf289e141a1c6c3750e6a0d5413081cf11da0eec283437586aa006435b86bd069e204c13087b311da33d4024826329260ebc04c43558e2e1c3c3d992b500321adc35e86bf1dc60dd4193926d071a) (q (ReplayFast.packedGroup 6 0x4ad4a4f81cb28c104c689a89568213006427840d7810a089a067c3990319022e1e6807481070adc18e405b87a6382202bc1d50789011e0d183c6807b00f41338025008d00f601e80cf080a016a01ec03d011659442a2803d807a000c02b893900d1015e01e840500ae020c16184e100063904084882d094e239c06b8397070e08145404109807a000c03440838006042202bc003007e020c02b82591c82230c112817c8213167c034403d8bde09eca54803d019f009402d80030329016e04c808a807b00f40a5805b011600cc067813b04b5016e00180da807b0cdc08481310ec21d6c07b803d04ea016a0a4c6db0cbe399463e413182120cdc2f794a9026211ac0eb4109866e1d9c36d838303dd00f600193f12a920964a54819507ae06440a481db0212079c01e820b01cd00f60c894a9104200f40c586ae83b70cdca5485ef08d618e46cd82d68317064444293b6829352a421b8149087504c631c865a81b70204133405b8eb6016c3b083530262036c3b385ef011609743cc82d30315075e00c85ef29da19841ec951283731ed403e964e8363093c114873500f106be2c385be80a301441bb4187830e08f411c8f6e83530a8c1508030834b1ecc484807882eb11ac23680370b3505ce04680e5297105c638687130369023e0478260828f0f4429c83d4828b15c42c18c0b090e2fea073cfbd045a08e47e940df91aa092c1308259041e0b6c16e82d507260e441ee80df2d0901660208ce302e20154170840680ab002443e404182e605d49a280e72c1e0164200840507ae010402a8259268a0f5c0a290011fc23fdc7fc8fb10bc213cc940955e828b0f5c0a285a323b105166718035028a168c8b64145a68a1c040a2839f2c5622a414782910f7a2e248a384f32291051686b81451d56438c1488147218501568b591bd23a63ff48e1803504b2015486d417580b2039c0018507150a4a14671417381ce01640b981910062000c08c8c2102ea082c54241738062039c2028059008222ac0018685091204fc536405981ce10140b98a1b18c21004001804101063904149802509de016402d8031025e06bc0d28393115600c44e281a900922e8c4c986770462541415441af82b6064414288ab035201247518ba3132619dc15441a5834a06a64b88a84834b01240d486aa82e705cc47f817301ce100420280030082069400a801700b2016c14987eb0a1e2ae425e80ed0ab6230c35580310353136416441a5808202c20b9c0e7080a01040b9897100b602c20b9c28101cf039c0454171812a338a01ed4a91fea40047f0820b00320fbc0b881730de200f421b844d07b63ffa01ec03d20023f8410593b7052e0b642ff82591f6105c67fa83ef007a400c1dc8677119205c42834173a9523fd480083ef1fc2082c0b985ef1fea00c416c87ed09c64ccc91194c482e717bca548ff5007e50c47ed8291276e11347ff8057016105c62fb85ff1f62092c9d3416987fa06a20afc3fd0c41051e02188fa828b0a9437e8eaa8163057c044408181a2020432b84928103051403193090346034400c81a504c6217c32a880d01621ed4040875b141e051c3c881a70d1e1aec17c916b0a7e14542018bd11509051e3da9309034a098c42f865501021d6c00c8a0f0346203401b81a12d92096c53f822127e20f04986880f0a7e45ac5ed81b881030064040414581a221f209dc1db0a8902c606880630f6a4c240d181a50a2e098c61b80b10bde1c8403440b18a2e006442f8655028a01a43ad80b114fe1faa058c517034e1fac3478a8c810f173c2e0865c80c7034404380630caa124a043c08704c5018e249826304a6092c0e987b50cae03dc2eb875501aa0c5c00a801702760e443b693530162018a09dc7b504c6094c07b80370ed903de07b802281a30114b1f40878c0a182412a87b501b61e94054825d29d6034409d9297010e58c209dc069127212fca06819481a31ed430286090152036ca75825d04a2182c43e840b00d20ed449c912f07222a2c0d881468163163c2ca816881531d6c14e40a58162029406881950be21b6c73293ef0cb6393409d840f004a0e4c05484ee82770d2c29f40d1814a02c40ca80d1008617c40b080192b0a25540978068816302940ca80430be2058400c83ff016232f409d86e12b0a1b6c4aa8510827701a4068c2b7095902c6052819507fe17c4ac286db1cca196c98996091dee098a054ca1b1299029600180450cbe029423586db1cca273412f840b28fe52bc0bd82610486007c52689110971029600c800302c2197c2f8939f008a00cc0bd841705d5028e00e813b0515026e4b38495178500ee24c8db4806f00dc3b3803b0136075c61b409b8cae195401b80190eca1d9c040c95900d100ee13380378eca1d9c01089a50ece1c8401b80210caa123201bc021006e195c2464037806e58fc00c80812c7e00dc3b3803a8103260445e402183da58fc01b80190ece008432a86571d2614fc1d182068043000c01b812100321d942cc94eb010217c408b81eb273e228401083de8103243c019875f15ae00dc0908517000658fc3b3856f0816020429f8b130e5e02344f393310b6600c2040c0372c7e1d9c27f803b86fa081a01bc0190eca1d9c01b86550cae256401d806900761d9c3b280370caa006432b89590b2a119c3af800304be102c29f83c90746) (ReplayFast.packedGroup 6 0x2bf4296805526da2e9202acafd00aa04844cd8c9480ab021c07c85810b0631cc64a80551749021e19c8afc80ab2bf409081cd0b2a49640dc80d30322316403580f31cbe598a028c7e307ae0152017c00503290086991804a80271edc99d4005804200bc00980030c8e012c28b80051c9a17c4028856f08ca021c2c88743019609744f7820f06c1032e2b7804b0a2e2f9406840878efe05d414c817a80a300840028e4d0be2000c009804b010e3aec4e6802f172e032c01080051c9a17c400980871d76191c3a180032b42000c0258b970a2e014412e8be51222034662f80cf890e03ea028c26113de090c107801f12220cc2002c0030026012c04380050be201440678003273e2e5c2b440cf80a2000c01780050be2102c009804b0042021c75d89cd0db64f94065c46b2086090407781cd04c215340f24051800600bc00285f10816004c0258021010e3aec732803308ca0aec9cf853f172e13fc2b6859b039a05ec12e83bf00a1001600180130096021c01089cd1cca196c31c80050196000c9cf8b971141032e001802f000a102c010865b0c72004c02580871d763994019846b05764e7c29f859b079613fc0bd825d256e01460b782ef05f22f94353909a800b008432d86390006004c02580871d762734732802f08ce0ed41ff810f00064e7c025853f162e00141048f3702ae073418240058006012c29f8b17273e0aec21b83d700a21a9c17c8004810f008400980030096021c2f78170810f000c009804b0a2e00844e6802f010e119c087965102f6055c104892f06c1021e001840b0026239c025853900665944996887280a3016cb1b40218042006402887b3005e195432b801312123a4c19f8383073a0982028c0132ca1008602880d1004101460a1802e8043004c0018021009500b61da811f26d5008600980210a7e00bc32a8657003200b404380cb00a20ffc1e485d70eaa22f4136808d0b6a0c32065c0190a7e00bc0098003172e032c1da929d2a2a0b0458f4087810e00b400c8013004214fc01786550cae00cc94e8b7b019601441ff83c90dfe05442eb801f050609b41218a88819700bc0018b97021e57ca043c02d002600bc0018033010e2e5c34b94c3076a545416089e71769021e00980210a7e00b489a8019006601441ff8151003e090ca65887280a300bc32a8657057627a2016c013004214fc01786550cae006450c84eb000600cc1c187610152079c04686cb0d1e1a4497289e7253a00c458f916d22de3d548b490ff005a133406c801f0486085446d80cf22c900be0178013000600cc32f94eb121e021c01080dd273e112c0d740478a721c82022c1d104ba0efa017c0130006012c73b865f002600bcb1f8021121e000c01982c30412083c9bf814b0486007c526814d01da011c02d402f8cbe004c487803311ee1e1c27093e30119004e022811700a2000c01980cb0cae1954009876508ce102c9cf81f704c24bd44398243000e007c4f3808d038a00c4b1081030555004e02881170066098412180130e6e007c0a285be802701440099135000600cc43982610196195432b8019022e0694176832d005e07c42eb826d2a2a0ed45cb825e819701440f681db0066004c08b81eb0196000c0f780530cba18e4102937f033508164df802e83df01440ed80330026045c0f580cb137e00bc02880330026045c0ed81eb019626fc0f6853f0a2e53ac00182f326fe153446182b12a8a152c95b8243003e2e5c2b28a4d0b0e2a520f6c05103b600cc009811703d6032c4df80070eca07a2065c2f3065e1ecc7698e910a2e02342b78ad713ce032c01841eb80a21d7c39b8117006606ba0edd4eb003201440198327065a001c0ed87550be2000c205926d10e5076e0288007121e004c00180331d220d2c56b805308222ecc429402f926a00ba0a1c0032b4501460288117808a05ea028c1170b36014432f89cd00060bcc019810f0822145c022956713de076c073820d10c1045e02880330b7d043e2f8811708ce043a028c65f139a000c2b7815700a2102c2f88117021f4e7c20b405182ae000c009856f014a39940198911008a559c4f7962104c224d40338243028e043c00f401382861d6c3b38761000600cc028840f05be004c3cc834f03d9004e00c865500260b9c022832e80a3050c00c80eb0eb61d842f7871703d6014432a802303ce1a3c197832b0a7e097467441eb8e2e050c3b3875b0ec2000c01981eb0f3207b606881e883d71c5c00c80eb0eb61d842f7865503ce0cacab189e283cf001c53f853e828717bc00c81431cca1b6c1ac86c483b7387c2ec40e381c650e20aac5ef02aa196a0ecc0e11621075e18382f683ab10dc32f8452837b101c01e840a81df007400681d100061a4a059d0131e4a40f47f98fc1016603ba0a6c5872ace15fc15340f784c2090c003887301ee58d433681d881f315bc21b81bd0b0a07543da81cf01f21a940eb93d7031e05641c481db029a0f0422341dba7264dfc3b841d78ade06440de41d58afe023c13341bd886e14c20ddcb6911124e720d1c2f32c7d00167f980051ec505de2909459269a05da0cdc46b082212320c6c19b1419062e11d95d682e705cc9fb40f78ec203da0bec63b0379047e37281ba812f025c08f40478366011a09dc2b7011a545c06e87170a7e58bc72780e102360cac09b82f10f6a)))) (q (q (ReplayFast.packedGroup 6 0x17bc10d401582060672006c015001a02c2001c2c900060aba00fc08d138a09fa001c02d0006007c04c963e803f000c01681a3000600b40a18c05003e2414677808d138a0fa200fc02d007237d40018143180a006c1eb874716fa007c6fd8e37271e224c0db806d1bde376c016801b000a000c00f9389048e499454c8d4d0422078468f93532a6603ac5bd406da71e225c46688810fd21ea40a9857703920dec0938177274a024475a8527251e07ec03680b910b1000e0168003013259440168099010e2df46fd854522d601ae18d801a800737f40358cef16fa07240168003000a00e46fa8575011e37ec71b8d211126221c04982bb273e05ba049cdf51bfa30142cd93ab2739023e016806b07ca33ba035c7a316fa00b4147836f00d600e46fa87290aea006c24f8e9d1bf604d4016801b003e09146ed866f01260c8c0ec8d1f0e9637ba035c02d16fa021c04c808f180a024c6fd854500d5024ea6c802c811f2df41658e9d0035021e5be85331b4500b601681cd0ace023a016c08f16fa35f40e38c05005a37f410f88431136024c713402d9afa30141b3808f003e1cdc2c79419286a20ec0db8ddb2712120c6a68da3005a021a049cb7d1d4614cc0168da2811f35f45be80191bea023c6028367012615dca1a933110863a8c71b85330fe6368c139835719dd024e6fa8c0502a635f41b3801f16fa071c1bd8dfd0622087c0dd857d014e210c41d93c30fe606dc11b9359048e03d40498123016a067a047cdf51afa0734047809525e6353204ad349003d023e6be8b7d0ade16546fe8369266214cc0bd8da2810f007c121808704ae2762043cd7d0ade16442c789371d464cc201cc02d16fa3a8c00d80390b22163c6028dfd1bb602946778e9d059500e60e8801b16fa07240168ea3048237bc093801f0486095c4ec8d4d1bb6007c1bd8b7d01724e2440c8039180a017c40a402d9bb6023c0028019010e15bc016809b1809021e00d8ddb010e16442c78c051bfa0254052cb7d003e23c46a680852bb2347c134812506062a640f182ce812b37f46028b7d19de02340684087800a00640168ddb014a35f40548019005a376c05280cb1afa30145be9375012a224c6fe8eef105e021a065cd7d16fa30140df801f017219bc00280030032145c71b87b10dc202a41ab8dfd06d6037406582bd043103766be813f027a0e2c7ae883b064206dc00d8a991a3d032e6be8f2d003607fc12440a98f6230145be801f19de02344e28183061642cca2a883b046e57a2052c019005a30146ed80050137026c6fe801f048636a44788d4c81371cdc96c402d800a0734122889d0c5a09040d980bd08e200b46a988e307660ffc4f440959afa007c1218b7d00320d5c6fd8319012a36a46a640959afa1ec40e08351071620ec0db8ddb05924e2400f408785e635f418c89851bf64a74b588269170a3532041c3150035018e012804a805f1bec0af4025805e0094131402f81360094054802f09262a1423382c9010616fc0438bef00c60294216819108ed021e054802f004a124c2338a85010616fc04380630055021e01280a9005e0b242498467150a020c2df80951f9e135c26c804101ce0e4404381190322496427780a5056e134c065408786da05e454583ab056e07ca041c02f0926119c1c883930be2006431d958526f605f4127822507360464043809505c20d8c0988abd01062de45ed4087810e09c40bc96208153009443e409b804a099a043c17d1e790096012809b0066001404c808710e609841ba860906fa3992012c09b0066001404c808710e6009405482550cbe119c992805101ce21841069610815300cc0028099010e21cc711809b04c202fc01287810f12252c16e81e9069e005c19386dd273e0d2414683ad0581026e0028099010e00cc43993250066001404c808710e603a41968261018e009406e80a9051e07c407989b90136151413740f385aa0064019956706860d149da89ab02c6197c2f8963081d302a414780dd0066001404c808710e60094063832124da03cc07b8e910696399440880e90ac627ba074c26f07ce03a428f87d50b12324207bc08701e600cc002809910e602a4190926d01ba0094378826104860064002801f01f217142fb8e6529d60cec39c80f717663f5a07bc2610486007c147803301ee4ca463c829f025a29349ea40f98efe1e2400c81f9067a230c2f882c113da16d2079c383069d02a601980050132021c439832705ba03cc05484ac81e700140198099010e21cc19382d50d62037404640ed93ce1ce426e40dd800a036604c8261017e00948554087800a02640128779000a02641308253004a021c5499620810f001404c80250066021c002961081a30dc407f40cba26a1d5c0c7408790c20fec073406b862645aa01dc03b1555015656a88e11599006e542801b174a021c64a805518b22bf406383730f46032cb28881d04ba54d429a8217183230ac44b88930fd22094466882f279a311c0428c3b0dae075cb5094691d360c1c38280fd00d6256c45640cb810e325400d8ba506e62bf41798199190d006e0438c9500aa316457e801b2ca2593c40e825d039214d473b80cb188e1cac1ae88d3190d032e3bf878127ae4954a2385910066122429f85452be602ac15d89768037015462c80990006004400d408780aa06e462c4055990e) (q (ReplayFast.packedGroup 6 0x2841cf847b005e1bc412191e10be650c4044404f809a4c0c02080591ede033410680350bc201343e887bd009e0ffc8e0810d296a1bc46a1404f8a0e001c9cf95631ede033410683d7006a103c0ae807d296202841cf8415010d013602c850700823dbc066820d07ae00d403b804d009e0284a5891c0808b015c022804300062d74296916b2a72016c02e801f00ce01c46db40678086015c5ae805b00ba007c5f380030f46066499c835f024a09aa02ec0450f6e010c14c405b80ae010c0018b5d0a5a45ac0228d5d00d226542c08be71b6e1ecc07289a480af2d7402b8b5d008a010c3db805b1b6e017466986bf032d016e5ae800300b62f9c0808583039204e444a87f123de34fc0338cd3010a3434181801a80cf2d7402ec30f0035016e022804329b22d7402bc0831ab901166da8b5d00d6010c5ae8e331a8d010e0228db716ba010c01282f30006016c19286bf00ad016e5ae81c9000614b40228db7008600941798db50a8a1ea41c28d5d00d24abc4ca851b0ade15c441f8be71b561dc46d8845d158a3434258805c808b2d7402182f3000614b40e48eff0b02225c27e87e901320c9418f8aa91b6a006c686806f2d41010e0218b5d1c2a0e146ae804519a5010e6698b5d00860e146ae804580b601146db405b804a0bcc00180578ee215bc034404580060d94a21404396ba010c1c28d5c8087334c0218be7008a00941a683651a7e36dca1980eb0235011600180250a5a5782021ccd306da000c669810502d60ba2013c025121a001e00480070016009c0028f370ca1009e005800700120a3c01381870d0a015c02182b9058617cc90880452c7e594429b4043851e001c005802700ae1a1400481870a0e558c9cf805b0086484402281d104ba56c404540578012061c2f3805707e208ec11c901080af00240c380c72bf60282024cf610cee3d7a013c00b000e00249cf95630032141c3428203003601140e8825d2ca2034c05c808b03120f747988495017a09f401380ab076a026a022c009009622bc0049563066630e2005c045004a141c00481870016001cab1939f00b60274463807d00360cb413083411cee093c033846d08de0ecc1da856f00e6012428b87190e2e0ffc2ec810913e64cc2024c0250a0e0024ab1939f00b6122402486e121d659e410c8057012101ce37883d7051e00649d0821d0bae17dc3a64067804a00240c385072ac64e7c02d801925e2569caec8b3506761d0c159892f06960b34870803102d21222022c0250012061c005809d118e0302005c025000e0024ab1939f00b60b1418f80d70012031c5d5809d030e0fecb10801b0682438473f8086800f001c00580250395002e00583a90012012c2a280050a0d002e00480070c16019c0a3804a800f00249cf80b7000e01ec0058005008a01ca03dc1d104ba0d1a039c8bd0d0901160049563273e016c05b800b000a001cb2889510d0a193c04a8373041e30e2005c0b70012558c9cf805b0015001e05b80092ac64e7c02d8007001751b4005837306ce0324b1f95b880170024107895d2c21001e00283d7016e01140049563273e016c063828f0816103c052827705c602d415a924f000e1bc4b28895113de01445e7820f00623aac03d8f66800f0024ab1939f00b602d40528ee704f20014004939f003214dcb1f800704261cdc00586850ad601cc21383b5004d02e604582770311011602280b7804a02e2022c0cb0b720024ab1939f00b6011405b40cb800a02e61d48506816f2a5c32840b592660b0a059cc39169e05b418181fc8163033c00d40958326121c04a8bd515b2266c5fb40a989fe1d12052d29d224614fa04dc5290f56233a043c80b19f10166002809280a3014402091b720021144043809d004a45bc0d4809b276e039c14380588137014402080a4810f021c04e40518136062c8ee80932c0e46dc012820f22de4004117845122324edc02881a88137026c04e40a5807a151a04dc03301cd021e01280e700a2037c67140518066024c8db900108a2021c143809b276e0f5c6188050813700fc01980930c7645bc00c828f05220a948a891df0252203c2f78149158e048461340878066024c8db84511eda581c51693b721be0a3c043405580aa28ac08e40959aee346c17f8b76812721f4047802b8be2197c2339585005616fa048d4c3058102262f9808d02e62454712822a80d314b427e40658062122409e818680c3276c3e5833504021ab202ed4f70566280a008c3a51e6d00065518065039a23440328aa304ba2dac02e81ad0366018405d816f00020014034823f002101a61ff8aa32d923cdc2f380690a7e1b243538b7b242a02cc17c91831ec628b486940698f6e59fc0a3964d0e3900060d681cd01320004a7196c92c9a004c2a2406584ce01740328aa3185a098a032c02504ce0174131824d0a0d01760e780b71546034c00c80650f6e1ed41c9808900ea04ac1d0815900ba2f2c6a9405da8721b240ea809100ba01a436d878707f1024623888e90d09019655181cf01a602dc04892432872024c012832300ca0e840a74093a9b2024614c81cf0032009409d80890f1e01d41d081590a8a14fc1ff83cb08a611c46a98cdf05990226280853e80bb0f5c4f2854507ae012c01f808900ba0142047c005004a036a043c9152a9101b6200804a80730014034402d8706) (ReplayFast.packedGroup 6 0xb400a400d804a008c007802d0a7e24e4006801f2486166c47380611186153400c8b512c61006600f87b706f2009a007c00f005e009400bc7210071003e011802f1cca003400f8061004a17bc36280312486166c007806d08d5003e0158406801b009400f808100020094006806b00650036006800f1cca518c0de803d265a009a007c6db02c217c47268ebc801b005c030858f0db6003400793130976009400c802d0095006601282bf0001005e026800d80c2163c7328467001a005ca31806a802f018c006c0610b1e164436d800d260e39942338465004a14fc29e802d11ce24e42b681a102ca0f040de8bc5003e30941ca4015804a0b0a007c06108ca4ebc2c78e65004a003c00e801700b200642f787890002208c4bc400d8e86059c98380650ad1000601780230db6546c0278e650002003401b80510092015c00a94df028e06f201bc0230db6546c01c4023804a017a006c023004a1c84006804f0a560632011c02500de023c256400d801a008c1449505050a009403086db003e00dc2d74023804a0134025400d80e2007c0308025009600340118b7b00e617142e585bd00860ed4a314073811e01cc8d6942a80e71cec01c4023804a012c0268061066e46b4039828b0046185401c4023804a00dc01185ae80e71b6c3da80d480e30094037c04b00d7009401e805a80d312bc00d40678f6e06d2032c06108ca3802030c48d011e197a000c001012500ae000802a8077000401d405f8002036a010c0010041017600082e480b7000461b401980323bb202cc0191705015e0008a6c80ab006414a4051800210b2027c001151501360008e4080930004164404380322b1a020c001150900d6000928480630064a3f402f800221f2014c0190cc5007e000826680370004131401180022a92005c001153500260008a9c800f000456440059596000600080050015000600581cd00020094004824121564e7c05f800700220cbc704802901c22e2429f87eb2d0a22fa008c00b039a09040008011064605ea008c0010016001c00490ab017e4e7c0e68327068e08fc03e400b8002006c0218025000e002c03e804100221374028802f200619dc00f400b8036002c02180070062137400480488063001c00085f304ba0e4c0ef401b8016010c0188001000e545a005c0010016006a018c0090099006e01880090002006c1978099003203bc03e825d047d00c6004800100360cbc0e880d3017a026400c80ef04ba0094aa185068037006c0288009006a023410680f10061006e0218009273e006c26e800103a209741918346803700240008043004a006c3e384dd0646231a00dc6f10012000401280350036014400f86771412013c03e8a40809f478487085dd00fd010600d84950081013620883ed0021012601a820d00a1010e003804300920004012850680930024ab18001012e061406981d104c20e9419382ed0f121dfc39982f1014606c2021c009273e00040128739008654cc49f8a00808700249cf800101d64c32008c0010022010a020c2c715c9007e4e282e88037002401a83fb00a10046000809905e61fdcadc81c70f5e4d74421889b090e00145f0801111fa4d2cb0f4011891a14ec00880c9000a000404c95b90fee006c6cb8ab71b25006e5f0800105e6163c19d8d93011a184c4ca40118fee04e4b0f400581b20006008801b092a584402080110012012c000800500361eb4243939f2ac6145c06381d104ba01d405685b11582305c02483ff0c4e007c9a580a71126261c030404980220024ab1939f03a239dc03a80bb017a0974002804b081611b4238842f015219f4b37856f00f21ed41a480b080830044004804b0002006c24385170b6231449b68626806714f4025401f802225cc00d80010b6200240258517090e1eb42c1934b112a1fc40c0814b1205000600481cd01a607340088009009606b40d980bf017639dc057961111a200140a1816f19c2007c000840b01c600cc3ef82230b9100ce92a8298803f39dc0579611028600240e688d1017e29842a7856f01610046004804b00220734019801f01a62dec0d98c02803f004402f81cd0012007c0d680bf017a02ec1df954311a25b24083401f803e0042019c011039a00240bf804e803f073400480d2802300440048d41009e074c008801f2ca200cc371804109ba03b476281150295010600489bf169a27ba019c0410165007e008801f000e0be200fc011009e074c019801f03a2002412e8b6b000e48dc3fb95970816183c1da9461162e12c434940338012012cb1f89fd117a01541ad8c0904ee077200fc91f1b0a01544b681f504c9004600880330012157a008c01f0092083402680112216012410691ab001208d2008c0092ca2004200fc009009e007c1d48140809f002479b404980120122026c04d000a1a12026c0091281010618a82fd061205b201ac861006a061c0198092806b218400c8f652c0e01047b78025006a18ec1078f55276e0a9414881a91ee23d4440785ef02521a440aa954b034e265a020c647030d00d62288f14805f08f402c80411ede033410680350a0e01343e887bd005e0ffc8e080c5296a471c275810b098e027c3228461086a12ec39f402f80820164af0840f1ede01343e988010c220a3c3ec88b10fa249d402780cd041a0f5c531850700823dbc10680652962))) (q (ReplayFast.packedGroup 3 0x5e01180150002009400b85ef2d5600e200bc1b3035656144ef865a802b003c0128021001a008c0008025002a59e475d82c2802b003400a850500e2008c012801f002e1b6c2f780670d8900560118071001a003c0008025025e143c75d806327720b0a007c023004a003c0ad8a8f0bde005401c805d00b5005600a8000801f006c01186db0002003c00f924329ca006401c806a8033009402e804a801f0034000802f00c2008c0078e6500324fbc02a801d03221b6c088811326521a64061401d8046003429c802d00b900662f7800d004a011c01c4015a486007a007d5850be2585a006c00100461b6c011800f001a) (q (ReplayFast.packedGroup 2 0x1ac0058023005a2c3428b800f004a51bc24a8497000600149b686a10012004c003400b801e517c011804515ba0dcc007829b002a00b428b800d004a191c24c81c32662456c008800b0d42004c01d401580e2008c0068015026e06cc0008025002e00a400c95850cb601a40254019804a17bc029803f0585) (ReplayFast.packedGroup 1 0x41000204cc01a85070003000400e8014800300540118001004a00b400185f12a4a0b0a001c015001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37320 : (runProg 6 (evenMask 217) (s37320,get4 s37320 0) p37320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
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
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h103 h104 h106 h112 h116 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R (R (R Z6989 u70 70) u94 94) u116 116),(R u1 Z3 1)⟩,⟨(R u18 Z974 18),(R Z4542 u120 120),Z7758,(R u18 Z974 18)⟩,⟨Z1848,(R Z5171 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2610 49),(R Z5860 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z180,Z3719,(R Z7127 u94 94),Z180⟩,⟨Z1273,(R Z4770 u84 84),Z1273,Z1273⟩,⟨(R u40 Z2033 40),(R (R Z5291 u84 84) u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z472,(R Z4038 u120 120),Z7424,Z472⟩,⟨Z1401,(R (R Z4936 u76 76) u84 84),Z1401,Z1401⟩,⟨Z2224,(R Z5605 u120 120),Z2224,Z2224⟩,⟨Z3091,(R Z6680 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z696,(R Z4232 u84 84),Z7650,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5041 u76 76) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2360 48),(R Z5737 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3249 127),(R Z6853 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,(R Z7012 u70 70),(R u65 Z30 65)⟩,⟨Z1069,(R Z4612 u120 120),Z7793,Z1069⟩,⟨Z1894,(R Z5224 u84 84),Z1894,Z1894⟩,⟨Z2668,Z6000,Z2668,Z2668⟩⟩,⟨⟨(R Z244 u70 70),Z3765,Z7159,(R Z244 u70 70)⟩,⟨(R u18 Z1299 18),Z4859,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2086,(R (R Z5481 u103 103) u106 106),Z2086,Z2086⟩,⟨Z2977,Z6444,Z2977,Z2977⟩⟩,⟨⟨Z512,(R (R Z4096 u76 76) u106 106),(R Z7450 u116 116),Z512⟩,⟨Z1424,(R Z4978 u76 76),Z1424,Z1424⟩,⟨(R u48 Z2248 48),(R Z5640 u120 120),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3121 u116 116),(R (R Z6728 u70 70) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4344 u106 106),(R Z7679 u116 116),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5066 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6895 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R Z7057 u94 94),(R u65 Z65 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4654 u106 106),Z7839,(R (R u22 Z1100 22) u24 24)⟩,⟨Z1929,(R Z5247 u84 84),Z1929,Z1929⟩,⟨(R u113 Z2743 113),(R Z6080 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,Z7305,(R u79 Z340 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4883 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2137,Z5533,Z2137,Z2137⟩,⟨Z3006,(R Z6512 u94 94),Z3006,Z3006⟩⟩,⟨⟨Z585,Z4142,(R Z7575 u116 116),Z585⟩,⟨Z1493,(R Z5001 u76 76),Z1493,Z1493⟩,⟨(R (R Z2292 u76 76) u106 106),Z5671,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),Z6777,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4412 u120 120),(R Z7703 u94 94),(R u15 Z761 15)⟩,⟨Z1783,Z5127,Z1783,Z1783⟩,⟨(R u113 Z2529 113),(R Z5796 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z6931 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,Z7106,(R u65 Z127 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R Z4728 u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨Z1955,(R (R Z5269 u84 84) u103 103),Z1955,Z1955⟩,⟨(R Z2804 u86 86),Z6168,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7351 u94 94),(R u65 Z437 65)⟩,⟨Z1381,(R (R Z4918 u76 76) u120 120),Z1381,Z1381⟩,⟨Z2153,(R (R Z5559 u103 103) u106 106),Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z6584,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4194 u84 84),(R Z7631 u116 116),(R u79 Z657 79)⟩,⟨(R u22 Z1511 22),(R Z5020 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2339,Z5716,Z2339,Z2339⟩,⟨Z3214,Z6827,Z3214,Z3214⟩⟩,⟨⟨Z917,Z4468,(R Z7732 u94 94),Z917⟩,⟨(R u40 Z1823 40),(R Z5149 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5825 u103 103) u120 120),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3417,(R (R Z6971 u70 70) u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3498,(R Z6995 u70 70),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z984 18),(R Z4558 u103 103),Z7762,(R u18 Z984 18)⟩,⟨(R Z1866 u104 104),(R Z5177 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2635 113),Z5902,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,Z7133,(R (R Z191 u76 76) u84 84)⟩,⟨Z1285,(R Z4778 u84 84),Z1285,Z1285⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z5296 u84 84) u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2932 49),Z6312,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z481,(R (R Z4054 u76 76) u84 84),Z7430,Z481⟩,⟨Z1405,(R Z4960 u76 76),Z1405,Z1405⟩,⟨Z2231,(R Z5609 u103 103),Z2231,Z2231⟩,⟨Z3096,Z6700,Z3096,Z3096⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4244 u84 84) u120 120),Z7656,(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1628 u24 24),(R Z5050 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 Z2364 48),Z5752,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3253 127),Z6873,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R (R Z7024 u70 70) u116 116),Z35⟩,⟨(R Z1074 u86 86),(R (R Z4624 u103 103) u106 106),Z7807,(R Z1074 u86 86)⟩,⟨Z1907,(R (R Z5228 u84 84) u106 106),Z1907,Z1907⟩,⟨Z2700,Z6024,Z2700,Z2700⟩⟩,⟨⟨(R u22 Z267 22),Z3793,Z7163,(R u22 Z267 22)⟩,⟨(R u18 Z1305 18),(R Z4865 u120 120),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2104,(R Z5506 u120 120),Z2104,Z2104⟩,⟨Z2984,Z6456,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4110 u76 76) u120 120),Z7459,(R u15 Z524 15)⟩,⟨(R Z1443 u76 76),(R Z4982 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u48 Z2253 48),Z5653,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3127 63),Z6738,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4360 u120 120),Z7684,(R u79 Z746 79)⟩,⟨Z1733,(R Z5072 u84 84),Z1733,Z1733⟩,⟨(R u48 (R u40 Z2472 40) 48),Z5774,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6900 u70 70),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z7065 u116 116),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),(R (R Z4664 u106 106) u120 120),(R Z7846 u116 116),(R Z1154 u24 24)⟩,⟨Z1933,(R Z5256 u84 84),Z1933,Z1933⟩,⟨(R u22 Z2757 22),(R Z6096 u70 70),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z354,Z3854,Z7335,Z354⟩,⟨Z1344,(R Z4901 u120 120),Z1344,Z1344⟩,⟨Z2141,Z5540,Z2141,Z2141⟩,⟨(R Z3014 u106 106),(R Z6528 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z589,(R Z4158 u103 103),(R Z7580 u94 94),Z589⟩,⟨(R Z1497 u94 94),(R (R Z5005 u76 76) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2301,(R (R Z5680 u103 103) u106 106),Z2301,Z2301⟩,⟨Z3183,Z6783,Z3183,Z3183⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4424,(R Z7718 u94 94),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1799,(R Z5131 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2533 113),(R Z5801 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6937 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z7112,Z139⟩,⟨Z1235,(R Z4740 u76 76),Z1235,Z1235⟩,⟨(R Z1971 u104 104),(R Z5275 u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2814 63),Z6245,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7361,(R u65 Z447 65)⟩,⟨Z1388,(R (R Z4923 u76 76) u84 84),Z1388,Z1388⟩,⟨Z2157,(R Z5565 u103 103),Z2157,Z2157⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,(R Z4202 u84 84),(R Z7637 u94 94),Z669⟩,⟨(R u22 Z1515 22),(R Z5024 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2344,(R Z5722 u120 120),Z2344,Z2344⟩,⟨Z3224,(R Z6834 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z934,(R Z4482 u103 103),(R Z7738 u116 116),Z934⟩,⟨Z1827,Z5156,Z1827,Z1827⟩,⟨(R u49 Z2549 49),(R (R Z5836 u103 103) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z6976 u70 70),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R Z6999 u70 70),(R u65 Z22 65)⟩,⟨Z1023,(R Z4578 u120 120),(R Z7766 u116 116),Z1023⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5191 u120 120),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2655,Z5930,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z200 1),Z3756,Z7139,(R u1 Z200 1)⟩,⟨(R u18 Z1290 18),(R Z4819 u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5306 u84 84),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2947 113),Z6404,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z491,(R Z4072 u76 76),(R Z7434 u94 94),Z491⟩,⟨Z1409,(R Z4968 u76 76),Z1409,Z1409⟩,⟨Z2238,(R Z5618 u106 106),Z2238,Z2238⟩,⟨Z3107,(R Z6716 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4252 u84 84),Z7662,(R (R Z722 u70 70) u94 94)⟩,⟨(R u88 Z1649 88),(R Z5058 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2383,Z5760,Z2383,Z2383⟩,⟨(R u127 Z3257 127),Z6880,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7029 u70 70),(R u1 Z39 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z4638 u103 103) u120 120),Z7811,(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z1920 u103 103),(R Z5236 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2717 49),(R Z6044 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7167 u116 116),(R u15 Z308 15)⟩,⟨Z1317,Z4870,Z1317,Z1317⟩,⟨Z2122,(R Z5514 u106 106),Z2122,Z2122⟩,⟨Z2989,Z6474,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z551 79),(R Z4122 u84 84),Z7485,(R u79 Z551 79)⟩,⟨Z1447,(R (R Z4988 u76 76) u120 120),Z1447,Z1447⟩,⟨(R u48 Z2259 48),Z5658,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3140 63),Z6746,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4372,(R Z7691 u94 94),(R u79 Z750 79)⟩,⟨Z1737,Z5104,Z1737,Z1737⟩,⟨(R u49 Z2515 49),(R Z5780 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6921 u70 70) u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R Z7071 u94 94),(R u1 Z101 1)⟩,⟨(R u88 Z1161 88),Z4676,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1937 40),(R (R Z5260 u84 84) u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u22 Z2773 22),Z6124,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u88 Z396 88),Z3863,Z7341,(R u88 Z396 88)⟩,⟨Z1364,(R Z4907 u76 76),Z1364,Z1364⟩,⟨Z2145,(R Z5544 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3019 63),Z6548,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R (R Z7585 u94 94) u116 116),(R u15 Z621 15)⟩,⟨Z1503,(R Z5010 u76 76),Z1503,Z1503⟩,⟨Z2312,(R Z5705 u120 120),Z2312,Z2312⟩,⟨Z3198,(R Z6807 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z792 79),(R Z4444 u106 106),(R Z7723 u94 94),(R u79 Z792 79)⟩,⟨(R Z1814 u103 103),Z5138,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2537 113),Z5810,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z6942 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3697,(R Z7118 u94 94),Z159⟩,⟨Z1248,(R Z4745 u76 76),Z1248,Z1248⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5280 u84 84),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u127 Z2847 127),Z6256,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,(R Z3943 u103 103),Z7390,Z455⟩,⟨Z1393,(R (R Z4927 u76 76) u84 84),Z1393,Z1393⟩,⟨Z2204,(R Z5571 u106 106),Z2204,Z2204⟩,⟨Z3071,Z6624,Z3071,Z3071⟩⟩,⟨⟨Z686,(R Z4210 u84 84),(R Z7641 u94 94),Z686⟩,⟨Z1519,(R (R Z5030 u76 76) u103 103),Z1519,Z1519⟩,⟨(R u48 Z2349 48),(R Z5727 u103 103),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3228 u94 94),(R Z6838 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z961,Z4496,Z7744,Z961⟩,⟨(R u40 Z1831 40),(R Z5162 u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2573 113),(R Z5841 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z6980 u70 70),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R (R Z7006 u70 70) u116 116),(R u65 Z26 65)⟩,⟨(R u22 Z1032 22),(R Z4592 u103 103),Z7775,(R u22 Z1032 22)⟩,⟨Z1885,(R (R Z5219 u84 84) u120 120),Z1885,Z1885⟩,⟨Z2664,Z5968,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z7146,(R u65 Z233 65)⟩,⟨Z1294,Z4836,Z1294,Z1294⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5422,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2956 113),Z6420,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4084 u76 76),(R (R Z7441 u94 94) u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1413,(R (R Z4972 u76 76) u106 106),Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R Z5630 u103 103),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3116,(R Z6722 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z731 15),Z4322,Z7666,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5062 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5765 u103 103) u120 120),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R Z6886 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3613,(R Z7033 u70 70),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4646 u103 103),(R Z7834 u116 116),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u40 Z1925 40),(R (R Z5240 u84 84) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2732 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3827,(R Z7171 u116 116),(R u15 Z320 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4878 u103 103),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2131 u106 106),(R Z5525 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2995,(R Z6494 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R Z562 u76 76),Z4134,Z7568,(R Z562 u76 76)⟩,⟨Z1471,(R (R Z4995 u76 76) u106 106),Z1471,Z1471⟩,⟨Z2276,Z5663,Z2276,Z2276⟩,⟨(R u127 Z3154 127),(R Z6768 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4392 u103 103),(R Z7695 u94 94),(R u79 Z755 79)⟩,⟨(R Z1760 u106 106),Z5114,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2525 113),(R (R Z5789 u103 103) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6927 u70 70),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z7098,(R u65 Z116 65)⟩,⟨Z1171,(R Z4700 u120 120),Z1171,Z1171⟩,⟨Z1941,(R (R Z5265 u84 84) u120 120),Z1941,Z1941⟩,⟨(R Z2800 u120 120),Z6140,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R Z7347 u94 94),(R u1 Z415 1)⟩,⟨Z1371,(R (R Z4913 u76 76) u103 103),Z1371,Z1371⟩,⟨Z2149,Z5553,Z2149,Z2149⟩,⟨(R u63 Z3030 63),Z6564,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4180 u120 120),Z7604,(R u79 Z646 79)⟩,⟨Z1507,(R (R Z5014 u76 76) u106 106),Z1507,Z1507⟩,⟨Z2327,(R Z5709 u103 103),Z2327,Z2327⟩,⟨Z3203,Z6820,Z3203,Z3203⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z4458 u120 120),(R (R Z7727 u94 94) u116 116),(R u22 (R u18 Z875 18) 22)⟩,⟨(R u40 Z1819 40),(R Z5145 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2541,(R (R Z5818 u103 103) u106 106),Z2541,Z2541⟩,⟨Z3359,(R Z6959 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z165,Z3710,(R Z7123 u94 94),Z165⟩,⟨Z1264,(R Z4760 u103 103),Z1264,Z1264⟩,⟨(R u40 Z1984 40),(R (R (R Z5285 u84 84) u103 103) u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u40 Z2876 40),Z6276,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z465,Z4000,(R Z7396 u116 116),Z465⟩,⟨Z1397,(R (R Z4931 u76 76) u84 84),Z1397,Z1397⟩,⟨Z2217,(R Z5584 u120 120),Z2217,Z2217⟩,⟨Z3082,Z6660,Z3082,Z3082⟩⟩,⟨⟨Z691,(R (R Z4224 u84 84) u103 103),Z7646,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5036 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2354,(R Z5732 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3238 63),Z6844,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4512,Z7754,(R Z967 u84 84)⟩,⟨(R u40 Z1836 40),(R Z5166 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2595 49),(R Z5846 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R (R Z6984 u70 70) u94 94),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R (R Z6990 u70 70) u94 94),(R u1 Z8 1)⟩,⟨Z978,(R Z4544 u120 120),Z7759,Z978⟩,⟨Z1853,(R Z5173 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2632 113),(R Z5872 u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3722,Z7128,(R (R Z188 u76 76) u84 84)⟩,⟨Z1274,(R Z4775 u84 84),Z1274,Z1274⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z5292 u84 84) u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2921 49),Z6302,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z475,Z4048,Z7425,Z475⟩,⟨Z1402,(R Z4952 u76 76),Z1402,Z1402⟩,⟨Z2225,Z5606,Z2225,Z2225⟩,⟨Z3092,Z6684,Z3092,Z3092⟩⟩,⟨⟨Z697,(R Z4234 u84 84),Z7651,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5044 u76 76) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2361 48),(R Z5744 u120 120),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3250 127),Z6855,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7014 u70 70),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),Z4620,(R Z7795 u116 116),(R Z1070 u86 86)⟩,⟨Z1896,(R Z5225 u84 84),Z1896,Z1896⟩,⟨Z2670,Z6008,Z2670,Z2670⟩⟩,⟨⟨(R u22 Z261 22),Z3767,(R Z7160 u116 116),(R u22 Z261 22)⟩,⟨(R u18 Z1302 18),(R Z4860 u103 103),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2093,(R Z5489 u106 106),Z2093,Z2093⟩,⟨Z2978,Z6448,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z517 15),(R Z4098 u76 76),Z7451,(R u15 Z517 15)⟩,⟨Z1427,(R Z4979 u76 76),Z1427,Z1427⟩,⟨(R u48 Z2249 48),(R Z5650 u120 120),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3122 u116 116),(R Z6729 u70 70),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z743 79),Z4348,Z7680,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5068 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z5771 u106 106) u120 120),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6896 u70 70),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z7058,(R u65 Z70 65)⟩,⟨Z1129,(R Z4656 u106 106),(R Z7841 u116 116),Z1129⟩,⟨Z1930,(R (R Z5250 u84 84) u103 103),Z1930,Z1930⟩,⟨(R u113 Z2744 113),(R Z6084 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3843,(R Z7321 u94 94),(R u79 Z343 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4884 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2138,(R Z5534 u103 103),Z2138,Z2138⟩,⟨Z3009,(R Z6516 u94 94),Z3009,Z3009⟩⟩,⟨⟨Z586,Z4144,Z7577,Z586⟩,⟨(R Z1494 u94 94),(R Z5002 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5672 u103 103),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3166 127),Z6778,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4418,(R Z7707 u94 94),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1786,Z5128,Z1786,Z1786⟩,⟨(R u113 Z2530 113),(R Z5797 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z6934 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R Z7107 u94 94),(R u65 Z128 65)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R Z4734 u76 76) u84 84),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z1956,(R (R Z5270 u84 84) u106 106),Z1956,Z1956⟩,⟨(R (R Z2805 u86 86) u120 120),Z6234,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7352 u94 94),(R u65 Z440 65)⟩,⟨Z1382,(R Z4919 u76 76),Z1382,Z1382⟩,⟨Z2154,(R Z5561 u103 103),Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z6588,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4196 u84 84),(R Z7633 u94 94),(R u79 Z658 79)⟩,⟨Z1512,(R (R Z5021 u76 76) u103 103),Z1512,Z1512⟩,⟨Z2340,(R Z5717 u103 103),Z2340,Z2340⟩,⟨Z3215,Z6828,Z3215,Z3215⟩⟩,⟨⟨Z922,Z4470,Z7735,Z922⟩,⟨(R u40 Z1824 40),(R Z5150 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2546 49),(R (R Z5829 u103 103) u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R Z6972 u70 70),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z6996 u70 70),(R u65 Z19 65)⟩,⟨(R u18 Z985 18),(R Z4560 u103 103),(R Z7763 u116 116),(R u18 Z985 18)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5184 u120 120),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z5914,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,(R Z7134 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1286,(R (R Z4781 u84 84) u120 120),Z1286,Z1286⟩,⟨(R u40 Z2040 40),(R (R Z5297 u84 84) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2940 113),Z6332,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z483,(R (R Z4056 u76 76) u84 84),(R Z7431 u116 116),Z483⟩,⟨Z1406,(R (R Z4963 u76 76) u120 120),Z1406,Z1406⟩,⟨Z2235,Z5611,Z2235,Z2235⟩,⟨Z3097,Z6712,Z3097,Z3097⟩⟩,⟨⟨(R Z719 u70 70),(R Z4246 u84 84),(R Z7657 u116 116),(R Z719 u70 70)⟩,⟨Z1629,(R (R Z5054 u76 76) u120 120),Z1629,Z1629⟩,⟨Z2367,(R Z5753 u103 103),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6875 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R Z7026 u70 70),(R u1 Z36 1)⟩,⟨Z1075,(R Z4628 u103 103),Z7808,Z1075⟩,⟨Z1917,(R (R Z5232 u84 84) u120 120),Z1917,Z1917⟩,⟨(R u49 Z2706 49),Z6028,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z269,Z3794,(R Z7164 u116 116),Z269⟩,⟨(R u18 Z1306 18),Z4866,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2107,Z5510,Z2107,Z2107⟩,⟨Z2986,Z6460,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4112 u76 76) u120 120),Z7475,(R u15 Z525 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z4983 u76 76) u103 103),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u48 Z2254 48),Z5654,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3128 63),Z6742,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4362,(R Z7685 u116 116),(R u79 Z747 79)⟩,⟨Z1734,Z5092,Z1734,Z1734⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5776 u120 120),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3271 63),(R Z6917 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,Z7067,(R u1 Z90 1)⟩,⟨(R u88 Z1156 88),(R Z4666 u106 106),(R Z7847 u116 116),(R u88 Z1156 88)⟩,⟨Z1934,(R Z5257 u84 84),Z1934,Z1934⟩,⟨(R u22 Z2766 22),(R Z6100 u70 70),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z364,Z3858,Z7338,Z364⟩,⟨Z1355,(R Z4902 u120 120),Z1355,Z1355⟩,⟨Z2142,Z5541,Z2142,Z2142⟩,⟨(R Z3015 u106 106),(R Z6532 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z590,(R Z4160 u103 103),(R Z7582 u94 94),Z590⟩,⟨Z1499,(R Z5006 u76 76),Z1499,Z1499⟩,⟨Z2302,(R Z5685 u103 103),Z2302,Z2302⟩,⟨Z3189,Z6784,Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4428,(R Z7719 u94 94),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1800,(R Z5135 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2534 113),(R Z5804 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z6938 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z7114,Z141⟩,⟨Z1236,(R Z4742 u76 76),Z1236,Z1236⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5276 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2815 63),Z6248,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7387,(R u65 Z449 65)⟩,⟨Z1389,(R (R Z4924 u76 76) u84 84),Z1389,Z1389⟩,⟨Z2189,(R Z5566 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6608,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R Z4204 u84 84),(R Z7638 u94 94),Z671⟩,⟨Z1516,(R (R Z5026 u76 76) u120 120),Z1516,Z1516⟩,⟨Z2345,Z5723,Z2345,Z2345⟩,⟨(R Z3225 u94 94),(R Z6835 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z940 u17 17),(R Z4484 u103 103),Z7740,(R Z940 u17 17)⟩,⟨Z1828,(R Z5157 u103 103),Z1828,Z1828⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5837 u103 103),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3437,(R Z6977 u70 70),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7000 u70 70),(R u65 Z23 65)⟩,⟨(R u22 Z1025 22),(R Z4580 u120 120),(R Z7767 u116 116),(R u22 Z1025 22)⟩,⟨Z1871,Z5192,Z1871,Z1871⟩,⟨Z2656,Z5950,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z201 1),Z3758,Z7141,(R u1 Z201 1)⟩,⟨Z1291,Z4820,Z1291,Z1291⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z5310 u84 84) u120 120),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2952 113),(R Z6408 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z502,(R Z4074 u76 76),(R Z7435 u94 94),Z502⟩,⟨Z1410,(R Z4969 u76 76),Z1410,Z1410⟩,⟨Z2240,(R (R Z5625 u103 103) u106 106),Z2240,Z2240⟩,⟨Z3109,(R Z6719 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4314,Z7663,(R (R Z723 u70 70) u94 94)⟩,⟨(R u88 Z1650 88),(R Z5059 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2384,(R (R Z5761 u103 103) u106 106),Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z6881 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R Z7030 u70 70),(R u1 Z40 1)⟩,⟨(R u22 Z1084 22),(R (R Z4640 u103 103) u120 120),Z7813,(R u22 Z1084 22)⟩,⟨Z1922,(R Z5237 u84 84),Z1922,Z1922⟩,⟨(R u49 Z2719 49),(R Z6052 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3816,Z7168,(R u15 Z315 15)⟩,⟨Z1318,(R Z4873 u120 120),Z1318,Z1318⟩,⟨Z2125,Z5515,Z2125,Z2125⟩,⟨Z2990,Z6476,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z555 79),(R Z4124 u84 84),(R Z7486 u116 116),(R u79 Z555 79)⟩,⟨Z1452,(R Z4989 u76 76),Z1452,Z1452⟩,⟨(R u48 Z2260 48),(R Z5660 u120 120),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3151 127),Z6747,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4374,(R Z7692 u94 94),(R u79 Z751 79)⟩,⟨Z1750,(R Z5108 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2516 49),Z5782,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),(R Z6922 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,Z7081,(R u1 Z103 1)⟩,⟨(R u88 Z1162 88),(R Z4684 u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1938 40),(R (R Z5261 u84 84) u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2774,(R Z6128 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3864,Z7342,(R (R Z401 u70 70) u104 104)⟩,⟨Z1366,(R Z4909 u76 76),Z1366,Z1366⟩,⟨Z2146,(R Z5548 u120 120),Z2146,Z2146⟩,⟨(R u63 Z3023 63),Z6552,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4170,(R Z7586 u94 94),(R u15 Z622 15)⟩,⟨Z1504,(R Z5011 u76 76),Z1504,Z1504⟩,⟨(R Z2318 u47 47),(R Z5706 u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3199,Z6817,Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4448,(R (R Z7724 u94 94) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,Z5139,Z1815,Z1815⟩,⟨(R u113 Z2538 113),(R Z5814 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R (R Z6943 u70 70) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3699,(R Z7119 u94 94),Z161⟩,⟨(R Z1259 u17 17),(R (R Z4748 u76 76) u120 120),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u40 Z1978 40),(R (R Z5282 u84 84) u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2850 127),Z6260,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,(R Z3976 u76 76),(R Z7392 u116 116),Z459⟩,⟨Z1394,(R (R Z4928 u76 76) u84 84),Z1394,Z1394⟩,⟨(R Z2210 u47 47),(R Z5574 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3073,Z6625,Z3073,Z3073⟩⟩,⟨⟨Z688,(R Z4212 u84 84),(R Z7642 u94 94),Z688⟩,⟨(R u22 Z1520 22),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u48 Z2350 48),(R (R Z5729 u103 103) u120 120),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3229 u94 94),Z6839,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4502 u120 120),(R Z7745 u116 116),(R Z964 u84 84)⟩,⟨Z1832,Z5163,Z1832,Z1832⟩,⟨(R u113 Z2575 113),(R Z5842 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z6981 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R Z7007 u70 70),(R u65 Z27 65)⟩,⟨Z1063,(R Z4596 u106 106),Z7786,Z1063⟩,⟨Z1887,(R Z5220 u84 84),Z1887,Z1887⟩,⟨Z2665,(R Z5988 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3762,Z7147,(R u65 Z237 65)⟩,⟨(R u18 Z1296 18),Z4849,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u40 Z2053 40),(R Z5424 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2958 113),Z6428,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4086 u76 76),(R Z7442 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1414,(R Z4973 u76 76),Z1414,Z1414⟩,⟨Z2245,(R Z5631 u103 103),Z2245,Z2245⟩,⟨(R Z3118 u116 116),(R Z6723 u70 70),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z732 15),Z4324,Z7674,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5063 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5766 u103 103),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z6889 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R Z7034 u70 70) u116 116),(R u1 Z44 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4648 u103 103),Z7835,(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u40 Z1926 40),(R (R Z5244 u84 84) u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2733 113),(R Z6064 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,Z7295,(R u79 Z328 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4880 u103 103) u120 120),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2133 u106 106),(R Z5529 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2998,(R Z6496 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z579,Z4136,Z7570,Z579⟩,⟨Z1490,(R Z4996 u76 76),Z1490,Z1490⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5664 u103 103),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3162 127),Z6774,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4400,(R Z7696 u94 94),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),Z5117,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2526 113),(R Z5791 u103 103),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z6928 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7101,(R u65 Z117 65)⟩,⟨Z1181,Z4708,Z1181,Z1181⟩,⟨Z1942,(R Z5266 u84 84),Z1942,Z1942⟩,⟨(R (R Z2801 u86 86) u120 120),Z6148,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R Z7348 u94 94),(R u1 Z424 1)⟩,⟨Z1375,(R (R Z4914 u76 76) u106 106),Z1375,Z1375⟩,⟨Z2150,Z5554,Z2150,Z2150⟩,⟨(R u63 Z3037 63),Z6568,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4182,Z7622,(R u79 Z647 79)⟩,⟨(R u22 Z1508 22),(R Z5015 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2328,(R Z5710 u106 106),Z2328,Z2328⟩,⟨Z3208,Z6824,Z3208,Z3208⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z4460 u120 120),(R Z7729 u94 94),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1820,Z5146,Z1820,Z1820⟩,⟨(R u49 Z2542 49),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R (R Z6960 u70 70) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z166,Z3713,(R Z7124 u94 94),Z166⟩,⟨Z1265,(R Z4761 u106 106),Z1265,Z1265⟩,⟨Z1989,(R (R Z5287 u84 84) u103 103),Z1989,Z1989⟩,⟨(R Z2881 u24 24),Z6280,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z469,Z4002,Z7411,Z469⟩,⟨Z1398,(R (R Z4932 u76 76) u84 84),Z1398,Z1398⟩,⟨Z2218,Z5599,Z2218,Z2218⟩,⟨Z3085,Z6668,Z3085,Z3085⟩⟩,⟨⟨Z693,(R (R Z4226 u84 84) u106 106),Z7647,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5037 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2355,(R Z5733 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R Z6845 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z969,(R Z4522 u103 103),Z7755,Z969⟩,⟨(R u40 Z1837 40),(R Z5167 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2596 49),(R (R Z5850 u106 106) u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R (R Z6986 u70 70) u94 94),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R (R Z6991 u70 70) u94 94),(R u1 Z9 1)⟩,⟨Z979,Z4548,(R Z7760 u116 116),Z979⟩,⟨Z1859,(R (R Z5175 u106 106) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2633 113),Z5882,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3729,Z7131,(R Z189 u76 76)⟩,⟨Z1282,(R (R Z4776 u84 84) u103 103),Z1282,Z1282⟩,⟨(R u40 Z2037 40),(R (R Z5293 u84 84) u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2927 49),(R Z6308 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z478,(R Z4050 u76 76),Z7428,Z478⟩,⟨Z1403,(R Z4953 u76 76),Z1403,Z1403⟩,⟨Z2229,Z5607,Z2229,Z2229⟩,⟨Z3094,Z6688,Z3094,Z3094⟩⟩,⟨⟨Z704,(R Z4236 u84 84),Z7654,Z704⟩,⟨Z1606,(R Z5045 u76 76),Z1606,Z1606⟩,⟨(R u48 Z2362 48),(R Z5750 u120 120),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3251 127),Z6869,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7022 u70 70),(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),(R (R Z4622 u103 103) u106 106),Z7803,(R Z1071 u86 86)⟩,⟨Z1905,(R Z5226 u84 84),Z1905,Z1905⟩,⟨Z2671,Z6012,Z2671,Z2671⟩⟩,⟨⟨(R u22 Z263 22),Z3771,Z7161,(R u22 Z263 22)⟩,⟨(R u18 Z1303 18),(R Z4861 u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2095,(R (R Z5491 u106 106) u120 120),Z2095,Z2095⟩,⟨Z2979,(R Z6450 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z518 15),(R Z4100 u76 76),Z7457,(R u15 Z518 15)⟩,⟨Z1433,(R Z4980 u76 76),Z1433,Z1433⟩,⟨Z2251,(R Z5651 u120 120),Z2251,Z2251⟩,⟨(R Z3123 u116 116),(R Z6730 u70 70),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z744 79),Z4352,Z7681,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5070 u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z5772 u106 106),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 Z3268 63),(R (R Z6898 u70 70) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3619,Z7062,(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1151 u24 24),(R (R Z4662 u106 106) u120 120),(R Z7843 u116 116),(R Z1151 u24 24)⟩,⟨Z1931,(R (R Z5251 u84 84) u106 106),Z1931,Z1931⟩,⟨(R u113 Z2745 113),(R Z6088 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3847,(R Z7332 u94 94),(R Z349 u103 103)⟩,⟨Z1341,(R (R Z4886 u106 106) u120 120),Z1341,Z1341⟩,⟨Z2139,(R Z5535 u106 106),Z2139,Z2139⟩,⟨(R Z3012 u106 106),(R Z6520 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z587,Z4146,(R Z7578 u94 94),Z587⟩,⟨(R Z1495 u94 94),(R Z5003 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5678,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3175,Z6781,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z763 15),Z4420,(R Z7708 u94 94),(R u15 Z763 15)⟩,⟨Z1788,Z5129,Z1788,Z1788⟩,⟨(R u113 Z2531 113),(R (R Z5799 u106 106) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R (R Z6935 u70 70) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,Z7108,(R u65 Z129 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4737 u76 76),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z1958,(R Z5271 u84 84),Z1958,Z1958⟩,⟨Z2806,Z6236,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7354,(R u65 Z441 65)⟩,⟨Z1383,(R Z4920 u76 76),Z1383,Z1383⟩,⟨Z2155,(R (R Z5563 u103 103) u120 120),Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z6596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4198 u84 84),(R Z7634 u94 94),(R u79 Z659 79)⟩,⟨Z1513,(R (R Z5022 u76 76) u106 106),Z1513,Z1513⟩,⟨Z2342,(R Z5718 u106 106),Z2342,Z2342⟩,⟨Z3217,(R Z6829 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z925,Z4478,Z7736,Z925⟩,⟨(R u40 Z1825 40),Z5151,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2547 49),(R Z5831 u103 103),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z6973 u70 70),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z6997 u70 70),(R u65 Z20 65)⟩,⟨(R u18 Z986 18),(R Z4564 u106 106),Z7764,(R u18 Z986 18)⟩,⟨(R Z1868 u116 116),Z5186,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2645 u116 116),Z5918,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3741,Z7135,(R (R Z193 u76 76) u84 84)⟩,⟨Z1287,Z4816,Z1287,Z1287⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5301 u84 84),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2943 113),Z6348,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z484,(R Z4062 u76 76),Z7432,Z484⟩,⟨Z1407,(R Z4966 u76 76),Z1407,Z1407⟩,⟨Z2236,(R Z5614 u120 120),Z2236,Z2236⟩,⟨Z3100,(R Z6713 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R Z720 u94 94),(R Z4248 u84 84),Z7658,(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z5055 u76 76) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2373,(R Z5758 u120 120),Z2373,Z2373⟩,⟨(R u127 Z3255 127),Z6876,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R Z7027 u70 70),(R u1 Z37 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4630 u103 103),(R Z7809 u116 116),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z1918 u103 103),(R Z5234 u84 84),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u49 Z2707 49),(R Z6032 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3797,Z7165,Z300⟩,⟨Z1307,(R Z4868 u103 103),Z1307,Z1307⟩,⟨Z2108,Z5511,Z2108,Z2108⟩,⟨Z2987,Z6464,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z531 15),(R Z4116 u76 76),Z7479,(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4984 u76 76) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2255 48),(R Z5655 u103 103),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3136 63),Z6744,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4366,(R Z7688 u94 94),(R u79 Z748 79)⟩,⟨Z1735,(R Z5095 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2509 49),Z5777,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6919 u70 70),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z7069,(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),(R Z4668 u106 106),(R Z7850 u116 116),(R u88 Z1158 88)⟩,⟨(R u40 Z1935 40),(R Z5258 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u22 Z2768 22),Z6108,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u40 Z366 40),Z3860,Z7339,(R u40 Z366 40)⟩,⟨Z1356,(R (R Z4904 u76 76) u84 84),Z1356,Z1356⟩,⟨Z2143,Z5542,Z2143,Z2143⟩,⟨(R Z3016 u106 106),Z6536,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z591,(R Z4162 u106 106),(R Z7583 u94 94),Z591⟩,⟨Z1501,(R Z5007 u76 76),Z1501,Z1501⟩,⟨Z2303,(R (R Z5690 u106 106) u120 120),Z2303,Z2303⟩,⟨Z3194,(R Z6790 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z786 79),Z4436,(R (R Z7720 u94 94) u116 116),(R u79 Z786 79)⟩,⟨(R Z1812 u103 103),Z5136,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2535 113),Z5805,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z6940 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z149,Z3690,Z7116,Z149⟩,⟨Z1238,(R (R Z4743 u76 76) u103 103),Z1238,Z1238⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5277 u84 84) u103 103),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u63 Z2820 63),(R Z6250 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7388,(R u65 Z450 65)⟩,⟨Z1390,(R (R Z4925 u76 76) u84 84),Z1390,Z1390⟩,⟨Z2191,(R Z5567 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6612,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z678,(R Z4206 u84 84),(R Z7639 u94 94),Z678⟩,⟨(R u22 Z1517 22),(R Z5027 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2347,Z5724,Z2347,Z2347⟩,⟨(R Z3226 u94 94),(R (R Z6836 u94 94) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z941 u17 17),(R Z4488 u106 106),Z7742,(R Z941 u17 17)⟩,⟨(R u40 Z1829 40),(R Z5158 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5838 u106 106),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3439,(R Z6978 u70 70),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7004 u70 70),(R u65 Z24 65)⟩,⟨(R u22 Z1026 22),Z4584,Z7768,(R u22 Z1026 22)⟩,⟨Z1874,(R Z5212 u84 84),Z1874,Z1874⟩,⟨Z2657,(R Z5956 u70 70),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z213 1),Z3759,Z7143,(R u1 Z213 1)⟩,⟨Z1292,(R Z4823 u120 120),Z1292,Z1292⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z5311 u84 84) u120 120),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2953 113),Z6412,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4076 u76 76),(R Z7439 u94 94),(R Z506 u76 76)⟩,⟨Z1411,(R Z4970 u76 76),Z1411,Z1411⟩,⟨Z2241,(R Z5627 u103 103),Z2241,Z2241⟩,⟨Z3110,(R (R Z6720 u70 70) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z726 15),Z4318,(R Z7664 u116 116),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),(R Z5060 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2394,(R Z5762 u103 103),Z2394,Z2394⟩,⟨(R u127 Z3259 127),(R Z6882 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3595,(R (R Z7031 u70 70) u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u22 Z1085 22),(R Z4642 u103 103),Z7814,(R u22 Z1085 22)⟩,⟨(R Z1923 u103 103),(R Z5238 u84 84),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2727 113),(R Z6054 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3823,Z7169,(R u15 Z317 15)⟩,⟨Z1324,(R (R Z4876 u103 103) u106 106),Z1324,Z1324⟩,⟨Z2128,Z5519,Z2128,Z2128⟩,⟨Z2991,Z6480,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z556 79),Z4130,(R Z7487 u116 116),(R u79 Z556 79)⟩,⟨Z1456,(R Z4990 u76 76),Z1456,Z1456⟩,⟨(R u48 Z2261 48),Z5661,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3152 127),Z6764,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4384,(R Z7693 u94 94),(R u79 Z753 79)⟩,⟨Z1751,Z5110,Z1751,Z1751⟩,⟨(R u49 Z2518 49),(R Z5786 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z6923 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7096 u94 94),(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),Z4692,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z1939 40),(R Z5262 u84 84),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2787,Z6132,Z2787,Z2787⟩⟩,⟨⟨Z406,Z3866,(R Z7343 u94 94),Z406⟩,⟨Z1369,(R Z4910 u76 76),Z1369,Z1369⟩,⟨Z2147,(R Z5551 u103 103),Z2147,Z2147⟩,⟨(R u63 Z3024 63),Z6556,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4172,(R Z7587 u94 94),(R u15 Z634 15)⟩,⟨(R u22 Z1505 22),(R Z5012 u76 76),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2319 u47 47),Z5707,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3200,(R Z6818 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4450,(R Z7725 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5140 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2539 113),Z5816,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3353,(R Z6944 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z163,Z3701,(R Z7120 u94 94),Z163⟩,⟨(R Z1260 u17 17),(R Z4749 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u40 Z1980 40),(R Z5283 u84 84),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6264,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z460,Z3980,Z7394,Z460⟩,⟨Z1395,(R (R (R Z4929 u76 76) u84 84) u103 103),Z1395,Z1395⟩,⟨(R Z2212 u47 47),(R Z5578 u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3079,Z6628,Z3079,Z3079⟩⟩,⟨⟨Z689,(R Z4216 u84 84),Z7643,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5034 u76 76) u103 103),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2351 48),(R Z5730 u103 103),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3233 63),Z6842,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4506,Z7746,(R Z965 u84 84)⟩,⟨Z1834,Z5164,Z1834,Z1834⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z5844 u106 106) u120 120),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3458,(R (R Z6982 u70 70) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,(R Z7010 u70 70),(R u65 Z28 65)⟩,⟨Z1064,Z4604,Z7787,Z1064⟩,⟨Z1891,(R Z5222 u84 84),Z1891,Z1891⟩,⟨Z2666,Z5992,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z238 65),Z3763,Z7151,(R u65 Z238 65)⟩,⟨(R u18 Z1297 18),(R Z4856 u120 120),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2083,Z5464,Z2083,Z2083⟩,⟨Z2961,Z6432,Z2961,Z2961⟩⟩,⟨⟨(R Z510 u106 106),(R Z4088 u76 76),(R Z7443 u94 94),(R Z510 u106 106)⟩,⟨Z1420,(R (R Z4976 u76 76) u120 120),Z1420,Z1420⟩,⟨Z2246,(R Z5633 u106 106),Z2246,Z2246⟩,⟨(R Z3119 u116 116),(R Z6726 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4340 u103 103),Z7677,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5064 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z5767 u103 103),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3264,(R (R Z6890 u70 70) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3615,(R (R Z7035 u70 70) u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4650 u106 106),Z7836,(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u40 Z1927 40),(R Z5245 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2738 113),(R Z6068 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R Z7296 u94 94),(R u79 Z331 79)⟩,⟨(R Z1337 u94 94),(R Z4881 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2134 u106 106),Z5531,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3002,(R Z6500 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z580,Z4138,Z7573,Z580⟩,⟨Z1491,(R (R Z4999 u76 76) u120 120),Z1491,Z1491⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5665 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3163 127),Z6775,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,Z4404,(R Z7700 u94 94),Z758⟩,⟨(R Z1763 u106 106),(R Z5120 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2527 113),(R (R Z5793 u103 103) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z6929 u70 70) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7102,(R u65 Z118 65)⟩,⟨(R u88 Z1216 88),(R Z4724 u120 120),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1943,(R Z5267 u84 84),Z1943,Z1943⟩,⟨(R (R Z2802 u86 86) u120 120),Z6152,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R Z7349 u94 94),(R u1 Z426 1)⟩,⟨Z1376,(R Z4915 u76 76),Z1376,Z1376⟩,⟨Z2151,(R Z5556 u120 120),Z2151,Z2151⟩,⟨(R u127 Z3045 127),Z6572,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4186,Z7626,(R u79 Z648 79)⟩,⟨(R u22 Z1509 22),(R (R Z5018 u76 76) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2329,(R Z5714 u120 120),Z2329,Z2329⟩,⟨Z3209,Z6825,Z3209,Z3209⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z4464,(R (R Z7730 u94 94) u116 116),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1821,Z5147,Z1821,Z1821⟩,⟨(R u49 Z2543 49),(R (R Z5821 u103 103) u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z6965 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z167,Z3716,(R (R Z7125 u94 94) u116 116),Z167⟩,⟨Z1267,Z4763,Z1267,Z1267⟩,⟨(R Z2003 u47 47),(R (R (R Z5289 u84 84) u103 103) u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2912,Z6286,Z2912,Z2912⟩⟩,⟨⟨Z470,(R Z4018 u103 103),(R Z7412 u94 94),Z470⟩,⟨Z1399,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1399,Z1399⟩,⟨Z2219,(R Z5600 u103 103),Z2219,Z2219⟩,⟨Z3086,Z6672,Z3086,Z3086⟩⟩,⟨⟨Z694,(R (R Z4228 u84 84) u106 106),Z7648,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2358,(R (R Z5735 u106 106) u120 120),Z2358,Z2358⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6847,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u18 Z972 18),(R Z4524 u103 103),(R Z7756 u116 116),(R u18 Z972 18)⟩,⟨Z1838,(R (R Z5169 u103 103) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2597 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R (R Z6987 u70 70) u94 94),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z6993 u70 70),(R u1 Z12 1)⟩,⟨Z980,Z4550,Z7761,Z980⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5176 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z5890,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,Z7132,(R Z190 u84 84)⟩,⟨Z1283,(R (R Z4777 u84 84) u106 106),Z1283,Z1283⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2930 49),Z6310,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z480,(R Z4052 u76 76),Z7429,Z480⟩,⟨Z1404,(R Z4954 u76 76),Z1404,Z1404⟩,⟨Z2230,Z5608,Z2230,Z2230⟩,⟨Z3095,Z6696,Z3095,Z3095⟩⟩,⟨⟨Z710,(R (R Z4242 u84 84) u120 120),Z7655,Z710⟩,⟨(R Z1627 u24 24),(R Z5046 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2363 48),(R Z5751 u120 120),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3252 127),Z6870,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R Z7023 u70 70),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R (R Z4623 u103 103) u106 106),Z7804,(R Z1072 u86 86)⟩,⟨Z1906,(R (R Z5227 u84 84) u103 103),Z1906,Z1906⟩,⟨Z2673,Z6016,Z2673,Z2673⟩⟩,⟨⟨(R u22 Z264 22),Z3773,Z7162,(R u22 Z264 22)⟩,⟨Z1304,Z4863,Z1304,Z1304⟩,⟨Z2096,(R Z5492 u106 106),Z2096,Z2096⟩,⟨Z2981,(R Z6452 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z519 15),(R Z4104 u76 76),(R Z7458 u116 116),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4981 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2252,Z5652,Z2252,Z2252⟩,⟨Z3124,(R Z6737 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z745 79),(R Z4358 u120 120),(R Z7682 u116 116),(R u79 Z745 79)⟩,⟨Z1712,(R Z5071 u84 84),Z1712,Z1712⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z5773 u106 106),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 Z3269 63),(R Z6899 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7064,Z88⟩,⟨(R Z1153 u24 24),(R (R Z4663 u106 106) u120 120),Z7845,(R Z1153 u24 24)⟩,⟨Z1932,(R (R Z5255 u84 84) u120 120),Z1932,Z1932⟩,⟨Z2753,(R (R Z6092 u70 70) u116 116),Z2753,Z2753⟩⟩,⟨⟨Z353,Z3848,Z7333,Z353⟩,⟨Z1343,(R Z4887 u106 106),Z1343,Z1343⟩,⟨Z2140,(R Z5539 u120 120),Z2140,Z2140⟩,⟨Z3013,(R (R Z6524 u94 94) u116 116),Z3013,Z3013⟩⟩,⟨⟨Z588,Z4152,(R Z7579 u94 94),Z588⟩,⟨(R Z1496 u94 94),(R (R Z5004 u76 76) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2300,Z5679,Z2300,Z2300⟩,⟨Z3177,(R Z6782 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z764 15),Z4422,(R Z7710 u94 94),(R u15 Z764 15)⟩,⟨Z1789,(R Z5130 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2532 113),(R Z5800 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z6936 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,Z7109,(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R Z4738 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨Z1967,(R (R Z5274 u84 84) u120 120),Z1967,Z1967⟩,⟨(R u63 Z2811 63),Z6244,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7356,(R u65 Z446 65)⟩,⟨Z1387,(R (R Z4922 u76 76) u84 84),Z1387,Z1387⟩,⟨Z2156,(R Z5564 u103 103),Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z6597,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4200 u84 84),(R Z7635 u94 94),(R u79 Z660 79)⟩,⟨(R u22 Z1514 22),(R Z5023 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2343,Z5720,Z2343,Z2343⟩,⟨Z3220,(R Z6830 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z926,Z4480,Z7737,Z926⟩,⟨Z1826,(R Z5154 u120 120),Z1826,Z1826⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5835 u103 103) u120 120),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3432,(R Z6974 u70 70),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z6998 u70 70) u116 116),(R u65 Z21 65)⟩,⟨Z990,Z4568,Z7765,Z990⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5190 u120 120),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2654,Z5922,Z2654,Z2654⟩⟩,⟨⟨Z194,Z3745,Z7136,Z194⟩,⟨Z1288,(R Z4818 u103 103),Z1288,Z1288⟩,⟨(R u40 Z2042 40),(R Z5302 u84 84),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2946 113),Z6402,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z485,(R Z4068 u76 76),Z7433,Z485⟩,⟨Z1408,(R Z4967 u76 76),Z1408,Z1408⟩,⟨Z2237,Z5615,Z2237,Z2237⟩,⟨Z3101,(R Z6715 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4250 u84 84),Z7659,(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1631 u24 24),(R Z5056 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2382,Z5759,Z2382,Z2382⟩,⟨(R u127 Z3256 127),(R Z6878 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3589,(R (R Z7028 u70 70) u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4632 u103 103),Z7810,(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z1919 u103 103),(R Z5235 u84 84),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u49 Z2712 49),(R Z6040 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,Z7166,(R u15 Z305 15)⟩,⟨(R u18 Z1308 18),(R Z4869 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2121,Z5512,Z2121,Z2121⟩,⟨Z2988,Z6472,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z550 79),(R Z4120 u76 76),Z7481,(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z4985 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2258,(R Z5656 u106 106),Z2258,Z2258⟩,⟨(R u63 Z3138 63),(R Z6745 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4368,(R Z7689 u94 94),(R u79 Z749 79)⟩,⟨Z1736,Z5103,Z1736,Z1736⟩,⟨(R u49 Z2514 49),Z5778,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z6920 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7070,(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R Z4672 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1936 40),(R Z5259 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u22 Z2769 22),Z6120,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u88 Z385 88),Z3861,(R Z7340 u116 116),(R u88 Z385 88)⟩,⟨Z1362,(R Z4906 u76 76),Z1362,Z1362⟩,⟨Z2144,(R Z5543 u103 103),Z2144,Z2144⟩,⟨(R Z3017 u106 106),Z6540,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z618,(R Z4164 u106 106),(R Z7584 u94 94),Z618⟩,⟨(R u22 Z1502 22),(R (R Z5009 u76 76) u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2304,(R Z5692 u106 106),Z2304,Z2304⟩,⟨Z3196,Z6791,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z787 79),(R Z4440 u103 103),(R Z7722 u94 94),(R u79 Z787 79)⟩,⟨(R Z1813 u103 103),Z5137,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2536 113),(R Z5808 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R Z6941 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3691,Z7117,Z158⟩,⟨Z1247,(R (R Z4744 u76 76) u106 106),Z1247,Z1247⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5278 u84 84) u106 106),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6252 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3915,(R Z7389 u116 116),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z4926 u76 76) u84 84),Z1392,Z1392⟩,⟨Z2203,(R (R Z5569 u106 106) u120 120),Z2203,Z2203⟩,⟨Z3068,Z6616,Z3068,Z3068⟩⟩,⟨⟨Z681,(R Z4208 u84 84),(R (R Z7640 u94 94) u116 116),Z681⟩,⟨(R u22 Z1518 22),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2348,(R (R Z5725 u103 103) u106 106),Z2348,Z2348⟩,⟨(R Z3227 u94 94),(R Z6837 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z960,Z4492,Z7743,Z960⟩,⟨(R u40 Z1830 40),Z5160,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2572 113),(R (R Z5840 u106 106) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R (R Z6979 u70 70) u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7005 u70 70),(R u65 Z25 65)⟩,⟨(R u22 Z1031 22),(R Z4590 u103 103),Z7770,(R u22 Z1031 22)⟩,⟨Z1879,(R (R Z5214 u84 84) u103 103),Z1879,Z1879⟩,⟨Z2660,Z5960,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7144,(R u65 Z232 65)⟩,⟨(R u18 Z1293 18),Z4827,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5312 u84 84),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2955 113),Z6416,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4080 u76 76),(R Z7440 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1412,(R (R Z4971 u76 76) u103 103),Z1412,Z1412⟩,⟨Z2242,(R (R Z5629 u103 103) u120 120),Z2242,Z2242⟩,⟨Z3113,(R Z6721 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z727 15),Z4320,Z7665,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5763 u103 103),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R Z6885 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z7032 u70 70),(R u1 Z42 1)⟩,⟨(R u22 Z1086 22),(R Z4644 u103 103),Z7833,(R u22 Z1086 22)⟩,⟨Z1924,(R (R Z5239 u84 84) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2731 113),(R Z6056 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3826,(R Z7170 u116 116),(R u15 Z318 15)⟩,⟨Z1330,(R Z4877 u103 103),Z1330,Z1330⟩,⟨(R Z2130 u106 106),Z5521,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2992,Z6488,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z4132,(R Z7567 u94 94),(R u79 Z557 79)⟩,⟨Z1470,(R Z4991 u76 76),Z1470,Z1470⟩,⟨Z2266,Z5662,Z2266,Z2266⟩,⟨(R u127 Z3153 127),Z6767,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4390 u103 103),(R (R Z7694 u94 94) u116 116),(R u79 Z754 79)⟩,⟨(R Z1759 u106 106),(R Z5112 u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5787 u120 120),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3297 127),(R Z6926 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z7097,(R u65 Z115 65)⟩,⟨Z1168,(R Z4698 u120 120),Z1168,Z1168⟩,⟨(R u40 Z1940 40),(R Z5263 u84 84),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2796,Z6136,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z7344 u94 94),(R u1 Z414 1)⟩,⟨Z1370,(R Z4911 u76 76),Z1370,Z1370⟩,⟨Z2148,(R Z5552 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3025 63),Z6562,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4178 u120 120),Z7596,(R u79 Z645 79)⟩,⟨Z1506,(R (R Z5013 u76 76) u103 103),Z1506,Z1506⟩,⟨Z2326,Z5708,Z2326,Z2326⟩,⟨Z3201,Z6819,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4452,(R Z7726 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1818,(R Z5141 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2540 113),(R (R Z5817 u103 103) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6945 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z164,Z3703,(R Z7122 u94 94),Z164⟩,⟨Z1262,(R Z4751 u84 84),Z1262,Z1262⟩,⟨(R u40 Z1983 40),(R Z5284 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2871 40),Z6272,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z463,(R Z3984 u84 84),(R Z7395 u116 116),Z463⟩,⟨Z1396,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1396,Z1396⟩,⟨(R Z2214 u47 47),Z5580,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3080,Z6656,Z3080,Z3080⟩⟩,⟨⟨Z690,(R (R Z4222 u84 84) u103 103),Z7644,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5035 u76 76) u103 103),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2352 48),(R Z5731 u103 103),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3237 63),Z6843,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4510,Z7747,(R Z966 u84 84)⟩,⟨(R u40 Z1835 40),(R (R Z5165 u103 103) u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2594,(R Z5845 u106 106),Z2594,Z2594⟩,⟨Z3460,(R (R Z6983 u70 70) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R Z7011 u70 70),(R u65 Z29 65)⟩,⟨Z1065,(R Z4610 u120 120),(R Z7788 u116 116),Z1065⟩,⟨Z1893,(R Z5223 u84 84),Z1893,Z1893⟩,⟨Z2667,Z5996,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7158,(R u65 Z239 65)⟩,⟨Z1298,Z4857,Z1298,Z1298⟩,⟨Z2084,(R Z5470 u120 120),Z2084,Z2084⟩,⟨Z2965,Z6436,Z2965,Z2965⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4092 u76 76) u103 103),Z7449,(R (R Z511 u76 76) u106 106)⟩,⟨Z1421,(R Z4977 u76 76),Z1421,Z1421⟩,⟨(R u48 Z2247 48),(R (R Z5635 u106 106) u120 120),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3120,(R Z6727 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4342 u106 106),Z7678,(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5065 u84 84) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5768 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6891 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7036 u70 70),(R u65 Z63 65)⟩,⟨(R u22 Z1096 22),(R Z4652 u106 106),(R Z7837 u116 116),(R u22 Z1096 22)⟩,⟨(R u40 Z1928 40),(R Z5246 u84 84),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2739 113),(R Z6072 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3832,(R Z7304 u116 116),(R u79 Z334 79)⟩,⟨(R Z1338 u82 82),(R Z4882 u103 103),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2135,Z5532,Z2135,Z2135⟩,⟨Z3004,(R Z6504 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z581,Z4140,Z7574,Z581⟩,⟨Z1492,(R Z5000 u76 76),Z1492,Z1492⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5669 u120 120),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6776 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4410 u120 120),(R (R Z7702 u94 94) u116 116),(R u15 Z759 15)⟩,⟨Z1765,(R Z5124 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z5794 u103 103),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R Z6930 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7104 u116 116),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4726 u120 120),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1944,(R Z5268 u84 84),Z1944,Z1944⟩,⟨(R (R Z2803 u86 86) u120 120),Z6156,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R (R Z7350 u94 94) u116 116),(R u65 Z434 65)⟩,⟨Z1377,(R Z4916 u76 76),Z1377,Z1377⟩,⟨Z2152,Z5558,Z2152,Z2152⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4188,Z7629,(R u79 Z656 79)⟩,⟨Z1510,(R Z5019 u76 76),Z1510,Z1510⟩,⟨Z2330,Z5715,Z2330,Z2330⟩,⟨Z3211,(R Z6826 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4466,(R (R Z7731 u94 94) u116 116),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1822,Z5148,Z1822,Z1822⟩,⟨(R u49 Z2544 49),(R (R Z5822 u103 103) u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z6970 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z174,Z3718,(R Z7126 u94 94),Z174⟩,⟨Z1268,(R Z4765 u120 120),Z1268,Z1268⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5290 u84 84) u103 103),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u49 Z2914 49),Z6288,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z471,(R Z4024 u106 106),(R Z7423 u94 94),Z471⟩,⟨Z1400,(R (R Z4935 u76 76) u84 84),Z1400,Z1400⟩,⟨Z2223,(R Z5601 u106 106),Z2223,Z2223⟩,⟨Z3088,Z6676,Z3088,Z3088⟩⟩,⟨⟨Z695,(R Z4230 u84 84),(R Z7649 u116 116),Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5040 u76 76) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2359 48),(R Z5736 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3248 127),Z6851,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u18 Z973 18),(R Z4528 u106 106),Z7757,(R u18 Z973 18)⟩,⟨Z1846,(R Z5170 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2598 49),(R Z5852 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z6988 u70 70) u94 94),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37320 ok37320)
