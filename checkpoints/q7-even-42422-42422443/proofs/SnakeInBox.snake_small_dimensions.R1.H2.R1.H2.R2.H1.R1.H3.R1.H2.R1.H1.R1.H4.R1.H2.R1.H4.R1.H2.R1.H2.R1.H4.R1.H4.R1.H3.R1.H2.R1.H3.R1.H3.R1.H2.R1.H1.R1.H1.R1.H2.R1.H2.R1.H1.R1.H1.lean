import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 7969939289228668715050) (lf 57349)) (node (lf 129205167055019) (lf 1080981565829988368) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 8855401038958056620110) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 747674506507878412) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004101) (lf 981874339434151964) (lf 15839232108) (lf 13490004101)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 103972048137830297584173128) (lf 1564692) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846315707) (lf 107756703219732) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004465171) (lf 1116999922454822970) (lf 14765719640) (lf 29139004465171)) (node (lf 1564847) (lf 9150503893848021368884) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 1564728) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 118754235842580) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 810733698323546128) (lf 270363) (lf 270363)) (node (lf 12101532535098123517960) (lf 8043681241621995257920) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726059) (lf 630578717038575624) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 14093533220) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3506557) (lf 108863597101106) (lf 1335431)) (node (lf 1433647) (lf 7379508363183486566428) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 105012487553032) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 846770197829599244) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1155085) (lf 95668451049518) (lf 115461874925636) (lf 1155085)) (node (lf 100617327796375) (lf 7600959373956556062766) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 122608700391460) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 974959) (lf 882798990016725012) (lf 974959) (lf 974959))) (node (node (lf 1761431) (lf 1116999922857476160) (lf 1062964968028962898) (lf 1761431)) (node (lf 1663171) (lf 8855446060660679245876) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 13154115652) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 945849385739436068) (lf 3408159) (lf 3408159))) (node (node (lf 1564827) (lf 819754091852234768) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 8265105220901695832128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 909801896485879816) (lf 7584194637) (lf 7584194637)) (node (lf 3195219) (lf 129749620686884) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483200005) (lf 100066497314832) (lf 134153036005432) (lf 2483200005)) (node (lf 16174817455) (lf 9150422815860589019164) (lf 16174817455) (lf 16174817455)) (node (lf 64327135043605) (lf 1098983321566609416) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 1062926485121597452) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 918833285130903604) (lf 1062970471492714564) (lf 1140973579)) (node (lf 11585104751532957909018) (lf 9150593962542034059310) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890977949) (lf 1004410480183771174) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 115454224302100) (lf 2105473) (lf 2105473))) (node (node (lf 1946378251) (lf 1080976071694614604) (lf 1946378251) (lf 1946378251)) (node (lf 8412634141899923931268) (lf 8855337975369133785142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1099000917913403462) (lf 16443613413) (lf 16443613413)) (node (lf 3522863) (lf 12616925220) (lf 3522863) (lf 3522863))) (node (node (lf 1581217) (lf 900822184887795728) (lf 1581217) (lf 1581217)) (node (lf 8634058124478159274122) (lf 8043708267617806041160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 12617580552) (lf 7449960527) (lf 7449960527)) (node (lf 3391835) (lf 14765309990) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 131952334995472) (lf 134155183489080) (lf 13355835527)) (node (lf 133603213598867) (lf 8043699236229295472668) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 945860934504169484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 111060070252556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224996691971784716) (lf 963877534855512118) (lf 1062958370959196230) (lf 1224996691971784716)) (node (lf 106115557187765) (lf 8043645206227906461748) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827023) (lf 105015978377266) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 108858631045140) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279039888305635348) (lf 131954482479188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7896134315035445444742) (lf 900822185693216826) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 1826920) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 13153894436) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912192639614982) (lf 981894675969933328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 927853679062138956) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132323242088) (lf 134149546344456) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309923) (lf 12617859114) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155655) (lf 3424633) (lf 1062942977796407338) (lf 155655)) (node (lf 1053944579064422562) (lf 1080987063388209168) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 1008926169741606996) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 882782497342259212) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 1080971123422527516) (lf 1098993770416734290) (lf 5033271307)) (node (lf 16376045746) (lf 819750795330633774) (lf 16376045746) (lf 16376045746)) (node (lf 123709622509769) (lf 129755190755348) (lf 123709622509769) (lf 123709622509769)) (node (lf 1130536563082215610) (lf 118753161674772) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10182836931262867980292) (lf 927847087293972544) (lf 1802344) (lf 10182836931262867980292)) (node (lf 11806492703664705568800) (lf 9150512901047276126260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942115) (lf 12818645048) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 129757136912404) (lf 3522833) (lf 3522833))) (node (node (lf 221199) (lf 85767544340496) (lf 221199) (lf 221199)) (node (lf 119310502109321) (lf 918839882737614912) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 7453115184498247565320) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 15838576676) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 3408255) (lf 129754318340146) (lf 1597579)) (node (lf 11745452199) (lf 7896017197248293535772) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 882810539452432392) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 765688909446594572) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42333143965709) (lf 981891932828155950) (lf 129755526299716) (lf 42333143965709)) (node (lf 1107989974220161190) (lf 8855337970971087274030) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003542139091) (lf 1564708) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 1062942977795899412) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 1008916280780783688) (lf 1098999269853921368) (lf 14429642887)) (node (lf 55531042086981) (lf 7379535399074901999670) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 972885284470063172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 1098971775351734308) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 918833285130780688) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 8855419045659984740416) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057823949) (lf 120955406155784) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342675) (lf 11140530214) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221568645) (lf 109964249595920) (lf 1098986069003108408) (lf 13221568645)) (node (lf 32439284441139) (lf 8265006121918684200988) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 122604942032908) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 120958896668684) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 963877534721294388) (lf 9003074065242245660740) (lf 5301723143)) (node (lf 138001394393267) (lf 819754093865517108) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197264028) (lf 860285396771553322) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056833) (lf 14765490196) (lf 1056833) (lf 1056833))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 1008906378532257846) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1062960575552520266) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 14764408868) (lf 3359031) (lf 3359031))) (node (node (lf 319523) (lf 1080966172666970128) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 981894675970031688) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 7305793433487435923464) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 9002956955159259398182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 783715955829489692) (lf 13154877508) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 927827290783072284) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 105012756545548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477940) (lf 9396092940) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1543675923) (lf 1116992774085738550) (lf 129755928952906) (lf 1543675923)) (node (lf 105565801365684) (lf 7527172400960118521908) (lf 105565801365684) (lf 105565801365684)) (node (lf 12987084341976450662432) (lf 14966734898) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195139) (lf 14093533204) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1117010368419266646) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 9150485882748046737466) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 16376127604) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473729) (lf 107759119400996) (lf 3473729) (lf 3473729))) (node (node (lf 12282290311) (lf 112155823800336) (lf 12282290311) (lf 12282290311)) (node (lf 1062962225558880396) (lf 1080976068271833164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200706664) (lf 1062970467466182664) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3309929) (lf 1062952877561839658) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 1062947375842525234) (lf 77978150488493595035746308)) (node (lf 2885984269) (lf 7379481341585722294300) (lf 2885984269) (lf 2885984269)) (node (lf 63227757764691) (lf 1117024657037197396) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 76972793561100) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11476770955) (lf 878301994572759086) (lf 1098997068951617624) (lf 11476770955)) (node (lf 31339772796967) (lf 837765193840148526) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 122606955348004) (lf 14564384969) (lf 14564384969)) (node (lf 208915800211572) (lf 134148203511828) (lf 208915800211572) (lf 208915800211572))) (node (node (lf 83418980840616371454885892) (lf 963877535526600768) (lf 16375513192) (lf 83418980840616371454885892)) (node (lf 1153027620231151776) (lf 1080962874132299828) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 107764958855236) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 765703198936973348) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 810743593928343568) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 7896134310629814681664) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194667) (lf 8707493781512778776584) (lf 7584194667) (lf 7584194667)) (node (lf 3490125) (lf 1062964968028782628) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 10939293712) (lf 1098999267303784498) (lf 1089541)) (node (lf 16040452263) (lf 9150395794262824747036) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610195) (lf 12818907144) (lf 64327403610195) (lf 64327403610195)) (node (lf 136355885383860) (lf 7969795157547918180364) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 112710479093893) (lf 1080971124630487086) (lf 945863680867319876) (lf 112710479093893)) (node (lf 35737953558581) (lf 927837186387722286) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 122609640030244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 891810587452260372) (lf 2056431) (lf 2056431))) (node (node (lf 10738647176) (lf 1117002666804314147) (lf 1099008066215379052) (lf 10738647176)) (node (lf 97926681115941660810297348) (lf 864791189650931766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 13289119814) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 891810587452260388) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 1080962874132037648) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 9150666030031676768320) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957302051020) (lf 91268592222216) (lf 131957302051020) (lf 131957302051020)) (node (lf 3424599) (lf 7748515307749944885286) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 10939432976) (lf 14093533240) (lf 2617319431)) (node (lf 102816619602099) (lf 7896107269240841109532) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 122604942196748) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 7305793435686459179020) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222791) (lf 1080971125033140276) (lf 14765572166) (lf 11745222791)) (node (lf 138001260109995) (lf 8264979113515059462196) (lf 138001260109995) (lf 138001260109995)) (node (lf 123160135041180) (lf 12819185706) (lf 123160135041180) (lf 123160135041180)) (node (lf 8657969249) (lf 945863679390810132) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 9150593966940080570422) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 14093639762) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 107764756545572) (lf 3211577) (lf 3211577))) (node (node (lf 1400995) (lf 105558753935376) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 8265105225299742343240) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943791) (lf 108860778528776) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 801734195918815274) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188989884648439812) (lf 837759151358033948) (lf 1062957276816310340) (lf 1188989884648439812)) (node (lf 31339638579221) (lf 1116978477548601372) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 14965571604) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200461528) (lf 8707836057283482812428) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5570256915) (lf 102265520816186) (lf 9002983996548232970314) (lf 5570256915)) (node (lf 105565801316508) (lf 8043681235024925491252) (lf 105565801316508) (lf 105565801316508)) (node (lf 123709890961569) (lf 1062954527366152242) (lf 123709890961569) (lf 123709890961569)) (node (lf 3318163) (lf 15838576660) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 1117012565295038554) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333745223) (lf 9150566947541339553850) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 115461539561554) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 13288128548) (lf 3178821) (lf 3178821))) (node (node (lf 1368201) (lf 1080977167783411728) (lf 1368201) (lf 1368201)) (node (lf 61028197556295) (lf 8855446073854818779212) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 765688905285664780) (lf 1990771) (lf 1990771)) (node (lf 3408241) (lf 882798992432857130) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1098981675117740082) (lf 1335429)) (node (lf 164929563033612) (lf 8855220867485170778140) (lf 164929563033612) (lf 164929563033612)) (node (lf 102158438020456222141603906) (lf 9150666044325327929434) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121131061) (lf 91268860657676) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476885643) (lf 900827139535339566) (lf 134153036005480) (lf 11476885643)) (node (lf 65424633159703) (lf 7379562416274619760686) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 14965735460) (lf 16711950553) (lf 16711950553)) (node (lf 1056891) (lf 91266444738580) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 9002984000946279481426) (lf 5838921751)) (node (lf 614467) (lf 8855401024664405458996) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 891820491177246788) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 801734195516096548) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 963865983540641808) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 981890277923520576) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742797) (lf 74770549080072) (lf 7315742797) (lf 7315742797)) (node (lf 3457359) (lf 1098997064119549988) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 89620666875920) (lf 118759872987192) (lf 4630585349)) (node (lf 131403384971407) (lf 8855256896282189807644) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 1004418174752014344) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 882782497342423052) (lf 7986667575) (lf 7986667575))) (node (node (lf 112160656171146) (lf 864790095440904244) (lf 972885278631592004) (lf 112160656171146)) (node (lf 1405158271937331252) (lf 1080959575597416494) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224371956933029675162) (lf 129757338239012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 1062947375842476052) (lf 2023615) (lf 2023615))) (node (node (lf 118757994446984) (lf 112163272949836) (lf 118757994446984) (lf 118757994446984)) (node (lf 125907571875973) (lf 9150449851752004452406) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1004418178912763974) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 120958224842788) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 100061195714576) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 8265060189303468556360) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211051) (lf 9127264264) (lf 7584211051) (lf 7584211051)) (node (lf 3211609) (lf 8707755006783841157158) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10134560903) (lf 119857706909712) (lf 15838576696) (lf 10134560903)) (node (lf 133603213615283) (lf 9150485866255372320796) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415255) (lf 909832137485139980) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 882782499758440460) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143082815497) (lf 900819991971561526) (lf 990907380030652486) (lf 18143082815497)) (node (lf 9224227824150620029098) (lf 7527136372163099492404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1062954526829281322) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 1062957271447273492) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111115) (lf 117660831105108) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 864793388674187322) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1802335) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 12617318436) (lf 3391803) (lf 3391803))) (node (node (lf 56628540203047) (lf 918844280247222288) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 9150566955237920948296) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 118756383326216) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162467) (lf 11408965674) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13490004103) (lf 918823944650850332) (lf 14094401618) (lf 13490004103)) (node (lf 64324987412501) (lf 6715425586424339398702) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287332425) (lf 14966816788) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007707) (lf 1062926485121990668) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 1008913531397734458) (lf 14765670482) (lf 12013756563)) (node (lf 516143) (lf 918833285667848244) (lf 516143) (lf 516143)) (node (lf 9445746397716005191840) (lf 107764957872184) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211529) (lf 115455700910100) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 1117015865977405536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166948361) (lf 7527172407557188288576) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 14765514856) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 1062958370958917668) (lf 3342661) (lf 3342661))) (node (node (lf 32438747488267) (lf 123151745450000) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 981897974504915022) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 9395404812) (lf 7718199347) (lf 7718199347)) (node (lf 3506545) (lf 14765342762) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 8707836073776157229098) (lf 155653)) (node (lf 129204361715851) (lf 1117010363385823248) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 9150666037728258162766) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 801717702841630732) (lf 16577880275) (lf 16577880275))) (node (node (lf 1646729) (lf 1008895937198424092) (lf 16376103028) (lf 1646729)) (node (lf 134702859460787) (lf 8855247898978539700270) (lf 134702859460787) (lf 134702859460787)) (node (lf 12691792317210438565960) (lf 778260) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16846250203) (lf 108856349065236) (lf 16846250203) (lf 16846250203))) (node (node (lf 46732801122323) (lf 900825489529700416) (lf 14496366680) (lf 46732801122323)) (node (lf 1581121) (lf 927840484922605620) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 778296) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 1062968266563715092) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 864776894657298448) (lf 270359) (lf 270359)) (node (lf 119310502125765) (lf 8265042170506912530496) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 846753704886501384) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 14496235556) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3539325) (lf 9002902918560800620594) (lf 1597575)) (node (lf 11142112669538808283150) (lf 7527082315773431414812) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133605092909203) (lf 860280996443275272) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320629) (lf 93467883945996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15944059559947) (lf 107214061338670) (lf 118760409858116) (lf 15944059559947)) (node (lf 135801968418983) (lf 900815588623450158) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844703002650) (lf 108864469516324) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 115457138689183988937637950) (lf 891806189405683732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 927851487487967304) (lf 1098993765584797778) (lf 12282159251)) (node (lf 1728707) (lf 9150593965840568942644) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 14966882372) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 972870983906312228) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 837768490630152208) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 8855401031261475225664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 9127100424) (lf 7315693645) (lf 7315693645)) (node (lf 3227987) (lf 134148204068900) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630683653) (lf 102265520603152) (lf 13153894456) (lf 4630683653)) (node (lf 1974465) (lf 7379562406379015110684) (lf 1974465) (lf 1974465)) (node (lf 12544308436063486623812) (lf 1099000913752653832) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577880279) (lf 1098955282677432332) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 918841538447507508) (lf 1098999268511744068) (lf 3154255887)) (node (lf 11585104751532957843482) (lf 9150666020136072118318) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733389981) (lf 12819152934) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056889) (lf 129749620293652) (lf 1056889) (lf 1056889))) (node (node (lf 3959660571) (lf 1080976073842098252) (lf 3959660571) (lf 3959660571)) (node (lf 1026930679425286276) (lf 9150485880549023481910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 13556768842) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 107756703383588) (lf 3162419) (lf 3162419))) (node (node (lf 1843361) (lf 927843783054671888) (lf 1843361) (lf 1843361)) (node (lf 1679437) (lf 8265069196502723313736) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 945859284968292360) (lf 7449927759) (lf 7449927759)) (node (lf 3440987) (lf 11140923430) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208417415) (lf 131954482479120) (lf 129749620686904) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 8265060165114212745244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 1004418175020449804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 115458116829196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224996691971784712) (lf 981891933365026870) (lf 118760812511306) (lf 1224996691971784712)) (node (lf 106115557187741) (lf 8265006135112823734324) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 882810542271004722) (lf 1843297) (lf 1843297)) (node (lf 1157561459784024256) (lf 1062958370958917652) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1279039888305635340) (lf 136352529055828) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486430125394151096454) (lf 7896107285733515526202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 15839256684) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375425) (lf 945863679390810148) (lf 3375425) (lf 3375425))) (node (node (lf 12282355879) (lf 1008916274136809488) (lf 12282355879) (lf 12282355879)) (node (lf 130306960629901) (lf 963882476215369804) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662171752) (lf 990907375869902856) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342691) (lf 972880885014265898) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 103366038847538) (lf 286727)) (node (lf 1053937981793255562) (lf 1117015860944044048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 1080983764853276756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 9395535884) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 1116999920441557020) (lf 120960776110168) (lf 5033517067)) (node (lf 134153036538034) (lf 8264961095818015064110) (lf 134153036538034) (lf 134153036538034)) (node (lf 136904298930391) (lf 134155384815636) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255348845) (lf 14764245012) (lf 8255348845) (lf 8255348845))) (node (node (lf 10182981046450943836164) (lf 927848738507571264) (lf 15839494252) (lf 10182981046450943836164)) (node (lf 1441222253865320480) (lf 963869282075836468) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106994141370981130044981282) (lf 129755190755384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 134155183489044) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 1008892084880637968) (lf 188431) (lf 188431)) (node (lf 118760746303684) (lf 8265060184905422045248) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 76974940848136) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 16375513124) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 3441023) (lf 134152364916786) (lf 1335443)) (node (lf 11745452175) (lf 8043591149838238384156) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 1004410478170505224) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498548) (lf 9002776796880513089548) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 5167521805) (lf 1008901984982138926) (lf 134153572876356) (lf 5167521805)) (node (lf 1107989974220161174) (lf 9150485876150976970798) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439131) (lf 778276) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105567) (lf 1098971775351734292) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 1080973869248479267) (lf 1062968266563846232) (lf 14429905047)) (node (lf 46734412128261) (lf 8855274924974350483510) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 107764958167108) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 97860293378084) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 927840484519739408) (lf 1564815) (lf 1564815)) (node (lf 129206509478091) (lf 9150566950839874437184) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080994218402152652) (lf 74773770305544) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424597) (lf 1062940778772758566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 112161125400592) (lf 13288128568) (lf 13221601413)) (node (lf 92484965266054652776169490) (lf 7527172387765978988572) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151126) (lf 860280996711710732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 103363489103884) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 981883685752750132) (lf 111063962566726) (lf 5301985295)) (node (lf 103916399583387) (lf 8264961099116549947444) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135155868) (lf 122606955462698) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034801) (lf 134153036005396) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 981897981551394894) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 1080963973643927606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1098989372571549770) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 6979780644) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 1116994970222805008) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 1008916274136907848) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 107761266884616) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 8707836071577133973542) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 945863686504464452) (lf 1122313)) (node (lf 8929061901273685835922) (lf 963856087936303132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 1062954524816015372) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 129751768203276) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812111379) (lf 864793393975787578) (lf 134153975529546) (lf 1812111379)) (node (lf 864795044787683484) (lf 7600959377255090946100) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1585337444088922144) (lf 945860937054306354) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3219847) (lf 14496235540) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 1008926174237950042) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964805) (lf 1008908577555513402) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757368004680) (lf 16375513183) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506497) (lf 1062957271447273508) (lf 3506497) (lf 3506497))) (node (node (lf 15503646887) (lf 1117004865827602448) (lf 15503646887) (lf 15503646887)) (node (lf 1062970472097464460) (lf 1117004865827668044) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 1098999264485212168) (lf 16175194349) (lf 16175194349)) (node (lf 3342697) (lf 1098981674580869162) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1098976173398360114) (lf 1106053)) (node (lf 7315218469) (lf 7527055294175667142684) (lf 7315218469) (lf 7315218469)) (node (lf 47834460741651) (lf 8855446079352376918102) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679253) (lf 1098955282677268492) (lf 7852679253) (lf 7852679253))) (node (node (lf 13624254603) (lf 837765199141748782) (lf 14765490280) (lf 13624254603)) (node (lf 31339772796951) (lf 8264979110216524578862) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885015) (lf 105015306240036) (lf 16711885015) (lf 16711885015)) (node (lf 208915800211564) (lf 882796790993436692) (lf 208915800211564) (lf 208915800211564))) (node (node (lf 10182981059645553156100) (lf 981890282822516800) (lf 134156257230956) (lf 10182981059645553156100)) (node (lf 1597507) (lf 1116991671688134708) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1564860) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 882796790993436708) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 837765192095219728) (lf 1319067) (lf 1319067)) (node (lf 118760746303624) (lf 8265069192104676802624) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129722712141) (lf 74769206771720) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359055) (lf 1098993765584617508) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 107215269134371) (lf 1098976173398753330) (lf 872488965)) (node (lf 16040452239) (lf 7379517370382741323804) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369429) (lf 9127583752) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 801717706465624076) (lf 2023543) (lf 2023543))) (node (node (lf 85771370446980) (lf 1116999921649516590) (lf 8707809066472044118084) (lf 85771370446980)) (node (lf 66524279136309) (lf 963865983540953134) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855771) (lf 14967078948) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 11945787412) (lf 2056383) (lf 2056383))) (node (node (lf 118757994446984) (lf 1117002666804314179) (lf 1099008059235991656) (lf 118757994446984)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 13288333382) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 909824986230177828) (lf 3309863) (lf 3309863))) (node (node (lf 6509830173) (lf 1116991671687872528) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 918844280784126024) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307833233612) (lf 846770197561163784) (lf 130307833233612) (lf 130307833233612)) (node (lf 3473751) (lf 8707745999584586399782) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4764803079) (lf 13086916624) (lf 14496235576) (lf 4764803079)) (node (lf 100617462112403) (lf 8043681221830785957916) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748119) (lf 105015978065932) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 107761535320076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 837769597188259894) (lf 13288407110) (lf 13892706439)) (node (lf 138001260109979) (lf 8855274923874838855732) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 11409285162) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 972885277557686292) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 1080977173353726030) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 14966997074) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 1540132) (lf 3277113) (lf 3277113))) (node (node (lf 1466531) (lf 963875879145439248) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 8855401035659521736776) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 990900778800037896) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 9002812842170206535722) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188989885118226438) (lf 864780749122306076) (lf 1098986073835339844) (lf 1188989885118226438)) (node (lf 64325255864371) (lf 8855446047466539712540) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 122606686879764) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 9002983962463372509196) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 107214866645050) (lf 1098999268914397258) (lf 5570453523)) (node (lf 532543) (lf 8265042163909842763828) (lf 532543) (lf 532543)) (node (lf 141302345474209) (lf 1099000916571226162) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326211) (lf 16375513108) (lf 3326211) (lf 3326211))) (node (node (lf 121508719763613) (lf 1117012567442522202) (lf 121508719763613) (lf 121508719763613)) (node (lf 48933166964745) (lf 8855446063959214129210) (lf 48933166964745) (lf 48933166964745)) (node (lf 8255283307) (lf 1062964973599031378) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 972886377069330468) (lf 3195205) (lf 3195205))) (node (node (lf 1360008) (lf 1117005965339246608) (lf 1360008) (lf 1360008)) (node (lf 61028197556239) (lf 9150593979034708475980) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986913395) (lf 76969572204556) (lf 7986913395) (lf 7986913395)) (node (lf 3441009) (lf 108863060230186) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 107764085456946) (lf 1597573)) (node (lf 164933992267812) (lf 9150368772665060474908) (lf 164933992267812) (lf 164933992267812)) (node (lf 102157552558725185994768402) (lf 9150666047623862812768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 7969741114352389636108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 918841538044854318) (lf 108864805060676) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 864786791604420654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 12819333156) (lf 16711885001) (lf 16711885001)) (node (lf 1056879) (lf 1062940778772611092) (lf 1056879) (lf 1056879))) (node (node (lf 1237139) (lf 1080969474624847936) (lf 120960372768850) (lf 1237139)) (node (lf 680003) (lf 8265123228703135580212) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1004411581708681284) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 93462246801444) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 1008901980485435408) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 1008911876090396736) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 103363220111368) (lf 7584194661) (lf 7584194661)) (node (lf 3490127) (lf 14764802084) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 95668450738192) (lf 14765490232) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 7379535384781250838556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 972882532000006152) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 9395699724) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095354028164) (lf 864790088998453300) (lf 8707836088069808390212) (lf 918820095354028164)) (node (lf 1405189058262908980) (lf 1116988373153251374) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956933029609626) (lf 134153237332004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 1098976173398310932) (lf 1958111) (lf 1958111))) (node (node (lf 14496825480) (lf 963882483530252364) (lf 14496825480) (lf 14496825480)) (node (lf 125907840311429) (lf 7527172402059630149686) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 108864469794886) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 97863514603556) (lf 3506477) (lf 3506477))) (node (node (lf 1319069) (lf 963870381587218448) (lf 1319069) (lf 1319069)) (node (lf 8043708269824413548682) (lf 8855355999663247949896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 1098953083654176776) (lf 7584211047) (lf 7584211047)) (node (lf 3277145) (lf 9002902911963730853926) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208302727) (lf 119859854393360) (lf 16375513144) (lf 11208302727)) (node (lf 133602810945683) (lf 7600977378459460927516) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804116164807) (lf 12818939916) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 108861046964236) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035172900632860393480) (lf 918841538581725238) (lf 9002956972751445442630) (lf 10035172900632860393480)) (node (lf 9224227824150620029082) (lf 7600923348458071916596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1098983323848310826) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 1098986069003108372) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698373275) (lf 119859854393428) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 7896071256936496496698) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1827036) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 129754989428772) (lf 3473723) (lf 3473723))) (node (node (lf 56628540137479) (lf 927851479636181008) (lf 56628540137479) (lf 56628540137479)) (node (lf 130305886871693) (lf 8855446071655795523656) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 14765064200) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 1062942977796014122) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13490004103) (lf 927848736091652124) (lf 14497054808) (lf 13490004103)) (node (lf 31339638464533) (lf 7084360467899201519662) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 107764957872148) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 1098955282677825548) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 14093713490) (lf 14161240211)) (node (lf 1581247) (lf 7896125296833490157620) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 122608700391480) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 1062964968028782612) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853224602) (lf 1117024659922944112) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 57729259970569) (lf 7600959383852160712768) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 129755190755432) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 1098987168514752548) (lf 3162439) (lf 3162439))) (node (node (lf 58827831894059) (lf 131948912214032) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 1008919572671791182) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 972854491231715340) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 11409358890) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 1062970469747884074) (lf 286725)) (node (lf 129205167022219) (lf 1080983764853276688) (lf 129205167022219) (lf 129205167022219)) (node (lf 999912930287337614) (lf 1008923970718318676) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 76969572335628) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 1008913529384468508) (lf 120960373456978) (lf 1138699)) (node (lf 12617949362) (lf 9150395804158429397038) (lf 12617949362) (lf 12617949362)) (node (lf 12691900407449987498068) (lf 1826836) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846250171) (lf 294932) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190509573) (lf 900827140743299136) (lf 129756868477016) (lf 46731190509573)) (node (lf 1441187619047669792) (lf 8043708256622689763380) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 942183) (lf 1826872) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 1098997064119549972) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 900805692213133328) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 8855337980866691924032) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 7231754255613330292744) (lf 16040943787) (lf 16040943787)) (node (lf 3424585) (lf 1802276) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1204363) (lf 3359103) (lf 14765408306) (lf 1204363)) (node (lf 11142328850567594852366) (lf 7600869292068403839004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 860285394489851912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641205941) (lf 7969759128750899150860) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944059559941) (lf 963877534318641198) (lf 14765555780) (lf 15944059559941)) (node (lf 135801968320663) (lf 7896107279136445759534) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844702937114) (lf 122608834625572) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105595) (lf 11408850964) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 109964249694280) (lf 9003074072938827055186) (lf 14429642899)) (node (lf 1613893) (lf 9150666023434607001652) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 945863686705791044) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 120957687906340) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 864790088797028368) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 9150548936441364922432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 893005) (lf 945830694041714696) (lf 893005) (lf 893005)) (node (lf 3277139) (lf 1099008059235991588) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 105564055535632) (lf 945863679390810168) (lf 4630814725)) (node (lf 16107700398) (lf 7527136358968959959068) (lf 16107700398) (lf 16107700398)) (node (lf 12544308436063486623764) (lf 105012755857420) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577880247) (lf 12617613324) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 927840490224205876) (lf 1062957271447568452) (lf 5301739535)) (node (lf 103916399648939) (lf 7084369478396991160372) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890863261) (lf 14966636582) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056881) (lf 134148203675668) (lf 1056881) (lf 1056881))) (node (node (lf 6107144219) (lf 1117004870861127756) (lf 6107144219) (lf 6107144219)) (node (lf 1026932878448541828) (lf 918834385179476022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 14966931530) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 458788) (lf 3195187) (lf 3195187))) (node (node (lf 15101075617) (lf 102260219002896) (lf 15101075617) (lf 15101075617)) (node (lf 59928551710789) (lf 9150512912042392404040) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 103363220668424) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 129753513033766) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 136350381572112) (lf 1099008059235991608) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 8855355975473992138780) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571222) (lf 972882532268441612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283609) (lf 118756651761676) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224996691971768328) (lf 1008913531129298998) (lf 14765604938) (lf 1224996691971768328)) (node (lf 103916399665309) (lf 8855301945472603127860) (lf 103916399665309) (lf 103916399665309)) (node (lf 1585337444088922200) (lf 891817741525762098) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3162371) (lf 1098987168514752532) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 981902379597906006) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486466154191170060422) (lf 8265042167208377647162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 15838576735) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 972885277557686308) (lf 3408193) (lf 3408193))) (node (node (lf 11745419399) (lf 1080973869248479248) (lf 11745419399) (lf 11745419399)) (node (lf 1062970472097464516) (lf 981896874993287244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723052) (lf 9002956938666584981512) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178857) (lf 120958896914474) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548871) (lf 3473785) (lf 11945836594) (lf 548871)) (node (lf 1053944578863022218) (lf 1117024657037197328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 1080987063388209236) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 972854491231846412) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 810743601377476654) (lf 118759873118296) (lf 9597722763)) (node (lf 16376103093) (lf 9150404811357684154414) (lf 16376103093) (lf 16376103093)) (node (lf 15101272279) (lf 122606686879780) (lf 15101272279) (lf 15101272279)) (node (lf 1711438235333197932) (lf 6979616788) (lf 1711438235333197932) (lf 1711438235333197932))) (node (node (lf 10182981059645553156114) (lf 105564055699520) (lf 16376365172) (lf 10182981059645553156114)) (node (lf 12953559201) (lf 981883680853753908) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 129757338239032) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 129749620686868) (lf 3195157) (lf 3195157))) (node (node (lf 778263) (lf 1080949679992307728) (lf 778263) (lf 778263)) (node (lf 972888033719779464) (lf 8855355995265201438784) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224444023324234301610) (lf 990868892962357256) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293515) (lf 120960372588580) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 3506559) (lf 990907378688475186) (lf 1597587)) (node (lf 16040452267) (lf 8264952078723155656732) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 891817738707189768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498612) (lf 846774595876175884) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5167620109) (lf 1008913530592428078) (lf 7969939303522319876164) (lf 5167620109)) (node (lf 1107989974220062870) (lf 918829987132964910) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139083) (lf 1826852) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 97860293378068) (lf 2105535) (lf 2105535))) (node (node (lf 14563860617) (lf 1080973869248479299) (lf 9003074076237361938520) (lf 14563860617)) (node (lf 97926681115943860034904130) (lf 7379562420672666271798) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1098986074036666436) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 103366038798372) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627507527822) (lf 98961684070416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813212455051) (lf 8855446067257749012544) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957302051044) (lf 1062924286098178056) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490133) (lf 120958896881702) (lf 3490133) (lf 3490133)))) (node (node (node (lf 107761535877253) (lf 113260637044752) (lf 13556596792) (lf 107761535877253)) (node (lf 92487031301390908245950482) (lf 7600959364060951412764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 860285394758287372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 1062952875548573708) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 1008905283517022260) (lf 115462009143366) (lf 11745222795)) (node (lf 138001394393259) (lf 8855256909476329340980) (lf 138001394393259) (lf 138001394393259)) (node (lf 1008927827197264028) (lf 105015978311722) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034785) (lf 891820483057057812) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 1116992771199762486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1099000918181838922) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 129749620293668) (lf 3506487) (lf 3506487))) (node (node (lf 417827) (lf 900825483422728208) (lf 417827) (lf 417827)) (node (lf 1495254455082893324) (lf 1080973869248577608) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16175194287) (lf 990899679288393736) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 1098999266498478118) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188959098322862084) (lf 810737553593761820) (lf 120959433932868) (lf 1188959098322862084)) (node (lf 1482805) (lf 1008892084881096732) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1098983321835044876) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437720) (lf 134149814779916) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3422724115) (lf 878307492936286266) (lf 9002956974950468698186) (lf 3422724115)) (node (lf 105565801365660) (lf 900818887158333492) (lf 105565801365660) (lf 105565801365660)) (node (lf 12987084341976450662432) (lf 1004418177570586674) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 1802260) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 1008926176385433690) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259987013) (lf 1080966172667183162) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 16376389748) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522881) (lf 1098986069003108388) (lf 3522881) (lf 3522881))) (node (node (lf 15503515783) (lf 113255335444496) (lf 15503515783) (lf 15503515783)) (node (lf 1062970472097415308) (lf 8265105227498765598796) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248952557) (lf 1062924286098735112) (lf 17248952557) (lf 17248952557)) (node (lf 3285391) (lf 107763548586026) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 12617924658) (lf 1138821)) (node (lf 7315218445) (lf 783712102706954268) (lf 7315218445) (lf 7315218445)) (node (lf 63227757748243) (lf 9150593984532266614870) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121131109) (lf 6272640659568023879692) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476787339) (lf 864786796906020910) (lf 134155184078964) (lf 11476787339)) (node (lf 31339772698647) (lf 8855274920576303972398) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 122607492284452) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915397509228) (lf 11140382740) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1237015) (lf 981891934036115520) (lf 990910679370891346) (lf 1237015)) (node (lf 565315) (lf 8043744285419708792884) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1540191) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 11140382756) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 900815587817930768) (lf 1319063) (lf 1319063)) (node (lf 118760746287240) (lf 9150512907644345892928) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742797) (lf 74770548949000) (lf 7315742797) (lf 7315742797)) (node (lf 3408207) (lf 118754235842596) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409359877) (lf 13086916643) (lf 107764756545592) (lf 1409359877)) (node (lf 96218744414351) (lf 7527091322972686172188) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 14966390792) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 9002812825677532119052) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095354028164) (lf 837768497676632116) (lf 9002956971651933814852) (lf 918820095354028164)) (node (lf 66524816023607) (lf 981880382318870574) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 12818645028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 120958224842772) (lf 2023663) (lf 2023663))) (node (node (lf 14496825494) (lf 1117002671837872200) (lf 14496825494) (lf 14496825494)) (node (lf 125907840344261) (lf 8265006136212335362102) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 14966898758) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 11945787428) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 864791188308672528) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 7896125307828606435400) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302001868) (lf 93467615510536) (lf 131957302001868) (lf 131957302001868)) (node (lf 3490135) (lf 9002893904764476096550) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 117658683621392) (lf 1802296) (lf 4765048839)) (node (lf 133602945179827) (lf 8265042150715703230492) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415303) (lf 882810539720867852) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 7969876222341210996748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 864791194952532022) (lf 129755660517446) (lf 13892968591)) (node (lf 138001260044443) (lf 9150422829054728552500) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 120959098241066) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 120959432949780) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111123) (lf 1117005968225271886) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 7379562422871689527354) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 14496292952) (lf 16040911015) (lf 16040911015)) (node (lf 3326265) (lf 118759872987172) (lf 3326265) (lf 3326265))) (node (node (lf 10773348927598900822020) (lf 1008911876090232848) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 111059801817096) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 103365501976618) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989885118226436) (lf 878307490923020316) (lf 13289095238) (lf 1188989885118226436)) (node (lf 29140480991253) (lf 9150593952646429409308) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 105014769303572) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007731) (lf 1062970467734618124) (lf 1007731) (lf 1007731))) (node (node (lf 12013723795) (lf 981886984287633466) (lf 1062960569982451786) (lf 12013723795)) (node (lf 516155) (lf 8855337974269622157364) (lf 516155) (lf 516155)) (node (lf 1153045214564942040) (lf 12819333176) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 972892974139195412) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730829) (lf 1080987066810892384) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259986953) (lf 9150593969139103825978) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 1099000918718709842) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 120959567183908) (lf 3260741) (lf 3260741))) (node (node (lf 1400875) (lf 117653516222480) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 9150666036628746534988) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 103363488415756) (lf 7852679251) (lf 7852679251)) (node (lf 3457393) (lf 115460130095146) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 8707746006181656166450) (lf 1138823)) (node (lf 164933992267788) (lf 6715425576528734748700) (lf 164933992267788) (lf 164933992267788)) (node (lf 102158438002440724053245970) (lf 860264503768612872) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852564565) (lf 8707610877302113878028) (lf 7852564565) (lf 7852564565))) (node (node (lf 13624500363) (lf 927837191689322542) (lf 990900782826569796) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 8265006131814288850990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454570696) (lf 14966816804) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007735) (lf 1098969576328445972) (lf 1007735) (lf 1007735))) (node (node (lf 1237127) (lf 1080971125838446656) (lf 1062970472432238674) (lf 1237127)) (node (lf 1614019) (lf 8855419039062914973748) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 13153894463) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 103365501861924) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 1080959575597105168) (lf 1269911) (lf 1269911)) (node (lf 58829174300683) (lf 1080969471202066496) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194637) (lf 882780298319003656) (lf 7584194637) (lf 7584194637)) (node (lf 3539279) (lf 129757136912420) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483134469) (lf 107214061027344) (lf 12617318456) (lf 2483134469)) (node (lf 1581231) (lf 7527109337371195686940) (lf 1581231) (lf 1581231)) (node (lf 48933972254741) (lf 105012488110088) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 972854491232010252) (lf 16712130791) (lf 16712130791))) (node (node (lf 112160656171140) (lf 900818886352863267) (lf 9002983993249698086980) (lf 112160656171140)) (node (lf 1405189058732695604) (lf 9150566940944269787182) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9224371956382669815962) (lf 134155384815652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 107756703383572) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 981896882039767116) (lf 1269787) (lf 1269787)) (node (lf 1026932878649893058) (lf 900819986669961270) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 1062958376529264710) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 1062947375842476068) (lf 3359023) (lf 3359023))) (node (node (lf 12953329821) (lf 1080963973643681808) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 9150503904843137646664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 882808890184990728) (lf 7584211023) (lf 7584211023)) (node (lf 3293529) (lf 111061815083046) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355786375) (lf 123156241842192) (lf 1098993765584617528) (lf 13355786375)) (node (lf 102816619585683) (lf 918820091528314908) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 9396019212) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 7969885229540465754124) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035172900632860393480) (lf 927848737836482614) (lf 120959567462470) (lf 10035172900632860393480)) (node (lf 9224227824150619963546) (lf 864790090139303988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 105015306289202) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 13288128532) (lf 17248952545) (lf 17248952545))) (node (node (lf 8043618171440365453450) (lf 123158389325908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486173319) (lf 8265006138411358617658) (lf 127007486173319) (lf 127007486173319)) (node (lf 1108016365720617126) (lf 1564776) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506491) (lf 134153036005412) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912193109418018) (lf 109956800512016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306960629957) (lf 9150593976835685220424) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 9127657480) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228003) (lf 1098971775351849002) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1122437) (lf 107212853379100) (lf 1802428) (lf 1122437)) (node (lf 64325255864357) (lf 7379508373079091216430) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426865737) (lf 108864469516308) (lf 66526426865737) (lf 66526426865737)) (node (lf 8255135803) (lf 93461307228180) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 1080971125435793466) (lf 129756465823826) (lf 14161436819)) (node (lf 1564859) (lf 8265060178308352278580) (lf 1564859) (lf 1564859)) (node (lf 1153045214564909216) (lf 108864469516344) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 1098993765584617492) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 1117024662070427760) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745161) (lf 900825484228100160) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846266603) (lf 1099008064269221996) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 13556596772) (lf 3211591) (lf 3211591))) (node (node (lf 90068884532267569981440010) (lf 136347495596048) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813078204559) (lf 1080977167783460942) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 76972793430028) (lf 16846332147) (lf 16846332147)) (node (lf 3277173) (lf 129753781469226) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 1098999266766913578) (lf 90119)) (node (lf 837765199679471754) (lf 1117012562409111568) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 1117010363385823316) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 103363488546828) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 1080953531236483100) (lf 115461338234962) (lf 2885787659)) (node (lf 134153036538034) (lf 7084369475098456277038) (lf 134153036538034) (lf 134153036538034)) (node (lf 12691900407449987498056) (lf 12818645012) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846119099) (lf 115454224138260) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 918841539252813888) (lf 134154915053656) (lf 46732801187861)) (node (lf 1441222253865320504) (lf 8855364995867386429492) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 942187) (lf 122609640030264) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 14764802068) (lf 3490065) (lf 3490065))) (node (node (lf 221207) (lf 918820090991050768) (lf 221207) (lf 221207)) (node (lf 119310502125705) (lf 9150485886046581620800) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250187) (lf 7305541231908302716936) (lf 16846250187) (lf 16846250187)) (node (lf 3490121) (lf 852004) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335435) (lf 3383707) (lf 11946229810) (lf 1335435)) (node (lf 11142328850567594819598) (lf 810733700471226396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 105012487716872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136355885498596) (lf 990885385905455116) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1946296333) (lf 981880387217866798) (lf 13154189380) (lf 1946296333)) (node (lf 855784546461073558) (lf 8265042160611307880494) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733439179) (lf 111063492804644) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 120957687906324) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 963880284506996808) (lf 1062970472834891864) (lf 12282159239)) (node (lf 46734412161093) (lf 7084387493895012302902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1004418178778546244) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 93465468026916) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 900818886352863248) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057873101) (lf 972852292208590856) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293523) (lf 8707628905994274553894) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9463472261) (lf 107215269134352) (lf 120959432949816) (lf 9463472261)) (node (lf 1466419) (lf 864776895999770652) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 105012755988492) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 972880883000999948) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 107214463991860) (lf 1098986069003403332) (lf 5301723147)) (node (lf 103916399648923) (lf 7379517383576880857140) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135155916) (lf 1099000915765919782) (lf 123160135155916) (lf 123160135155916)) (node (lf 1056865) (lf 1540116) (lf 1056865) (lf 1056865))) (node (node (lf 6107127827) (lf 113262784577614) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 8855364996966898057270) (lf 1630279) (lf 1630279)) (node (lf 134156258156740) (lf 111063493050442) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326259) (lf 118753161838628) (lf 3326259) (lf 3326259))) (node (node (lf 303139) (lf 963872580610506768) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 963880277192114248) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 1062952875280138248) (lf 16175194347) (lf 16175194347)) (node (lf 3539291) (lf 8707809049979369701414) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 136352529055760) (lf 891820490975920196) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9150503880653881835548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 120959097995276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 14765096972) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1204243) (lf 1080963977066709046) (lf 13556842570) (lf 1204243)) (node (lf 106115557138589) (lf 9150449850652492824628) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585320401457315872) (lf 1004411580500721714) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3187075) (lf 13556596756) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305586188) (lf 1008923977362178134) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486466157489704943750) (lf 8855337977568157040698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 15839518828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440961) (lf 120959432949796) (lf 3440961) (lf 3440961))) (node (node (lf 15503581351) (lf 1117002666804314128) (lf 15503581351) (lf 15503581351)) (node (lf 990904631520952460) (lf 1008918473160163404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723048) (lf 120955406712840) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211625) (lf 103365502369834) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 120958224891954) (lf 155659)) (node (lf 8633913991695749628042) (lf 6862972507520915324956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 1117015860944044116) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131123) (lf 120955674591244) (lf 8121131123) (lf 8121131123))) (node (node (lf 10403029131) (lf 819750800632234030) (lf 1062968271932588120) (lf 10403029131)) (node (lf 1499191) (lf 7379535394676855488558) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 105014769303588) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711438235333197932) (lf 129749620129812) (lf 1711438235333197932) (lf 1711438235333197932))) (node (node (lf 10182981059645083369476) (lf 107215269298240) (lf 15838576744) (lf 10182981059645083369476)) (node (lf 17248559293) (lf 1008905279020630068) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 134153237332024) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 134148204068884) (lf 3277077) (lf 3277077))) (node (node (lf 516111) (lf 1116978477548142608) (lf 516111) (lf 516111)) (node (lf 110514207752328) (lf 927847081992372288) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941613) (lf 630578721601978376) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 115455700910116) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 8707836078174203740210) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 8855247889082935050268) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 909832137216704520) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706416615604) (lf 97865930522636) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 112710479093899) (lf 1080959579020197934) (lf 990907379896434756) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 9150503890549486485550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 115461539381284) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 882803388063301652) (lf 2056439) (lf 2056439))) (node (node (lf 14563942537) (lf 1080973874818842696) (lf 134155183489128) (lf 14563942537)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1099000917779185732) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 882803388063301668) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 1008905279020367888) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 9150593972437638709312) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080994218402152652) (lf 1098953083654012936) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3408215) (lf 107763280150566) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 113262784528400) (lf 120959835652152) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 900805693018800156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 105012756152332) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 1098981672567603212) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 1080962877555081268) (lf 118760544075846) (lf 13892706443)) (node (lf 102816351084699) (lf 7084387492795500675124) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510666272924) (lf 909832139498405930) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034753) (lf 13153894420) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1008919579315667022) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 8265105215404137693238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 14094426194) (lf 7986798631) (lf 7986798631)) (node (lf 3522871) (lf 134148203675684) (lf 3522871) (lf 3522871))) (node (node (lf 1368227) (lf 927847081589604368) (lf 1368227) (lf 1368227)) (node (lf 1495254455082844172) (lf 1117002666804412488) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16040943823) (lf 8707745983091911983112) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 1062940778773151782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205138888510980100) (lf 878301993364799516) (lf 107764756840516) (lf 9740205138888510980100)) (node (lf 31339638579237) (lf 1080949679992766492) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603593) (lf 12818087956) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200477912) (lf 972854492306014220) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5570207763) (lf 918836589504331834) (lf 990910678834020426) (lf 5570207763)) (node (lf 103916332548252) (lf 7896107282434980642868) (lf 103916332548252) (lf 103916332548252)) (node (lf 141302345474265) (lf 120959098306610) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293443) (lf 851988) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 1080983768276009050) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 1116994970223018042) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860028488) (lf 1004421478253002834) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3547567) (lf 909835981346619428) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 963883575726948368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 76968230027276) (lf 140753663541484) (lf 140753663541484)) (node (lf 3375473) (lf 7969876238833885413418) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 120958896980018) (lf 1204357)) (node (lf 7315169293) (lf 8264925057125391384604) (lf 7315169293) (lf 7315169293)) (node (lf 63228026183699) (lf 9150666042126304673878) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121131093) (lf 846767998806310924) (lf 8121131093) (lf 8121131093))) (node (node (lf 13624270987) (lf 878307492130979886) (lf 129754989428840) (lf 13624270987)) (node (lf 30239992635415) (lf 9150422825756193669166) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 12818251812) (lf 15101272265) (lf 15101272265)) (node (lf 208915800162412) (lf 945847186716147732) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 5838659603) (lf 1008911880586788928) (lf 8707836095766389784658) (lf 5838659603)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 129755191410796) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1062940778772611108) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 95663149137936) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 963875879145603136) (lf 1663051) (lf 1663051)) (node (lf 893035) (lf 9126969352) (lf 893035) (lf 893035)) (node (lf 3440975) (lf 1062968266563715108) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483101701) (lf 131952334995523) (lf 1540152) (lf 2483101701)) (node (lf 131403384971431) (lf 819740899725983772) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 945860934235734024) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 103363488710668) (lf 8121147447) (lf 8121147447))) (node (node (lf 112159649513604) (lf 864790088797028387) (lf 990910678431367236) (lf 112159649513604)) (node (lf 66524816023605) (lf 1008901980485746734) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191345281055680184474) (lf 129755190755364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 97863514603540) (lf 2023647) (lf 2023647))) (node (node (lf 14496743560) (lf 927853686511222860) (lf 14496743560) (lf 14496743560)) (node (lf 112713432342661) (lf 8855301946572114755638) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 945864786217418822) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 972875381952888868) (lf 3391789) (lf 3391789))) (node (node (lf 6509830161) (lf 900819985864507408) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 8043699260418551283784) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 97865662087176) (lf 1957999) (lf 1957999)) (node (lf 3178841) (lf 108862791794726) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9597689991) (lf 117660831105040) (lf 852024) (lf 9597689991)) (node (lf 102816485367955) (lf 8855337961075482624028) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441649815) (lf 891817738975625228) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621024313) (lf 990899679556829196) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 927837190347636870) (lf 878307492667850806) (lf 134153707094086) (lf 927837190347636870)) (node (lf 7010609527555859234970) (lf 7379562419573154644020) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 105014769811498) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 107759119400980) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 7600923351756606799930) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 14967046232) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 14765490212) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 1116998268757737488) (lf 1368103) (lf 1368103)) (node (lf 130306960629963) (lf 8855419050058031251528) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040714415) (lf 115457848393736) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 882798990016839722) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122439) (lf 900827138327379996) (lf 108864268468294) (lf 1122439)) (node (lf 64324987412517) (lf 9150666010240467468316) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882121) (lf 12818251796) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007723) (lf 1098999264753647628) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 1008908582051905594) (lf 9003074068540780544074) (lf 14161207443)) (node (lf 516151) (lf 7600977391653600460852) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 14966816824) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 120960372588564) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228684) (lf 1080987068958376032) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 57730333745221) (lf 9150666026733141884986) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 1099000919121363032) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 108858631045156) (lf 3293509) (lf 3293509))) (node (node (lf 3959808043) (lf 119852807913488) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339945998) (lf 963883575726997582) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 882782497342128140) (lf 7852679219) (lf 7852679219)) (node (lf 3482023) (lf 118758665027626) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 9002893911361545863218) (lf 1204359)) (node (lf 164933992218636) (lf 7084360458003596869660) (lf 164933992218636) (lf 164933992218636)) (node (lf 102158438020455122562727954) (lf 105012487421960) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852433461) (lf 765688906225369100) (lf 7852433461) (lf 7852433461))) (node (node (lf 7453250302387237781643) (lf 927848737299611694) (lf 111063828348996) (lf 7453250302387237781643)) (node (lf 93696104730988573316399126) (lf 9150449847353957941294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 107764957872164) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 93462246801428) (lf 1007727) (lf 1007727))) (node (node (lf 1499287) (lf 1116998271643877440) (lf 1098999269451268178) (lf 1499287)) (node (lf 1630403) (lf 9150566944242804670516) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 13154902084) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 11408850980) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 1116988373152940048) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 1116998268757901376) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 925805) (lf 891787497707962376) (lf 925805) (lf 925805)) (node (lf 3162451) (lf 134155183489060) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630618117) (lf 98966985670672) (lf 129754989428792) (lf 4630618117)) (node (lf 1974447) (lf 8264979100320919928860) (lf 1974447) (lf 1974447)) (node (lf 64327403610133) (lf 1062954524547579912) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 76972793724940) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 918833285130780707) (lf 120959433244740) (lf 1171471)) (node (lf 1531963) (lf 8855446057362144362542) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 122606687027238) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445859000902036996286) (lf 458772) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378259) (lf 1008918479804039244) (lf 1946378259) (lf 1946378259)) (node (lf 918844288368394372) (lf 8265042165009354391606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 1098987173548294214) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 1098976173398310948) (lf 3408175) (lf 3408175))) (node (node (lf 15100813469) (lf 1116992771199516688) (lf 15100813469) (lf 15100813469)) (node (lf 8634058123378647646346) (lf 927851480038883400) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 891816089439748104) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 118758396592166) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 123158389325840) (lf 129757136912440) (lf 11208351879)) (node (lf 133603213631667) (lf 7896125283639350624284) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 14966423564) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 891789699013197836) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224988445433233416) (lf 107214598209590) (lf 1098999268645961798) (lf 1224988445433233416)) (node (lf 9224227823600260169882) (lf 7896071253637961613364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 122607492333618) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 972886377069330452) (lf 17248952513) (lf 17248952513))) (node (node (lf 1286173) (lf 131952334995540) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 7527172404258653405242) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 852063) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 891820483057057828) (lf 3522875) (lf 3522875))) (node (node (lf 10847144907794593103878) (lf 963880277192015888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 9150666034429723279432) (lf 121509793800333) (lf 121509793800333)) (node (lf 70926084186217) (lf 129751499767816) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260771) (lf 882808892466692138) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13490004101) (lf 963877533110681628) (lf 1540200) (lf 13490004101)) (node (lf 64325255864341) (lf 810743596075876398) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769417) (lf 122608834625556) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315739) (lf 3758391316) (lf 16846315739) (lf 16846315739))) (node (node (lf 945853788618670227) (lf 1116994973108994106) (lf 134154512400466) (lf 945853788618670227)) (node (lf 1564855) (lf 8855355988668131672116) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 122608834625592) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 120960775290900) (lf 3375377) (lf 3375377))) (node (node (lf 990895282853224588) (lf 783712100156669968) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12101532535098123534344) (lf 7896107289032050409536) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726091) (lf 630578715964833800) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 120959835652132) (lf 3227975) (lf 3227975))) (node (node (lf 102816082649227) (lf 981902372551442448) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 1117005965339295822) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 1062926485121302540) (lf 16443662547) (lf 16443662547)) (node (lf 3309941) (lf 134151828045866) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p35259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf416c42d785fa0b5a0f7c1cf03dd08360e8820ca27b025489e426383a6098a133c1d304cd10b6191842c884f0c8c2134365863e0d92234c4df08d1119e26f846688cb137c23242a785fe0a9a155c2ff055509ae0e9826a84cb074c132426983a609a2107c1d1041d0d9e18f836686c70c7c1b1435f863e0d7a1b0c31f06c10ef619083bc877f0c841df442b864610aa230c4df08c1118e26f846286230bec18844f989b613e2919c5cb228512f626e84bc8973137425c44b789ba12da25dc4dd0975402e190900a89ef136c27b44f589b613d227dc4db09f542b618f90aca3ff0c8c8ff51ef83a247ba8b7c4df22dd05fe0e9817ea2f70bfc8bd47218e420642918c043066148be28c86288f6b1f543da474b90161d2a916c05f03591ffe31083310eee1ffa915c0ed1bd53ed67498fb4a45308ac04a820aa44f1c443ff52258ab219a23f3c5430fcd42b6033855b06cd3ec606880cd005d0cc618a83309deb0bfc320811f055513a626986d509d13a5e74b8ed1886210fc21d8ed09d2f3a5c21c84351da53a5e77a8441215910a619184289d273a4c74b84411f613a4e21c84351d25488e0a18160a44310e485750b1888210e4858521f8d9a135c90e840f0f7e1f04413881b0f961ebc8e6818308951c763b7871ca41706e4905521d829219f420784a2a437080416c51f9a3f23d9a90cc47b08e22e82276c4d309d90d0e0248342a42f137c26d849ca42b17242e38528a4270bfc08f82a6a423134c36691cd0cb6483e3e78809901620225d4c4d3036613a25d1cb9d1746103c5d4520d84520822844cedb217a10cc85a4fc99e16430c21b911e9bd70c54021810f1bd60cc2214c60b08513ed674e8fc9086e3ed26bacc8b1aea10dc6974ecb9d96422421b9072885303f4214520b89a61b542749197227d0d16025834485b70bf416d5209832606740985207833606a40985205a3f6480e0dd819d02f54806135802f03fe055c16e51ff89ba137c21251fd8ab2155435f424d839a09328fdc1bb026147e674584371f1947de1918428a3eb152c029856b23e701c48acc7e90df71f2437d473da2b21cf28f8c0c3044d0b7617e82dca3df162c04e820ca3db1b0c30c8690a3d714c42b551e98baa174429444fd8dba13f28f3c9d9014e292a8f2ca0b014e29d28f1c37b0a620cc28f0c6af0d4a19ba8efc6c50d2147760908464a3b700fc8ecc53706651dde3e48776a3af064c0ce8138a3ab45a408747118f921c428e9c5410c5137ae3bc87138ec21c4a6f1cde31bd610d46e651d18a2e146434451cf8a1e144434451cd88f613a28e5c2fb0dc2071418847b389ae1e4c3cc88270fee1bfc3d980e1030611328e4c6e109f5471e2df82f9018608928e2c5e52387206440d87f086171b1c17981b9061547062df859f0bc946fe26986d109d546f637091bc8e87204c3a151bd89b6071427e413b827642a429d9112827714d429b90aa826f04dc0ca813aa37703f4216429b85ee0a6a89ac2f3226946e601c832ea36f10845fc51b589be04a4017814b035946ce3b191b1904e1cf28d7c7cd0e2f206c38b51ad838246ae0908138817b45643c940b98172005405e51a981260ef28cfd1a72152467c84f51a7a34e0f1c1e28e6aa34f43a41e58e60a34b377c1e28dd4a347062407051a1828a12928cfc3c9078a394a203c4e101aa101a8cec093077d466e6e58ddf0796362a8ccce6722160f2c85251978ed61f4e3ea87d2a32b047c0e08138a32719f40a482c0a3230bf434285c70d7d463e26e82fd0d0e1afa0bfc60b01fa099a0bec17d032605fa8c6c53303a9462e2a88055069d462603791878e4e1be640a86f8a30b014c0384671838e1c943b887e503aa0cc430d856a8cdb19c4353866ca3071b9c3b85181808e02da8bfc1bb026945f60b780b2a2f7192c09582aa8f131e244098770a2f300a400a8342a2ef14ec0218441066545d62928511068b0f7c1a251738c121a1c1345171887203bc088516f8c9604ac232516d83660644274871f104e1f2a8b5c31b0bea03bc20f51698e521c3e3f6870ea2cf012c1a051658e92209c4025163812202ca3d2c4db09f91cbe190858b013a0ef2002c54d000a15ac3d2872e880f175c203516189c2175c205433f863a0cfa8afc11f0261457627084068e671ccc3c0c7c90f01456e35185e7104a456641387eea2af204c3c4477b863a0d12373c6e70ef5001600280010a9a077a8aac77b0f4b204c3f2478d863a1e3239ac8130e691d5609081ac8deb1bd43aa46ed8dda1e928a9c54b06991f9e1ee83448dd71bac3f3477d8dd61df23a2c31d06851cc639888150e891e362a283448de31bc43c651518d96197a8a7c8130e5d45362a6856aa2970394382c7d10b6b1fdc3824129824a04a401745b18b6a143c2d85149824e048c0175147823a046c01751458186038a1e6c5a501560f328a1c4dd0752101a0c7c18f031219ec161869322831d5c4138816a27f0bcc1854631814e036a315c6310a2218aa89ec1cf046a081a805c14d02a20efa796cf2d2015405681b901504de3d4a80cce2d1c0e09dc7274f2d9e5a3d7413790189e5b09cc13e8f2ca0173d048058277208144ee02f8063035944de0259136a27310bc77b4d7fa27235fc01980371bdd35fe89c8d93007a35fa89cc035007601046c0513787aa0d1289ac1b90611) (ReplayFast.packedGroup 6 0x160410452d9864e427a95dc5450e891d5626f8754963f1b249724ad593662b5495d92dd0dba06fc96c8ae7036a13ec26284c116022c7c36486790b4a4b9689f92e38d261ff43b252e1836a02ac95252dd93664b7459152df83ee0b0a96ed2d915ce4b6e0db9260a5b3090c56a52d58f621132936c48d23552b564d98b25257649b40da8ad515cd49b659286c50b3e4b549368ae6a5ab4b54592527982a249e296bc1b924c1494e92985e4a5ab4aec56ac2e315aa4944969c23d15094b460e184faa59f012c19f52cd83124a92965c1d525931cb43bc52c78e0a13b2962c0c303ee03848e392c3a3621bfa960c1a50261129633e839909494afe8a482aca57b032c1fc52bb94620bc411e824313662a1459281af014e4ae606185bf0d8a4ade2cf91f0a56b06c493052b38d0e12f209fc13f02c1498e0d980a7237e498c3e881890b6a0382958c4d109754abe1a492ad8c72046422652ab823e0aaa954c0c507f20dd42f352a781864a9689f926701c10986340815304c20b7a951d2570bc94a8638b8720a53f1a4c94ec71d1045388e10b8e22a537052433e82c29c4b389410b9002a533058c94bc71901c14a560a484a4a52702fc06d523f832e48fa948c11f05594a3e91d84eaa347468c0b1528d8b9a17ba945c54306794a26933913ea50f1b2489f5285837e131427d528382a212ea940c5bd07ed49fe2ad8364a4fb19e4252526da27e1d949368768a4f71e1c4105279875212ea931c1b324c549de1d48406a4eb06dc06285bd0bca1fe43e987070f3613b407183f908d601ac1a3838ca4df1b1493791bea4a319ec41685bf03ee1fbc8d8875724a208920c7c67b0d26063c40b91b1044949ce0ad8687097517a61a884048bc717a434d85e2a4e306c4935526f8f9a1f44936c7fd0fea49a2935c6d3227d49a6349869f0bc9499e383876aa4cb1b5489f5263a37e46be8d78162a4c31b5489f919709d5497e3fa85e6a4bb050c0b1525b8b7a49661a483f8a4af1db43fd52558386125c3d25253a49613b21bfc34906fd49460c482c2a49f051433c840f09454936275924b8fa61fe2384c70901c549262e282268e3316d438c52478dda1dd2922c6790945490e1e38f60a483470c349523f834a04e291ec4ed24771a4c91cc7fd0f9948de8df92358e0a038a90fc7770e3d48761f683e90752132a90dc7df0f95484604a809d22b9452e0db80ab229613aa02cc05700b206b2906c6ef0e3d480639c821ea3eb06443f151f181c21794384c7090ff5478e2e584088fff14ec3ff51db8fda142a8ecc5cb0bdd47361a884668fef19e43fb51c9818a038a8e0c0fd0c1609a210dc737043546e634885350d2546860e992008ce314ec338516d89a645b28c6c635243d45f623d9210a2a70dd48fa50899d2e4222417c6cd239920b636291c08c6306bc318482b89aa4872414c3012435209e1e591da903700e48f14819839e483240ac2f923e1204e26d91c890170c548ec4803862a46e23fbc4d523411f5618b91528f93071c8c647c5808e45f2125c1cd0495089617c822483fb072c0fe43a786320e9a3b7c1b5228913ae26984ea86970c5c1a5434f862e0d3a14ec2f7053907860e481e083bb07240ee41df8392077a113c2f9044d088e17c822287470c641d1429f85ee0a7a0eac1c703a9093e0e6824e86130bcc184430785e60c1a182c2f306090cbe18a832e865b0c541964333862a0cca20ec31b08390d3618b834c88330c6c20c441b8636106a252c4d509490fde26c83f689431354250476d8ede1db23afc76f0ebd1d3e3b7874e8e831dbc3a047098ede1c220c8c7d503211eb63ea87ac8e371f5438d47918faa1e423cdc7d50f351e1e3ea87c48e0f1f5438347618faa1e1a008c76100211cb63b0872c8dfb1d8437e47478ec21d1a377c7c90ddd1ef63e487bc8f4f1f243d347f58fee1fd23ccc7f70f311ce63fb87388f57202c3d547b190161ec23c2c80b0f091ff640d88188f83206c3e0478f90361e3a3acc81b0eb11cde40d87368fbf209c3ef46f3904e1bca3dfc8270f7d1e4e41387928eaf209c3ab4749904e1d223f6c7ed0ff91eee3f687ba8ea71fb43a9478b90061e2a3dcc8150f711d4640a87508fb3204c3ec46e590261b923cfc8130f3d1a8e41786a2904b20a435147e3905a1a8a3f0c82b0d451f7e41286a28a171f7c28547dd8fba142a3edc7db0a151f663ec850a8e471f8c285471f8fc2142a0c8c72303211bce38f819080231bcc00846ef8dde0042374c6e900211b96372801085830bd416042c385ea0b0a251c4d50945112e26b844a889b135c22643f589b20fd21fcc4d907f10e8618c83a0874b0c641d2439f86320e7a20fc31b083d139626984e489cf134c2735139887a44e2914c1d124511f9e18e87e689d306e42744343863a0d0a27ec4db09f90d1618e8344a3bb137c8ee51bf836e46fa89ac6d5226946ee30591baa33b0c848ce5177862a45da8b9c1d322e5464e17a9192a3530c848d4518b862e462a8bac04b22e9459e18e916684770c0411d440b89c2102a103c1d1040d082e0e8820a841307441045137864244da1a0c31d068112d626e84b4867b0c7419e43c186420f021ddc32107750ee619083b8880b1384202440389c2100a204c4e108110aa617f82a8855b0bfc15642af85fe0aba212c32308490b7e17e82de85b3)) (q (ReplayFast.packedGroup 6 0x11ac23382ff06021dec0098017009207bc60f8c2d0a3247dc61b844908662f8a61dccc327c230ec0d38199067a0e24098541f8af20e8a61dc1f118754fbe00b877aa7c301ac9f7406f80de330a97bc53325ee1f22675d18700e1329e26c80cb032131a61038cc8988f082466446ef81da09d49f0406fa83a0bf435e81ab05fe0c043bd833d0026005400b80310092012c0f785170a321524107806f08120ef2037c2fd05fe09ac3778c47063202246408c311a620da4654805305fa0bfc13581c700de1b9c372834f01de03b422391f719d501be37b80ab00dd311e6678211194d1bbe6348c4518ae313462c8c1d188e312c18b81cd04ea03b4029808b0f921bbc395541d85fe0c04a0dc55b00ce07baa0cc04104f64f82a0bc517003a07baa0ac57f2339504e1c28342a8231cb40ea434b8a960d2aa07c4a723395036227940b80ba0d92a04c08b0af20e92a03c175280b0bf417d82eca807194421f8620a80315141a253ff87c21dea9fec5ff0c4d4fee020810ea7f30bf417f93f781fa182c13553f58afe16aa1a0c04906814fce025877aa7e30f841a053ef834e066409853ed85fa0c049f153eb85fa0c0496e5227821e489c31053e98c0209929f3c5ff0c5d4f9617e82fb05d14f8e0488206a7c3043c8b487c8a7bf150c1ee833ca7bb0dd42a58053069d4f6e2a28342a7b301049e653d7a2d207529eac36d0a9647aa9e9c5ef06020bec12253d18a8a4f3e1c48342a79b47540ea53cb8e22043a9e4c2f50cf61f7a9e3c6d3254b06d495253c58a320d8c211c42308d118163048604a78719ec34953c19d7e416c1408f4484b7096c07f85ff05114efe2a29166a77b18d423b865aa77716fc2f353b98dca4ede385810ea5fb032c97e53b5812e02341f4535b836e03149ad84eca7670ddc8f553b1806e14f413e93af80e24eb68c381d4a757056c34384b8a6a71b1c9a953a9a4ce0c229d3c1430cf60b02409c1c510254e961cc90e4a7471b549cf53a1836e4c5a9cfc1b709d90a7631c811905394e760fb92e8a7371d64412428b8c1a0a2a9ccc53f06614e5e8a4802f04a60aaa8d7d1af09d92cae594856516552fc62cf85a517e14e569ca90630caa44ca9cac6510cb241929c9c59f0d2d4e460958468a71f19e4947538d8c6a197a9c5c14b02ed03de07d80f703594e260a782e502ed4e1e33c91dea5cb1b2433c92e4a70b0bf40a781aca707130427d4ad581a6172c56a5381829e0b721d7c151075e12ea9bfc1e304754cae10585cf26554df62eb937b81aa10229a4c11926914de60fb929aa4cb06e40fb867d0292499416187590ec94dde0489374a66f4cdc19753758b02082a9b9c67d25294dc615889bea6df1804316536d833e48a416e53398cfa4ce2984c7df2611468e0d791a2a6d703140d79369a5d64d9e38280e0a6231b440db9310a6cb011c059535fa6be0554131535f82fe4d7c13253638b1208329b0c6790d254d7e30484b8a2e71abc8b982aaa6bb030c384882ca6b70fdc3ccc7990fa14d661249192a69f04649a753578256119a9aac12108cd4d4e2769351a4721a429a7c4d705ea18e4124829b0e9e1a8a0c7c1f7031d4a3e363928ea69b0c8c19084b6a67307dc8e3933905854d2e0a7817aa69318e414d534187524d029a3c61f020e3c2a9a2c6c5035e167c9a1c0a723e14b5696a8796a6831a94354933f8976067c8ae4b718cf619e45b8533da53a058a99dc71b0eb94ce63ac873ea53f050c33d929f02c549be2cf926e8fb701442a6920c8de31bac3ed413f87f20fdc2a586f107490406080813ea66f15ac99ac6eb0ee54b9e0df92e6a667125c27b533180961f9a997d23909d94cb6024833ea657162c8ae53298aae0d92993c6dd24a94b4e38b8162a4c3125c8de4b25823e04d2591c327259e41a2589c50f0a3e18b2584d24110592c060dd817a95cf1ec43e74ad586aa1022542c2131fc128c60fa82dc936728c44d98ad516262b9c0da86c925a6028495392a5150a0314584840724c22c8c0df8b0109f61b74592859f21024c6e1ed85b096032c4c57389b3036a1b2496980a1254a031458492a7150a101c9308b23072e44fc3b58791146213141e68b00a5a72c4c57389b3036a28c456a92611c8a2c8c055931b16012c4e51881bd26524b4c59186e1237a13ec26284c116022c4c31585a5264e3bc48898441087242a487e804b22ea0cfc2448424a65328c40de89b325a62c8c37084fb098a2c0405585a51cd64c9e12185b0a5a74c9c4d9930725a54c9635885eea62b064c1884a31936628c40538ad5262a2b9c72280b9264a4c9e1218b24a64b2b544d980a71c8a4c5457392630b3e2c8c84086e1038a4c8e1f184faa6431c14977531f8f821f3298ec1bf098a4b9a98dcad5098a41f298cd13f02c61c6c3b55317818a038298ac9b3035e4a1c3b591a38e361c1c8d15313a5920cc2988c5bd018a47c2987c12108d14c3639e85e4a617052c0a6802e8f2b1f043ca53098fde1792983c6d1036e46fc97cc5bf01861f2c3e891b10b6a1fd48e392f901c14c1636492e0a6071e4c1fb53018c861afa97fc39925fb17141fb46058c0a1afa97dc5c504494be610a85e4a5ef15ac97ac6eb0e4d4bce2fb87d88de31bc438f52f1818616fc8f852ef81860382976c2ad0d6a08ea975c6c709d54ba60a1867b05854b9e36e84faa5bb) (q (ReplayFast.packedGroup 6 0x15de2f886010aed32d617e82ff04da0a0413286011ad115de18a806f03921c94395879f0fb21ddc20f85770af20ccc24f8d7d1a960f0ca0a4ca387b6505264fc72d0f91309e1ba918480df32a46618c2700de316c616c21119a101be6548c2d1986309c03783e11ac6084c6684c31a2b215a2617c6590ad530b666181f11862347c6618ca91aba14cc03783c3283a30b419787790e5a330c6188ca91aba30bc3e44c31998607c4654803718611ab635e86ad27a5325e2a58568991f17fc8fb4c6f83aa4b241974c3f84fa07523eac0390fa930b61b6837b185930ee28b85b2984f0bf417f830103970824a0b820680df01bc0e58c25984a14cc2988c9e984b34ac29f8cb483973574661806f18de072c617941d0d5a0bfc35c8301184a193c3348541184e346466d8ca306ea145c614805b03dd309e02281d518421c9c3758c2706f633642b74c27a83a0bfc1809425185a159c02d85db192d3096661806f18de072c6178c3f184a01140ea87270dd6309c1bd941d05fe0c0461d85490a9607bc67e804f276130ee1bd91eb0ca63402613c1cb185e31bc02281d50e4e1baca0e82ff06025094613805b03de143428b8c3b0bb616ba61dc5670ad2194c1b68cfc984f1834a0e8c2d184e3082612ccc300de309461d81d4984b330ca0e806f1a32152c39386eb191e30942b34c8f8e4e1bac661941d00de34642a582ff0602176c612856b06ea30a402d8c8f03dd328ea0e8d190a9632ec2d587270bb61bac2b34c3f998601bca0e8c3f1945336e661941d00de34642a58cbb0e4e1bac2b48cd98bb616c265dc2ff0602075401b8c290b66016c66c4ca3998601bc6378c2f19461fac39681d5008a010463d4ca3998601bca0e8ca31a32152c2b48cc300de072c69685db195f1504313851f0b5530ee01b8c3a9947330c03781cb283a328c66d8d3e991f14346474ca3998601bc6178c6f008a075439586fb230a07c46184c9783de323e28b85aa98df072c64f8c8f196a31bca0e8ca3192e336c65d865327a931bea0e8ca3196a0db43f48777195e31ba66ec57f2351336e2a0862719af147c2d94caf80860cc421b8441195e32ec2ff8cb78a82189a647c64f283a328c65a8c8f1a61324e0af84d0991f00e48a94c89894e109263ec6ad0d7219a2620c441245530860228c2103a9309e6208653184d31d632989b298d701049d74c4786ea30f602993ae985f30bc13682fd05f60ba464d4c2f84da30bc13793e519e930be68482fd05f60ba46704c238c9e18aa0e5cc23039632a41368d0904ee09f466e41cb984650740e58d191a56327c2a581f118520dd401b81d50e4e1bac2b58c258ca633e22c9d2f50acd072e61181cb19b630f42c98cb7008a342c0ea865318431c9c37593d48b2730f42c98ca88397308c6ae8315283a072c6518ce51a7a071c02293f91a6e17d421a81d50e4a1cac3bb881b101650942ca87d883970db461293f9039632dc6b98045086a19c698981d483974fe41b6854b062a0bf417f83010b2632bc2fa84350ce207bc28b851904d600941078c6f191e010c0e58577243e0cc2338c36d062a0bf417f8301009e007400f805b04d6308428f881b041e1dc464781cb2841164e02281c706da152c18a81d50ce21cac39387770dd60cc419793d50ad218442c987d89847507417e82ff185e35746358c4704da3094611801f00b609ac3008d2d1a7e310465d803918ea0752611cc4704da309466b93f904da50746448c23194634dc6498c7c991332dc6b98c89192701143e484372625308e17e82ff060207bc28c826b01ce145c9fc826d184632bc6378c69886e37aa611c0450f9231d46114c25a83a338c6728c93008a30943e44c4785fa0c046848c9319e231a428b8213188d309663a81f1184931a617e82ff060207bc00e821318d1342617e82ff060209941318519003e07ba66bc2fd05fe34b4671860104ca0a0c6884c6ba83a30fe61f8d1906ea30ea61fd41d06da0dec9f04c2f985e34ac61eccb51af607c461e941d1a760dbc0228c3f1a8e0f1440187790e5a07541378d08987f333c1098cd6985f31ac6178d48987707c46144c2f985e07c461f4c2fa84630ec0f88c2e9877333c0f88c3aa8470e5ca115425a83a0bfc18085490a9607bc02d8c2ca8471acc17e86bd05fe0c0461185170b1a07bc00e8206a7c307c46164c2385fa0c04109820903e2308a6a4cc6b1a6307c46104c6b98d6336ea0e8d3098d731ac6544cd98a2e07ba63ac03919b131ae68f8c7506ea31ac4014c758a960dd418082fb0ee61bac2b485db048931ae01b8c6b1ac633643e48275042631d266cc3751993014c6754c6b9992333c6a483c727da31aa667c2fd0602162c04e820e99930f2c1e28cc90122027462c4cc985fa0c0410347d58ef21bf4038406f9986507417e82ff060201bc286852b0a1e14442a2854303de013c00e801f00b6083c9f094230faa32ec6be821319b51f5617e82ff04d60c0410787d5192633241098cf08fab34c46ae83170bee07341b482fd0602083c2a594250dce1f64a1087d519b20fbc2ba83bd199d50963928ca9006e09dc3e454218a960c5ca105423998601bc18082ff0a1a07bc009833ea8431b9c3ec87d50af215dc1f783bd1a914f8661f8c211877084c6114c378de215aa60fd2f50ad101be661806f27c230ec35c941d034e) (ReplayFast.packedGroup 6 0x3234198520f87121aac35b93d1241d331e2a5854d086e10e466093d1198d339e6398ce719ff010463f4ce798e61adc2a586ab240e1ee4673808318fe1bbc90b86691a8e4f4469c8437198132fe26f84e119fe42b465f53b9808a19c263fc4df09c231fa9d9c09104154ebe85681f2a737020c1c753918a86012c9f8531980961d123eac7d510054c4e13382dea5f703cc2fc8746a59b4cd48f552cb86ee4ecc99a832ea58f17d4310527f8a8235c292fc37b100548ae2a68568994b16041064c8d86f60db41bb8d35186a1ee46ab4c7f8a9a152c64690ad1949105e37284170fb131ce26f84e10a9a152c63990ad18fd483e33492168f73137c27087b89a8303140db8d1ba58e038a660c4df09c215342a58cc1215a346a663c4df09c2331c8568d40a3ab16042d651a9a49617928b8c49b0c551f8632d88090fc143d626d84dd07c613321a6c0550aa20d32870c04b0a864ffa7bcd20f0cc13dbe26f84e11edd30ee2868c3a9edf01741c283609bdb0f1c1994deb802e109a6c6c51904cd362604e858b078135f6300826881930f4406443bb803a02ca064c4dd09c20eec1dc80150a1e1dea063c0c701921b926bdc2c505d135e626f84dd1a7d35ce15582ad04aa07ac2944d718c0218ba6b4c0cb25f51ee61c38d248907120c3dc87729ac71b4c2de81b51a920c226aec6d1237e353e92585e69a9719f49cd93589a93497c3b44d478bfe47fa69fc323237534f614081d49a6315fc1dc4d2989b613742634d2580ba0d8268cc6c70d2d344e0548cf9835e1b14966931899df1a1c0ad82dc99c7019c93f482f89a6185c4178ce1a41e197a66bc6d70cdd335699a8568993f14bca014c87857e08320efc05503bd319e2c08c6698f7147c1064c77842e368a636c6b50bdd319e162820c8e1716042d9433b8afe0ef219cc58b077d00c602580490a8a150c19d833900621c2c63384391cd9319e38584391f161c2c21c82172225318627884d098b3131c0a884d098af131c2688c4f82a212f2400c00900e100c662780310e171c2c6fc47a98a9a01440ef470b9de2085c742450b84ee3aca20fc0890aea315a018c50f0a5614340188017002a004c62c870b1b4617d4077831b038e0a044008d910f52107420f8447093e0d941df8d871b12152c2ba850b1b1a1c3c8b8815f099d1ea61408c9f0f51200610b8dde8e1703bc295880118ce3184287850d1e6a09e43854c278a960dd4029834c8e17316c385879f184d319e2958c670a2231b4136827f04d23d347a08215058a3c6a636c50d0a56319c077850f189a309e2fa80ef083a107c223849f06ca0efc087870d0df231b46138f7898db31b41ba8f7098db2ecc8c283c91edd319e0778c6185024f32400c0ef18c24f346308c670bea200431086531c09319e63080ef190d3186140827f1c09316662c8c6098cb152c1ba856a98c303bc70994191c85316688982171f15315e1e483a2989f3bbc6278c55a2663e8c10b8e7a989f143c295850d0062313c7d08ded1cf20a0462b85f501de00c400a8013083a107c223849f06ca0efc87090f500a6022462a4c4f989e39a262bd4110f51315614081c701de0c6c9dc4c4f842e3e1a626cc870f51312e0908462988b0f2c1974c298c964e42612c35f06ce01741ca4c1d807a00dc6c247318a7e15de02281d483f332a42bb81f919c6315463d804104ea03b460e8d29188a1cc43928c2503a91cc603781ab06020bec8a78743049a14142f885f903c23494027805100aa30a468c8047070e113c122842523ee0d849198ce08a03312c39281d50a0213fc126873103b9312e8a7874319ad31162bb8ce300de0a4467c4c1d88d6069c0cc813483f3344c654857700de069c0cc80450a7e31dc6268c4504ea03b40fc8c4b189e0a440ea8725229e1d0c12685050be217e40f08c61009e014402a8c1d18ae04d417e8301070e113c1b291f70a2e009410741f984ea07e4698424ba50e1bcc3b141f981da09d429f8045086e10f42208c6118ce319463685ff189e01bc14881d50e4a453c3a19157049a092c283850503ba07840fc804f00a2015460e8c57070e113c1b0842507de127c25383a718b131de17e82fb19de335463b94071af131de69e806f0a9a14fc0228c77052209bc0ea8725229e1d0c0ee81e1001207dc1254d3d8a7e011413a80ed03aa1cac388940502be042269dc1b1263133569f682fd05f633540ba82ec9a6314fc0228d309a6f14fc02292ca99df0bb40ba8cee9a63075407691d49a5b4f5c0884ca7994e1f8a695c5410c5d347e07681089a230a4415d4d0f8a820f6c685c57f0b6534262a093e690231db44084d0187b2503a3a3c24f0e8e1c8a67ec6cf0cbe20443b6830899eb1de4389810a99e3143c66cc51f0c4d335e0ee8505049933463bc8c878e26043a2bbcca9184a335c2bb93f9190e35c466c804519a133669fc8d71086e03bc0228cd92799339600b8ce1804a02da66dc01d016d336617e82ff04da09ec13286011a1d33461408cd099af15dc6954cd183aa10e407791d4998701440364cbb889a0d1c2044cb58a22335a640c37b00e115de6408d1f008a4fe465a87c90e561c442bb84411a9e316e077810e8aef316c2bb93ed19a115de02287c927f2353c39587770e2201bc2a682fd05fe03bc21b81110666057c1e1857704d602d600b80250169)))) (q (q (ReplayFast.packedGroup 6 0x6b2345c68b0fbd515609582ac8ec31d843fc54539bbe443c1ba90d4a8a342a41b790d4a89f06dc23f84ed0e0a03720efc55103bd51368218db906de412aa25cfed1fe60dbc6da437386e6434aa15c0f9285551263e08764a88f051499e9360a88b0b141444167820e05960b2818102cd510e40b868ea88312f4265543f858a0bb24dac9b505662692a1ecc11173a0ad45a5543b87be0cfa7bdcf7b1d0609e47985427811e509aa1cc17507c950de0a6815705dd50d62cf8be89ef31b347bc54339f063d841bc8da2a863056c16f4f7f9efe3e72a17d42f061150866d194211ec150be408866099c3186467084ec905f18dc417542d80ca115c1b2542b858e09a29a7c67b269d0eee00983baa85309cc79a542782d202caa12c3c5100536861e28da087ef0f241fb5423891a4d52a10c36f1ee1505e165820c9c670d242264dfd9cf637f413c8e32a82b05d405c541189d2465c89a540f8ca644b2a03c02501653de623f8f7909d950160f182aca807078c94853ff8c6e19827bfcf67078a3dfa90fd21f22ed4fe60a782daa7e320243f94237846e17629f7c091016d4f9e07a8266a7cb01741b153e18bee03b41274cd599aa0cba9ebc14b01fd4bee18d92faa59714c496546718a6219c2417c6c3105d1bbe02086ee984314c46104c6b84f631aa9c9c6c527254a9e0da92a6a31b11d48c64c3d808230f29e9c5410b5937b601f8deca6af070409852ff81964bfa252c149094907a629f9356824f049c0f44c1d808a3072211c64308454e0e0df9382875f130c1d753cd83624a1a9e2c1b325d549b60e1926ca4f3130c93c48298d0a20a2413c315104d206e18a881aa6af011419752a98a9615347db525f83a6074490bc2e905e2053c16f520f8a62497a8ddc379087a0cc287ac4a7077d15de2988576a047192c9ab4d1184de3442417c47b105d3b9631b829a9d6f13049734eb182a212e26e4c1bf09ed36be13d827f1b5d35fe03283609aef06740ca81789aeb007c09293c49adf160c1e04d4d8aa60d8a69ec061035907a60f482ac9a1b11047834d079a7a341c6868375214d341e6838dca9a7b34f46838dc89a7b343484d4d3986da3dc2697d0d706da444263bcd8b18ee377a285c50b04ea0a04815450b8a163bca696cd2d04ee09d47724d2d9d620a048114d279a4e40cc1408eb69a4f09dc13a8f0e9a1b0dec1b790d29a0f37741b68dd099f718141344cf78b7a03143b587690e0e1e6c3fa92a901c533ce7768f850502443266fc5cf0a51332e25f83a9268213ec0c9819709761ac48ae4cc58b3e1b142f24cb3818a16f41fc4cb1838a1b8427c4cad8c02189a650c09b095e0efa64cc0910419318e0de83108f5b05143d64c518366058261ac1b725d51eb60d98162873b109c28893ee83370e241ce41118bee0932064c0c903e23312064c0c90335042e0208d2c8193042c6918d3902220dd464280c9195a33fc6824111a7a230d2085cc8502221eb469c836d0a62032402180ef06621de4389872d187a042c26d84dd02be132c6594111822234e41b685310f7232640228c51190a032419887730dd6085c10885691a1a332c2ed8c478a8247523d6c1111a8e318c6838c85007634e41b6853101920cc43bc872d0076311a088cd3906da14c46a38111190a032402183310ef21cb43d68c47996230f613d81d48f5b04446a38d068223321408887ad008634e41b6853101920cc43b986eb0f7215ac2b4864f0bb630e461e4c4384f633da61ecd3906da14c402180c906621de43968cb903aa09ec6864c398a82474c28f85ac82231eb469c836d0a6209b464280c9008603bc19887790e261cb408881d502be32e487a8cb28f5b34e41b68531198a1eb4642804306621de43968cad03aa09ec13a821319be332c67b82c51857024411482068f5b032464244e1858a0bba1cec4df09ba47fc2138511068b005c3a240c981920d141ce84e104f633ec6a384371a0d13861ce8345008214cc0648d3909c21eb46238c2a8f5b351c0208533086e0db461e8c3889c30e746a383450a6634e426d84df09c210f421b8d6f1842193c22144e18192348a221c08309390e761a280c909be13741ce8d2f050210e46938323237634bc35586b7051219a463a8cfa873b0d140208533019234e43dc84db09be13742708441087a35d46bb83232376109c8ff8cf301ce00942f8851f04ea0f046a68c210c9e12741ce808318850e7629981c7062e014c0ea87250dce1b943ec839d184d0d1606483451942110465e4345868a351c6584345819210dc65041038c9e454a064c0c90a2247fc2a28d53087235b2064c0c9279e355c21f84331aa6351c6b640c99a72356c1a28c351afe03241928cad00a60dd418b87b9038e14cc8c291530dee1bf437c864f0dce1fac3938c27069e15a40ea84710c6a1b2c136828104f6040c32f86e5101e1eb422184110fb20e743158d4c8f03309c3c0872a9a73138426f8cc5215a34d267fc53304f650640048c6a99cf307c0ea4cbf808234f2087c0ef0866043a643c4390c4131fe3a181cd0fb2093c2b88c868f7332142a6854b0f7231fc13d8cbe833706a40cd8138998f007c133470d8df21c32660c04101de4f32639c083027119c602283770ce11ee60d4819b026a481c6738d790a961ee469c8c73198e33fc07784ff021e1c3c3ba920f1982) (ReplayFast.packedGroup 6 0x3f9e7ac8e4b04223f9a92bd1ef07cd448e2a183429f2708447f04c6f8a7e01146374f0fa24610dc7874e879d0e3e4c7484e87886a11047434e71808601147424e259c4a39c287dd0fb219a0dd46eb4ffd9c463ff28d4c6d123525192926c6d1249a17928c4d2572a5d08de2aa82369c4746241098e22a313382c10a8f1e9fb714cc1ba8053231139067a68e4104223f6aa96c2151e3938967128f23042a3832801c215042e3c7a738d0031ce208447cb4d8fa4ae49aa6c3cd8706da363a92bd2572a59507e045941eaabf10cc88f555d887e10c477b520d80aa4832aadcf8d1d1610e47cf55598a763e8a760cebd1d8a10d47604c6981de31a2aabc5370a623e82aaac5330a7214fc86255539f120f147be5551aaa2110421b905caaa3412421c9044aa9f01540e4808b24193e4e21b8f929ec73d8c74084391ed92f462388bd0aa9b4c3c24e547ba08636e41bd90569b6b51ec6da554b9b8241fc1bd9068a01308448044e25842638928c4c0372312075209cd147027155261b2806502711ffe02184410ffd4dc63059370aa8f14e40ea52718a6631aa6a4c6d31a9249c2aa2c4912355550e0a18d3aaa0354048a35541826204dc090849caa7f418c10b8f4aaa7b392c10b8f589fd339347f482111eb554ee07b8426aa73006401380baaa6f519c2b28d4eaa6b15942f355339dee10d476a5531828a3142a97c6d3061154b636985e4a497492c2f1552b86de397aa94c1cf03e5494e3689252aa4f153497b4d73a99235ca338c43b0ce152d618f831d07194e3633c814509454d3e0aa92b0964f0f1c826474f8d861864a9384d90e9e2c9c23b8b55269e2cb2593c63509b21b0c9c6880f100a1ed49e48b55296a2c9aa93cb57165e4d3c5c85525a69226da5adc61f26a51d3e5ad874f166533863668ce0a93b04f4a4e474f8cf60bd431b82b304921a8c3a7875f05833b940c382c0aa47185c23d9352a9bb5374974552189824a0aa8fc6192a3b1b0c0da82b7060a20449c6551b891a04d2a8cd0570ca2416aa74d053220e194c881522d8ffa1a3235dc6bd0d7653a491681ee81bb1c6406e537181fa10aa546d0ab21ae0dbc6f04a79856e0ad453c49b585622a324d0c9a1136a275a4d0d371056e0ad44d05371a6e226caa71c25129c60b6aa17c637056a50ba7bcc1b71ef1545e0df87a4937719849ff86351375438e8519105078a438aa8ac36d192d544e744803d1bf5515e35e86bb01ea515aa88c51d0a461762567cadf159e2b844158adcaa1f1804133550d8d9a1b3c5d6542f8d9e50baa85c53918d553a603194e89bb337648678375220554266ec90a306f6440aa83c55306bd54167738ef1078a3b3aa76d34904922d725a1c2b7168553aea7594ed08ee11c45be4aa588fe11d4552550388fe11d45bf55018a4e47da59ccb87174a2e5496a8b38a9d31af435886bb0d5253a2a7fc583077953f686e836f217d53ee047808d035953e602580b2a9ef004c00a80d6a9eb01841b154618c6a0d24a30844ca9e7161410554f1871e0e542488366a9df02640d654ed970e11bc5cf54eb974a2dfc23e8b96a9d347f40f754e7a9ce305c2398bdea9cf11fc23a8bd2a9cb06ec902817b00fa01dc0a5814d005e074c14254e3833a0aaaa70c6190c2e289aa6fc1d103a6244ca1888eaa9bb45049e154db8b0a0822a6cc39921d1520e0569482a25b18ac89653f985ca09649fc54d7984a0e2aa6ac79b0ed5534e1a484ed0f324af2a68c02106c5533e0d883051022197aa66c5190a3e1762a4fc6c30366527a97dc1cd25f5532e2bd85aca993073c0e982a8a98f16149d9549f8c32527c27654c5a792530e33d94c1902e1a42a5fc4d7249e19e4a5ec7c11049337e2e98cde8cbf1b0c30b865ea9770c9c8514efb9df610bc76c54b9803600a405d54b7a8464f9493654b5823238ca034c1e500d152ce191831f08c152c60e983230c1614a212ac255255552be33e8149094552b623e8b9aa9571b1c27254a982a205e2a53c67b294b185c34854a381ae06b24c1c1b31305111630f810708895286162850aa93f1f3c3e688090ffa197c34e91eca93b103425e4edf88ce3b7c230549b812a082aa4cd1f709794bfe88190a306da433a3cac79525fd4b5608c92d4a92f1a4494e8160a92b523c55d94938c3e26caa48c8092719523e30c861714fd4cbe99793c2a5ab0d2431c92d4a91b415c825836d2085522e36186170d2d522619383ce8de31bc464b548782a2130c25d54858eae4e726a5c4d51a95520e36186190b4a059494e8696a9031c1c3ae547f8d9a13b2a3ec025003e035aa3dcffb06f63fb268cd32f1a3151e608c844aa8e31aa435a86689ef719ec9e494429a970bdc6a54d279a4e3deca388fa28a17142c7c58e8504f23cd2a3bc2e104d60a22a3ace690ca639b2a39cd8b1cd20dec729547184f20a0479d52d5a5aa0fe2a37cd391f0d3c06365856508ee17843b0837e9dbf04942154ed39da63b7c1b68f009fe73fcc1b68fec9a5f34bc8554d399a723d82157c19d055d1ba637c86e8a8db06cc92e546b897612d40aa91f6a8d31ff440354678da213b2a32c6d109c93dee6938e8c9a5b34b47bd5463a15a0e3aa30c18b07f14eb66d18f6106f63e1a036d3ad00d9517e2a592f6a8bb01141995451a8a2377aa2dc28904ae0bb2a2ccb41170a0ad45ef545781f2)) (q (ReplayFast.packedGroup 6 0x1a94a0182df1342091c18387670e9620244dd85652a4a277a3cbc657263a0914abd8497091a02bc05881bf09b603542eb840726fa338c11d81d123de451c9c247618cae15840c186cb2af6125c246846b098a1d844f789db13da18d42b287971356539417289c30c2e167c33d865b28d21a3a3cbc61b056e204432d47618cae060c2b084db263a02c4057957b048a0c0426281bf0e1e01ac09680770ec20adc3cb817b29ca052c462802e8f2f06d4050816924d606b43b580bf2b011d860da80a12a5e1dac38380e48e1f1c3c0984657830615840df931d2af6125c122848d08d6028419084070cae1e5c3b0884f124606d42b2942f22be23723b0c7610b7a1b2c2b285e70fe61fe43d887070f36518442b81b5262d1e5e3cb89048caf01ac32b89230ec3212406295748caf1b2c2b287970cae213c42b85bd06fe1d842f347979222211c48586c18c6a1eca32bc6cb036a55da0c1c5612af6126424b80a10306248443389350da606d432b806b2aed195e18e831f1a0d060eabd80af0162060c096870e8307158498e82452af612640508657030607440e7891f10ca4f1c05f80c50476175c4aa46578ac24c74abd8499092e091424680a113ce2e1c0da926b0ed61e1c32b80bf278d195e5ea8bcf060206fc26d81ad270a05445b4882b17b1060e2b081bf263a02c4057957b0932125c26d82450602123423580a10306275c5cf8ba50cae06b49c2816902a2052c4f88baa8caf2e9405f822f01aa2e542de87b3167218cc15641838ac206fc98e957b0932125c26d82450602123423586d30cae280c3608169035a02fc11780d513e616f41a4925b25aa1e5c3ce89bf0f621db4156913f0c66060c22646c1aaf6123424c8a0313fa06fc05880af092e13140bd819f029e05440a589f1140d195e0da8301014206fc26d926b278e1dac05f8707035a4e140728169029601acac5954a8ac306fc98e80b1015e55ec24c849709b6091424680a10cae15845ef897b182e2ec4506897d228e1b040cf8169029e05440a58c1913e3109c017840f00ee421c6e1837b2b1641aa360c301035a035492c8c028ac3195c36085608e1f54a48a346c18cae4c74122957b092e123424c846b015e02c405084c5037e136c3a283d50a22151427d84070d821a9c3529571280654842128a010e1e2f4ca2c8bd70c2e103c82e470f8e1e27c2500cba30c2e447a4f8ca0113e228141a4840f21b11c3e0da9259227e30045a387670c2e0ad4a484657a63a0914abd8497091a126405780b1014206fc26d8961179a257c4fd8b9d228e49645fe80d50bae101c204938523de338c11d456189b64c7405880af2af6126424b8245091a11ac26281bf0786158432b870f2ae218ac74186171a5d3a0e5c28bd313ca547c57a4c7f9dba3bba387c30109b6332c06a953a8caf54042148323048a0c0411080a102be09b4a7291fb02d201dc0f881ad04b60a2490980bf045603548fb862719b255c4073852b0e1e195cac78ed904263a8232bcf431ed23cbc789865705222cdc95289bc8e1f31fc02181090e1e1ca43ba81d5065e3dd41b68f9a98ff31fc7418e7f1d1a0db4a2c4c7f98de01140ea8725229e31fc1b68ea304263b8a63fcee103be3a622b0d31d015e0914262958d0ac206740cf8169029e052c90494e503e214842928285041a4bb41354561ab1a09b498e80af2af6126426281bf02be0f0c0bd9591062a3bdc21a84371f923c1c1418cd90a6247e475a8f0918de15dc2fc80f3042615843928c7f1d4d3bde1368ef7223611040218fc9050647e4816857701da45a2ac8c26d1daa42bc07784391f9233648fc95552b1f01040ea9169a2d20422ac6d57b09321314ac78ed5215e10e4ac6558f898a563c21a958cab1f131477b84412b1b18ac7e4558b815e02c426281bf0e8a143c28a84fb041a00bc35481e50475562611781f28f6703143d955878f36518212dc52704b600ba66cc54119b216b2ac2c321063a148428985ad07c9560e286956faade100a92cc0c5036a4a94070869b0d9e1bfc60b879324b1560638380daaaff1594330481190220c1a3d9c3490f6555f678790c6aaf713146e454d18a3a53423d9c7b324b555e62de8d8e9c6718d423b8e32aaef4a240724113a54a27944ed859f0b7a044aabac849120a4f1c49755738a1a145c2d653f1a7e2179aa80c11b06465402ab8d50719c60d7c6bf83610a2e01849c2820d047555be1b2806122b955b60d780a7288d0ee62c383b8aad715f42d6556985ce318aa9bc6cb2a6d559e0f88130819303246b052a383861264660c6d90f49044e36992a3060d043629f84371981000e08980030219358e5888add135a358c5814edd9d9e0db476e53f1a7e2196aaabd04306ee415a8ddc0352375330e01a8cc2846f161411b550d8a7e555a95ec6cb2a1935d62e292bc8c87190c6ba5455806e1f2212ac64504a94fe634093f8a797192ca2a4423824a108a1d7c683075d105e18d84168e8f07343a34bd181de4f2a5e3cbc717a22f742368bd4aacb416471d83cb20853c6e10b8f1aaac738ec7ec82111e893fa67108fe897a32f1c23d8bd0978f2f2c5e78475178d40267118ffd1cd608447c44e799f42402473c4e21aa5a381c1098e20aa5b085ca965561aac2426c1b890a69a9b01746a6556186d60ddc8694efda1123a5c21e842f1df9) (q (ReplayFast.packedGroup 6 0x4c0626f9300a44f181413546618bea03bc91342c788be0d9a0c2c2c704d503961c293da81bf037c0c280e480eb1b2c3b3876910121fd403a8660ab1b1b240a28d3aab17167cab655878a1a1464317524b81424c428dfd24b237d560636d8c62aaeb1b3427554ef840e0254a7755718c8219ba6a7c5bf0da2353c4aa52f98da24be44aa555189521092760d5511d8154a6a948e6c95f32d1c57c555987124cb2aa5c1f1279554d61e1831d2922467a126c0f30499490e9218f7caa5342ac1e59112aa4b429c1e5910eaa3f15fc1df501f8a4614542d94b279c762c9c8214edb9746407c13a8edaaa0314c4aac549387963e22a48c5210a2616aa089c1d10225094e12982a6a8d3125c88bc083026d3bee77d8f03217610dc88b4efb9df610f421990b2a41b07249064c8d991a358268cc6c71a314fd62a193f48583186433d86c304920acc16094c0a8b3070c09a42c18e921d5c16047c183664d4a230c63f08c11ebe3e087aea85f0c042ea86bea81b06cc8d7415985ce472a0aac15902a93ad60238eb4a7e307c41c7438d81060e32099c121037604ca347d2590d1d4ea688d905d09754cf699e8690a6c70e0c90853518a8216aa9a4c8090cbd4d0e15a94cea567056c89d842925654bb63bd919ea5ab056c959c68705b549ae0e08310a4b3208c3b6913ea39b18fc24791cca0d741ac1c552498a2a149c31352118a8a0cf282ec3210a8241724dfc6a90d4e26fa835d06b0ef505560aa802ea3f3067c1fe84bc89fb070c27e516983861e92234c403080a1ad40d28468a2cb067c25e51418d5e1a94334513b82b64aca88dc67f0d0614a286ec5cb22b9436622784a721ea147c212508781ce4f62835c04907252ffe3288bfea0bb15fc294502d807e0e843c4832e9f1b17ac35f4f7b870e50321d3c4d909aa022c2bc83a69eeb0884a0d4f2f8b963c4e36b85ee9e1318fc3334f0781264602780c3fd29e93bde1c2833e9dc70f6c04980b69dbb0a04a2a43a189b213541d0441989aa135c2fa84189d6b024c0174eaf803e47da405c4d509ae10d42fa880b248e1062753c08d012645721cfc4d909aa15d41cf434b89b2135c1a543a181120e82751d2470837135426b80ef08353a8636e91d8849b17e41264e998cb20df42b74e8d8aea0e92741c49300e52b9ea338ae708993a062e5921126e9397617f86410d7d0ce604e83389803019c6004e55838613da6e1c63f0cd1343636e85cb09f6065c2044c198032009c05b4c17a27607ba5d1cba3050209dc7574c039caa39741b68e6e9803156c1b14bab859a4d8a5d1ce8104f23cba5cac60504c92e465a38aed0c322f3a5abcb4712c618644634b478c2e524a59cc6070c061afa599c4351f192cbe140810a95f32be430c8bea940f45041614a058bfa17ec35f4a03835e029c0b14a018cf21a324ffc1af268527ce16d80ff0d0e1a0421249f18d8e187c33d935109c927be065924893af18f431d852893a70d1c9be49cf8b0232624e3c6db2ad1270e2de85e4937706d44dd49bf86a247340d2840893774ea4071414b848a03542eb814a92ab1b449cf40758d42179a039c63f08cd000603a800100e52316172938090230d7ca8387b38aae1afa3cbc3eb07ce1e162a18744830711dc0c144f98db2126427c4113839e08ea034c703047a13140df84fb0d5255ec24b848d09321c0c089931d09b656140bc8d7700d2067c0a795670297101c8f7823a80d305f40bc8d77033e053c0a6814b05d255c48fd806900fa00bc28a81d30a4e189c1444761836a363a034c07700d11d3e28687448e7b01841b0470f8b7e0dfa381c4c5263a204c12246c1836a44fa32bc1b50da633dc89f45618b7e089c39e837f8d9654d212dc40f223d044e26288130225060e2de86cb0aca179c3f987f90f62561a089d57b092e123405784c5263a06fc26d82450ac2060c3cb95710226096c4e689d3139e15941a490dc84b7044c0df931d016202bcabd8499092e136c122865710221e5c0c185610602123423580a1098a1b0412d9385017e18ac1bf8b7b171e2b6c2b2861b22210dfe1bf806b0e1d096e26d81bf098a55ec235848d092e4c7412283010ac2060c32b8797016202bc40881130d82096ca0186a725091b0636580a129ca47ec0b4806b035a02fc1bf8b7b171e2e442b286350c2e037c32d88090e050dfe2de80df060f1c1c3fc8cc484b70284183837f04b60acc59686c116650dfe59782b315b50c1e365830716f62e445ab8b2f15b6159412493ff22ca4d22183c0a10b7a1d3c12dcad70d822b7a089c1bf263a02c4057957b0932125c26d82450cae20443d987970ec21234ab881830ac20c04110846b01421314387806b00ee07c427d86a70d4a500c3c288c5060e09b4a728169035a096c05f81131d62548421491f707aa0a24073860d06fe1594a468fc31dde409c7c390a7056a010c280437f8b7a136436589df0c6a167c7bd41138d960dfc089478581420e0606293c68227044c15a89b686ff16f436585650bce1fcc3f887850ffa0dfc1c089f513fe34349c348c58b7a271c4e0859f1e01215e2b293f0860f1b2c4d083070ece1d2c40489bb0aca277c4db89a7138218d408c824905352046096870e8f67136c98e957b0932125c12281bf098a053c0bd82e503061584180848d08d602840d680bf04564f1c94286cb0d4e) (ReplayFast.packedGroup 6 0x1ff4346860d263d23b647689051d2624743ac89190d8e134c183887518a2045c44b82f9122254dc34689210c1a3b443e587df263f18cc96cc6d70cd13b46628875912321b1c488868d121e0c741918ed109c9244648789050eb2246436384d318a2045c44b82f91042205c3e987df09ca18cc485c46b08da52cc48848ed920e3a4c48e830710ea23b49a68915064258649d2890a91db1d64476849f098d4a5e0db936709d523b64768914a08b16cc8cf48ed822e225c183887506420c8c62786b1063e100c48585c5227623b408b875912321b1c0c788969d271d6448c8117112e16fc42388d7836e49323cac4c52bed1d661838875296a24540348907121e1d64b0c890b07324c9c96c4759860e21d4034890f120e52d448a831f06420c8c48e94910b3a536448584691222103c87e430798a2045c44b82f90f2a0c1c49095ff0d86241446b89191d26411441287592739411626a84d9122a332c4854e9391ae2464749891108c704842314e93860e24843618905022e225c17c95ff06460c84476913b122a52fc4874c5186420c8c33d960091af241418389210d8657fc08b889705f20c8419184d30366235c27687cb0fa61f8c9e49600920b045c44b831f064216dc2e284031215235ea4b8475120a580c4884307a54624640d986c7022e008c18e851b06420c8c4879297227623b40a1867b060e244423684ed26a61f2c3e687570e2e4e9c62882470872110477a904503de235c1488e92a52f243c95189190646245494b925b12214a5e0d986c708da493c98f84ec8f2b211c19183212c365244b0c890b0f2a44ec4768117112e032c48381af01524a5a3cac915120e045c44b83990f2a1fdab0dc90702be0c7419094b9a972467ab0cc31f064257f2b0bc58f26c14b66483831d06424b64482520d8aea4832b0ac31f0646134c26b84d9129e25242468c4a88c70c7c191848d08c5584e4bb896d2b171b14ac5561191ca30a44b3560f9852236ab06c59f2785582e1e290e4822f08f408b486f90de30a443f56099f3e3ce41398f48ac0f16f49295297a52e02a492e56058a2614842d985eeabff0c7c19186370c6a235c6148910aa6f130c48a890f0c2e2802a4bc479121d045e11f8116a4eb4c74014831d00360c8405983e68827041c30f9496822f045c4838413120a49d4193890e8827104c1c8c31d063e020c24b8390a96b13049a65275920e24742898521063a16bc2d090a88827045c48388472bf6242c48e831d12321b4420985a124e9104e42381b70b7a24142098921106711fca9b4413908e24143cc8911060f0c8c92d4117923a57ec4858847063a0c7c183806b2bfe045c6838904822f01ac08b849b2969045e1b489190da206dc2de883306262484b0189110c6a11d4276935b0f9e1f2c3e887b10f2616d465993a100a6022401980710dee243c37281170826112ab01c31f064604842488462abff57ec485891d0b7a0314034934510e913e60e184f8860f57ec485891d0b7a211c06295ff1232580c18380e2ac0706bc0348874abf7175cafd560191da19e489d8914abff031491bc1b7246d57ee18f832101aa102aafcd115216e10d489455f1864611e423e846f12f2496c4b351978daa4e8c8cb86c0a69b05449a652c386ea4272580c87d1602214c18e832107ce24e40558e6696032c040cf95f912ba4b0c48788530daa0284af892a4a58757e44ae80a11602053c479831f0642214cafd8241114607dc96189472bfb172c20152c3a7424b0c6b455fb9602067c42995f12bf225740db80a102a2256c18e831f064225843688405128e4e942de893907ca163c8f855f9960202840cf88531026243caf892e7278e2582af8c31f0642030c06295f0abef4c74ac2516181aa4582afac58f07c957ce46f8c2912b157c64a39161114557be11f820aabdb19e492786c30c2e53063df94c0abd742bc945911cabd3181c21255e7a59e05e2af2c59d24995116a22828cabc706ec9c254a9837652a2af0c47f08f22e7aa56d4ad175d577e33286e2abbb04842498134abb71afc25895a0abb30f5c8ae55d78c4a19b2aeac11f055a155c325940aaba7428c88384411dd5574624691bcab9f42acae6cef3086e43faae5c1b3251d57262ab863f2815571e1f783a29db7172c6a64ba397463b6aae2c57b0afa1afaa51d4fb2945570e141866cab831b64a8b55bf84f610f49dc55bd8bfe10aaaddc6b50d5219ba1dbc0cf076d5556aaa950d1ed614b47b455b99f2a194c7cc540fa81e44aaadbc6db2ae156d604e83e8ab67155c31f8366aa4b549473455b1a69e133266ec3db19b932b66568284865f010c19755af8a62153466a4f4b9e9619447a74bd188662f421dbc3b722b94ee629f93b8ab5b47048bd4031867e00c419e525b824218fc24984648f330314239925b0f322552567c7bf159d51fe0db947eab5710348ee52cd86f64b349074edb9db63db2ad4c1c122bd569e34282de985f1534617441580a60c6c37386e5082a4f72ad2c55b22f607ba613c66309391cce61387330f51568e2c384ad077d162e04e858b0415568659c842aab3f1514317559d8bfe566e253842aab33126c88b4c738386047c63955978c824a42abbc1b5014e55daabfc63508ee55faacac6190d2d564e36d926aab23143c28f862e83b71d0c0e485f701da1f6437281db0221))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc415418d864e076c3af86170cf614942898627063a0c8c0c688e10582548c46481b9060e0b9c765475fa9720c9c361867b05ea249c427895d11be03a60fd89470ebe1dac3f185c5114603a408b41db864e1b0c33d82f5124e0c7c1918c292972076c427895d03f6251c3af87e30b8a228c90581168ebf1f4c27241fb924e57ecb0c88a310a625844aa85bf2435076e18f8323185252e419386c30cf61494289862705ea0c8430b81db12ce57c44b6882b081e1e1c87690db0fc60fc49b3894f2c3225da0edc3270c2e0c7c1918c29051e1b0c33d818d12ca0524a9186910372205c08b875725be22420c6c327231a19eca9181b710b5058e351875f25bd03a615a9134810f0c9c33d82bf124e14940168973010e2d5c13488c70f820b044ae88df038643c48af408792e609b404381af10a5021e043961512e6251c42783270d86208c07488a312e6045c19386c302863bf442940e98cf6050c17a831d0642171435188250e3a1ff40b187ff2785021e4b9884f064e1b0c33d882302860bd418995fb2c32228c4298961035e030c2df897d031a1a8ca62871d0e821d7c30a81632446471c11393a7010e00ec07481fb03b64eda4bec927063e0c84191916d12ba332c2348403297216dc8fa497989b2329a4b9c5250a26189c4118327063a185c1918ecb02be0afc4b9830305d925ce0af85130052148418e801b06420c1c121889b8b5a02cc1f448238cf60c9c4b989390d86185c348881710461d5c3b693cd022e4e7444d497382be2372374c6e900e125a631a94bd1055258e22c864c909f0c9c18f8323109d21ee18f83210b6e16f4201887a92af394c4be8e62920f1b2c18f8323120e1f8c31a86372c1e24ea4a2c1b728fe02ac99049358fbe1f2c27248b3881e51e2427c6350c6e57ca41ec5bd0b7e213cafd883c90cf16f42e288b089470c7c19186350c6e5362193c867064e25e42518945124e06dc27387d10b6a02ac97788b32bf64e844ab490186420c8c25e8c590969222e8aa8c6489470c9c4bc8927063a0c8419184a32276240436389350986222c0d98143265e46bc3ffc58f0ffd24d6193897909461b1c191832122762404493831d269a222c0d995f5265d128e1938979124e0c74190897309461b1c33c83e50b1e24d441087d3273e219a49ac32712f21b1c34947ff81420fa2251c32712c625cc29285130c4e132c2518969081e1ffc6e949058d8e13a491c93608fff0c7419190a1088243fa251c3230cf20c9c4bc8963124e219c61a87cb0f7e2414251813d0292240447690ff05fa0c9c4b18521063e0c8c5a386130c3e0b943ff954d03761d54357936c8fff0c7419183691dd21ffc850490592c60c744828439086e42aa482c963063a3bcc21a8ece864f2414193894524ea12fc4b9846312d2258c20789349ba70c8c7744935920a58644ab86dd063e0c8c92a893506924332193c90512c60c9c6e98973296a23726e9c9052c32255c18e83210732427a193c327264e24d24bec4351cd92416482894512fa258c2928513063a0c8c2ce86272922444c854843521f92416860811711660be46e984bf12e619e426a953707864e944be890512c60c7c2cf93611042205c3c387df249e18cca118968a183374c25f89730cf20f0c9d2897d036238ce2cf8b1e9bcf163c58f4dd3ab0a14942898627128a25f44b1831d064652442ce911d218210d48984dcd9b9a374c1b68de687eb1f2c3c987cf0f6238cc1a4818b07e924de1718936a5f306dc97c56118c323f72b00c6a518c557fe42f9613110957de0db9234a9a71714a69531fabe24c7c49393670aca1f82af8c31f064618d431b9610aa6f1b14361897ca6970b949a554b989ae13544b248dd8786144c290831d064216cca5c48a5863e0c8c46e8c291291051e0a3924491230c7c191889118522292437c31f064618d431b886eaa6b0b5c16c81930d4a0c42653c5c5194d53664b28c2911c548b691687cca97f10cc85754b3818a4a92a4bc1b10da6511a9e4c1bb02ee4b360ce8134924f4b34235831d063e249c1c593c912514c7e17982f9022e22b2493c92708e611b498f5425869235d29e4d5f112b94d9e2de85bf129e57ec45652cd88d64b3449393c908de11dc9b353c9924a11c4951893498970c84a9a492788d6312c9e4896712b211ac966892708fa4a8c4b453c992b211ac23c92cd124d4e9644584c512894c7e98f8924a6cf4a8c4b1531f88d64b3618e831f0715254e2df89529fbb3d3c7ee82111c8543c60f89212a17b19e436486909e0b030c9a24c4b863e0c8c6254efd814e34ea0d1c1a30d7d3b4610b8f549d2719041544c51822e228a49bc14f05ad2486077958e81bb05940d780dc8b5758642d5490b863a0c8448590bc923b1b1c8d749198a964b3248ac64119ad24468de8928921f14dca12490b9ce60f1c87849078b7e16f444d95fb126d24162df85bd12ae57ec45948ed863a0c8c74b90bd112f3c1421b911890eb090c183484788d63bf23acc1b701c10c1e3ac89190d8e045c44b8847018606dc27587d10b6a0c1c05080e0860f0c1c2c7831d06420fa42d28906860f243c3ac8919060e21d4476934d122a241436384d318a2045c44b82f912161f8c3ef87d30f0e205c27584e50d1a060421884a292171d6448c8e93123a1b1c62886332bfe242c49084e50f9a) (ReplayFast.packedGroup 6 0xc4a18ed2a300350c4e00d83070db6045c1908323063a44ec0c395fe8053006c014884906261264494831f124e045c183889904864be4497431f80360c4c24c8929124e465c42443138626249c4248117060e2264121892f25f22442189c13700d6006c18992a312510c4e42481b5124e1b5427683130fa2248c2da95fb0ede226218ec8f9115a49444bb4313818a346a12dd157283d092e3a88726841f1b6c36b824483f718349a941db85e60514125418d81864a84501418785c6318a078c61b2a3900a618e831f2735006e014801a81d3020c0f940dd84a24aaa043c6370566197a011c40f0896061c922401b80460c9c1908323109e23cc89d86c312b6135433c818d0036251cafd961903f6228c4b0895d0b7e456c2b280dc8037021c00d80dd8722249200dc20f06420c7c00d90cb06da439a00dc20f064e1b0c1918321004623cc89d895b0cf2021c0c684d5109e006c49c88350a4a144c3138313063e0e6c12d86150c1e03c486884c510fa03a42e183f30fb2076c3b88853066637b401c80dc81d306341918321004623cc89d895b0cf2135419386c3109e249c3f187b50f365184074425b924e0c7c86b83f106da1f82107c087063a0c7c84d8391124a03c61a480e988c62562043c321063a083c84f820f124e0c9c1918321004623cc89d895b12ba03a43e587bf24fa19e425080f109aa1b0c427818d0fbe170c2e0883500360c4c04386150c1e1f6438f87710f4e0cb41fa841c810f14942898627010d083e4ae8927064e0c8c190802311e644ec4ad80e909aa1b0c3e58679109e06343ef85c30b8214942898627063e0fc41f9820f21ae0c9c361801b106a0c4c30a860f0fb21dc419683331bda00e4a278852841f0c7418f909a83b71854307921e831b0bcc17c8c5081d31b342724087864243aa014c3270a4a144c3138617063a0c8cae7401b86420f0c014831d0036096c05b919e805b0314982402381d216940748023010e00b442783270d8621f4a5a895b0cf6063494a87bf102e4d820c6c87d296a256c26a867b05ea0e644a395fb2c32228c4b085bf261100b6011808710fa03a41e183270d8614942898627124e25740168b570b4a063418382e71602131cb008900831b4f0c91c84e8805b25741e1831d005a169412d90c8805b0f0c33d8927005a1694190825b21ed00b61e2922d2955008e07485250a26189c15f8327005a008c014852106260c7428d831f06420c8c30b81db04d606342518117041e07bc234832a89472244af886c3124e2244a5388e5103a0ad49a44469831a03a41e184d1064e185c29285130c4e11a212dc5130a4216ca0c6c32701d2076c46e94b5057e00b4292826b0c2e144c313802300521484189831d0a360c7c190832304b6063408b820f03de11a4195d0f3223e430c86f9031200e3f342fc80f306520cac2a885792a9d11a61e185130a420c741909045063a0c8c252425b8c2e0c7431a86370945063630b86c3124e529c40e88090cbe0ad44718463031a23820edc3270c2e14942898627063a0c8c7e4846903b60c7c1918c2901d20c9c30b83c30d8619ec04385250a26189c17a89270052006c2d594b510fe135c12d87df0ffe02ec48547ff8b6e0f0c277887b2c0a22222d5c31f064630a407483c30a4a144c31384d10b56127408f875f810647ea2d5c92711d911a60ed8323064e021c016832110de52d462795f111220c1c352846883b70a3c07483270c2e14942898627063a076c31a84a3894642ac19090eb0786144c2908399078a22942d5911283b703a419386170786149428986270a420c7419081db21e6430c1e285b32261076e18f832318520c9c30b80e9078614942898627063a133c0ed8c4b094b05d476541dba9721b0c33d82f52c32076c4a5825b0fbe1714454811710b60314970425b8c2e1b0ca6141db8c2e1b0c0c68949094a1efc412418d8cf60c741908323081e20ac85a90ed0f7e0f14a2140e9864e1b0c33d85250a26189c17a8927063e0c8c074818d296a076c49c893d0c2e13543af8c29127618d412d840f105644643df878709de205c48387e30d1a250c2db87958b1e17ba3afc1db127203a40c694b5127a0c9c49388db0c6e1ffc231893a83b703a43ca818d81d2021c29285130c4e21f41938617063a249c476849710ee0c7c69740e981d2021c193888510fa185c361867b031a548c34881818302281a0c6c087064e221443e8891022e07dc43540e981d24d340c6875f12b90636074934d010e0c9c493818d1602076c46f82c11046231c1738306831b0c9c29285130c4e0c7419186171f9103a6190832301d2131c62786a5064e24e449f8891060e00b40c68469823e55a48b9418d86420c8c07484c7189e1a941938939127e224418388db058255a446140e9864e1b0c33d82f5124e130c0ed818d109e257446f84d301d10636261818d064e0c7c191875f08d218cc987446988d2134c361867b05ea249c49a44699122045c18f832106462324234886712a6227a464c875112319ec0dc952290470ad4a08475f864e185c0c6867b0a4a144c313831f2be225b426a81490ebe49f441189772c32253c44883f121ad2246361867b05ea1f7c412c817294d208e30b86c3263e580c494475f8c2e1b0c33d94c0831b076c19389270ebe06344b395f112da23943ffc8b30f5f)) (q (ReplayFast.packedGroup 6 0x7dc42d867b0d924f0c0c08b1e851706343148113051623ac0a182d885170abc0c6811303a24f343b587630eca1c6c3ab8737273a217c14582151c42084c0b295391eae12fc1ef88f711e23d4421e920a8517044c9e687630eca1d5c9ce87fd031a074c01380190a26183405988350516406445a485f831a217c41a821c90bf009c0e8801910b702cc71042af8c520634157811310e6220443893790eae1d8c42442af831a18a408981d1055e244c47a86c903ee5374aa182171e390abe0c686290226051415788eb05b34e743ae871b14062112157c14503a21b240d88d3b2a5a4b920c6c18d0d92074c0e882d705b219cc0a78027003202cc4248e2125c50a5e3fe8692831b074c0e882d7027a053c15783230c52044c17c8027039e006448988d510e6135442280b30642029c0c68e17052e38b2429c8d3108e23fa427c6730cf219eca6f484d86161b0442e42998ec646c43b582f9018606d440a82990321212636486c1279a20e2145c1d30516144a423c1d3039e3a4a157c1d3039e074416c82d70d5e0aba314c1d30c520a1cac992488c53090c3148847119d18a629381d30a2a3cb4ac98628908f044c0e981d1107e211c35282d924a222d2423d1cb119a318c931886c90770654188483590e2029c421460f83a6073c909452582423a0a0b0ce8f04e23cf2089c60f02c2044c11e8845047e2184292884d0b7a06e42cf8d8e8227044c30781610a4a08fc11e89091236145429181d10b5a40242cf924a8227183c0b0883506161da43fa883b017e044c2db8cc49077176c28a852303a24f1c050883a906b20d406286d5254a028411f883d8a2a148c0e8883b8b5a402241ac525047e2542307c60f02c214944a6823f12ea08f448b885d036a16f40e883812006363a412d10b1f0a084c7fc4697a7864b9434b482390a21ffe23d84e68fc71b2436047e18b3e4c423d3cf351e8a09c47424307836a1b4c1834751836a54ba307c60f00d21d44013801901651d463a88161047e145429181d10b5a3fa23a8c60f00d2074c3a886a503a2073c0b086a90476067c16f86e105d91d460b0860f24aa1d423adc0a72b191d460e18525250a08fc28a80270a46006427d84bf0e8a0f0428a80270a46006444d46958a46009c1de85150d291c7e0da95788d2f216419188428d2b0064976460f82c2306411f85150a4607442e0c5af2011149606a85d702250586292816103a2154680f90088a4b30640b0c1610d2a149445384c3295114962a888950d921c7c89f87650ffa1dac3c381610c1e4b9485e859f115e4c74455920b0a4a224c17285c1111914960a49245086222820b0c60f0aa221a417683230aa2225445381450e3e149c01581d1114210ac9e6852525ca1dac3b28215042e1c6c3fe8f2102c210e485e46958e3e183c2a886950d2e0c8c17646958aa2225441d869501421c7c34b86c90d821dac383875111564e8444e92790d4a1ac42f7855104891d4638f8551112a4c7466588af113a167cabc471f8aa222540dc81b1115601a44344697914e154444a80a10d2e167c457871f2b1a21a238fc8a70aa22254364860f0a4e00ac0ba931d107622ac360876524161ff485e88a10856557234bc55125ca225234ac0a10c1e154444a858f0d921a5443482ed03620c8ca2388a68d2b154444a86c90b1e183c41d81b50d821d943fe869505ca4f0c44946958c1e154444a925f0ce62c7a307c0270032183c05981d10c29183e0e8860f0c2b3d4c7c98e448c1f154444a86c910761b043b58707048a183c80f931d115617ac05083db274222748ae80bf2549183e3078f528a4b154444a86c92b1a229c19185251125183e30782132101183e0e88fe08b83187c45045ab8a4e1454317455183a6073c2a89213111d15462e0855111261854446860f10d219ec0a1883b14061c6c41091df0b5518562a88893049217040e98523048622bc30a8f3f27a6167c79e4615915e170428a85230c2a09ec2cf85ad03a63ae230ac1d30a4607448098fd127a6084c808460f83a60b9c14245c383a63ab413b8e7e8b8318340e988a10c3e0a2444645ab848622ba2bcc6c52c1915460e981d10aa20b84a9a4551911a074c0e8893710d2149c28a88a10c5e041c30f81d31d76073c74e9213111e0a44762432382b60c8a292c1b1227e1d8c3ab81430cf64ba469d8215163d14862e8823a8a371b3c4dd45138d2e1a6434a44a58d5e1a9c170931505b5128e1718cee8943097416f44698bae53fa161c1490cfa0b0c10e87390eb5118e2278ce287eb0b6c16b858927650fce33186650d7d0e46021839087e318f42ae439b808603bc1c8ccf506610cb674b9089108e225a195c43b086242ba193c1b3036206bc4ea432383a6074434382de864306c40d78844863f134425b431d834a04d2189c3131b7a0dd4837431386de0db46e2430799ee54ba08bc53b066100a631c88b28037006c08b831d0d92045c4938029022e249c360876b0ed21f4c3fa93a312ee4d9c662401b863a045c493801b0053482c42f401b80360c8c92d8117063a1b2401489270d821dac3e9879b2746259cb0c894f069235d411f88ac822f045c189831d10be20f4493859f2351045e183811710ea218c4b0831d12ee06dc458801b0db6249c27387d10b6a4bbc05388892ad2061c46889f111f90c4e43a831d24de) (q (ReplayFast.packedGroup 6 0x1e9419088e7049207dc319827d1e310c863d282bf106d086e0b1854f022607dc19091c70c66163c39f827d043520de0898221048a09b40c085150a4620dc177483d91d20ac448f47a5822608840c085150a46091418787a5030e23ec41bc5ad064202844838c188f4b14540138523003202cc2d6832183a60744190827d04e6380c78c82151e790c862a786330642084438cc2151f490c862a781d30e3238d217cc1d305f20c8413e942886430be4159854f0c1e239c15981cf03e60c84041856511b11c662a7827104de3a42319c1d303a23f4c1378f288643074c819826f1f450be62a781d30c32404c7a782751d89058e08982f903a6073c0e888610b7e0c8443286cb0e32216426a87a510820aa415386330d5e067416f88430cfa05240b147a58e322164430832110ca1b2c08985bf0a9e0604110802703a2006415986371a96210c12282e30166584238cc32110ca044c0e981cf03a20c8c421921310820acc12481f71fa10c8638c84990926217442888550ada0c823cac18704891c662a7866c8d2b06dc0d788828be73bfc89c8ed48b5718fc3374321864221822a8c0c3246d153e13685aa892b1b648ae8403032e1e9424a848b06c9149e0e98e911d7609bc76242eb908a1b2489f87650ffa1e5434b410182020bac29392d70643044c422832110724f143e887f51059149e17581b702021b44089859f25e202842ed883c85d7149c17581010a9e0604089888305c624022a7c10105d6176c0c085150a46153c17185ad11fa306434a811324a223ba2a7c6c5022649442cf882d10e21fc419187fd26c22202293c11305160402190c18102260b8c485428b8bb60a2a175c10105d60c84421925102250c8608081af014e23fa175c1010646044c2df8f050d8a044c42c86790b3e2c2214cd2ef0b6a1f449e241918e2e280a080c10104860642080c1010532217496b88448533044c14c8917129a1b2495386c10ec61d948d887fd1ad20bac47b832312d608549b042eb83ee044a14cd2d7036e044c484829911d60c8c48992eb271e1f2c3e891b10b6a35a410a93a085331b1c0db84eb02261f2c8d881f71ad106460808191110e044c4a8897503021b1c14c891b05c60b9c47d88cf0cf607dc6b4873f0ffa226c4af4299a5ae25d20c8c861020225d44a880a726d5040601381130442008406b8551064254444a88861110e06bc08985c509b204040c8896f064623ec0edc67b0286029c96f948125dd06464308887035e044c06182f90a2a148c0a286790322246c364884903b61d8c08a87df0c660a6446188e68323060408982e111f6029c96f91a30eb904064308887035e136408980c309b60be4293802b004e148c467810105f6071437082eb11f619ec0a1854f015225042f9896f02ba1a240d686bf022a18cc0c889790eba1b0c9ac897b1cba239a2f9c8cf0a4e145425f862f268e257a2a7c1af0226030c07087010e2e4972175c1af02260c8c4b78145014e280c38c92ee8203233c4308887035e044c2e284d9106e060417c82eb12360c8c364884912de4a9c3b587630eca19e405180a50e361e1c3cd91b10ffa1f7c3488693020246e43fb8d7513de153c2f9920c86431544121891d10720c844228181004e074400c80b305da0c8c42c86791c462c7a48ec5510302009c00c824301660bb4191891d124b044c06188731226248e0d780a7028a4a6248ec1d11c4606d497281130186220436488ec92230dac72f470384860bc22a8c1d10e0630642a847038226088438149078302044c171890712174944421490783020b8c08988ff036e01a4480d25111ed23fe95c811291fb1b8494248f980ca34f2479c0a9234523c624d8cd691db029c95248e591a205e2471c6a526490e6606281b501564b841cc80e10d364c0c37f48e1837648240bb48df81a600ba46ec1b72a45236e049804b07aa02da384c04519d61cc22b7c6790fbe1f2c273456d88da482a1bfc70906fd13fe2b784ff0ad91ece01a80708aa7154c3d947af8f5e00a200dc01b2751235600d8eb491a7006c88d415580360552468c01b2615232600d89d6918f006c95f4139803604e2461c01b1ae522ce00d94e49163006c66f48af80364e5a456c01b23d122ae00d92149153006c8d048a7803646d2452c01b2291228e00d91468253006c094402f803600ba294c01b0a5122860e19332913f15949de46a1937e49522f0c5e10d42196a303c607095210b244ec1d3039e484c46a489b8c3e1a4244cc213042e385244bce01042a3c423a3c0ed0bee1d1a44acfa704223872449c03f1c1d068e0d081a2912306cc431488f83662472446c0672b492226365957e910b0f1c816487f8a6630fa43ed25f030112860a984a0858f155c163487b8c0e554243bc49718e5061607c818490eb14fca8042538a6630f2091c12304a521be1e993f490d70f8ca0a486981222eaa1dbc5cf076d219e00d822102263ec2431c6c7265d217e23994d290b710fcaaf46bb8aaa1aea41ac11303ee22d2314c14926710b6605585a123e10abe089828b844209120c6c5bf0da24c348e34181831a18a40c0828b11d60abc2cf85a511f623bc98e92d711ed0abe157901f21010abe314818d051623ac0c0907d098a130c47b88f503724b92145c11303a207dc7f04181831a18a4089802703a20064145887310e2) (ReplayFast.packedGroup 6 0x219c11d48738452162a031c06300be06b2438c37b277107662fa81d890db014c1ba87b290cb14bc8a64861a79610a242ed5331e1521662e5915d080e526a42ac0990359214e32086688f8319ec3e04851837a053c1718176909f167c2d28bba909b150469595910bf617f417c85ac909718fc247866e8193032447c45538192154a17cc0c905f10fce06483f2909303245ca48478192528a422c0c92b89210e06495da90830324ad0483f8192578a41ec0c929dd20ee064922690730324a174837819254ea408c0c919f51f9e06494fa8f73032459c47a58192281235fc0c910211ade0648c168d57032472e460581921812333c0c9270903de06480f680b3032402c460f819247f22d7c0c92321137e06486be835b03240d644db8d865292245c1430cf64cf2224c1bb1aee04d2218c407265506a606488f906c5066e36c848b1e1103260cd8c8d0191066e0648d610a621e92064d2071ab6348c02487e71a46356c41b83d1086203246b68d671a8a355c29a85750352066c6a944319a46032490386ab09b6137c35b83890c1d06a60648d231ada481c7b78d35089210c46b0846b019235b435584df0d6e19443338c068337481c7b78d35062e06a46bc819b190a16bc6748d57039a35843dc91db193d20de6948d5a906b05d49b2475d95e611d4577410f88e6301a064cd231a8e481c9e88d531aae481c7b78d35240e356ca0080490a8a1d1462f8c85007603241b481a90eba1e0c389810e90630024ac747a5990a06a46348d531a8e35e46b68ce90a7620c20d4c1a91a09137611e820684e3009410641a9906a032435b81a903ae0ab43d28d5b106a09b426d84dd099632140ba827b04e2312464a86011a56099465c82c5042a324241ac835197a09fc638483584f609f4645483184f23102411c0ed0e7d1e9664e8c4318f11d6629f827b0eb11d76224918a8eb334dca2e47478a62010c199473fa2ee010c66847158e6214fc964945c8e070d1c1c94697847a2ada34ac0c50b7a4ada349c5332b1d18ce02092f68c1f19a424e45c388ee30122d7c5f10bea17dc8ff8cec8b2f1f442da87588a9f147c28885ae8a4f004c66d441d88f62ea2191cde70bdd008e4108787103a1ec401143218c7251e2182c4a529c60aac352883a85f317b47c642eb8b4e16a429442af8c4a188c29442a982de458a10dc88b27b9076e13f866083b303bc21b841c831b0f64a0a413d82b61a1c67782db0b1604060bf913a8043089434f92de8033008408088610b3e1b1408985bf003220fc0c08221048a0b840c788428203040409e82eb027a212c12188450d92217442681b90eca1ff42d28696827b090c4228101030204f4050818d03b22164191923305da067c0cb84c302f107660c086c9109a1d943fe876b0e3621740dc8019107e20c408981d3039e074433c926510861a5c8dc869105ca165c10b82150c1e20e47888f19108254c40ec8746831b090c42286c902024c7466586dd109221643b286790ffa0c8209ec243108a040409e885d263a332c41c958d10b104f6121884502021b1c18581b90ed61d943e987fd027a219436b91d90b1e1a5a09ec1b9104500861548019020206040898021048604f417382e3119e22d441a859f0c5206344658ccb119904f612182a9003204040c08113027a0b8410d86c5110e23ec0d781da8437044c157821b19960be444388fb12ea029c9ce933b28d90be608985bf0b3e49bc0c788f6855f044c157956d028a167c50188fb290a1c52157c113110e18a4438421b822625bc47a85bf0b3e063a09ec181119e0bbc43686c50b3e0c8cab688ca80430abc01082a90032040408981d1027a086c19184c3268249e433982f911d607dc7fc42f9820206d417c8b1e8437044c0c08305043622e4427891712260b9436388eb02924b7c24ac75d0fa613aa182c30525ae25aa182c1b50d924b9408981d120064a9a09ec021020204f443992d7110504f60c082ed03a6074418286990ce6213c16f813d1df90c160c082ed0646249434a81d303a21b2458f8efd0b1e04f416f86a523b10086154810119964c742e580210a3a0c144278873122606bc053814514061c543df87f7072e125448f86c3267a185c486430583020bb436e81d303a206d4364913f0eca1ff418288811dfa0c8409e867305bd0c8617c8692860b06d436e92e505f3163c8ec42eba03e3a82154d01f1832074480442498b4a06dc9474163814e4da200cc1630a9e074c0e7824904860064154889d056e484c47442a9851e0acc41e401983a614540e78019108e4b640f980832b9234b4693874517460db448182b111b109260b1826d04921b7c17c424982c6090c0b1810123b20aa4124816304da163c80f887d263a1abc33982eb122e06d458f42eb8b1e153c0db82eb0d8e1a4c41087d309da11ac333891f11ba2432175c58f036e0c143b287fd0daa1a4a154c24902c609b412182f905d609b40b182f9108a407c98e885d03720aa217cc6a510f90bae422816302020aa40dc8ea110b90aa608081630b960baa124c26d03021c0c0b1c1630a9e074c12490131e9e09d4293424982c6074c2e1827905023caa10dc1b700d2245a0b1c2f902c6040408981d3004e073c0e8801904920a3c74982a9054e25ec357819d05be214c314821b12e2306493c80b28493153c08981d303a2)))) (q (q (ReplayFast.packedGroup 6 0x35127d3c95127813e5638a90a29f270a240c2828c914b0aaca6488a49aaf355c0e782a69687439473383c72149231ea6488c693af275c1588b429f1b0f148274f7781f206b27b9c47517cd170e2e18c0e82af00940ab93129517095c16b464384c6190c13242c195162b0454082c115253236af08b8708f62df242ecfc9191a488442e410f88f211fc0874f6f8d8e48eca554f5f8d8e48b42754f4f9bb642941bd910898f331e426f4f43a8ae098a79fc2c904c93cae25484c69e4f1ed40144f258f620c82756c5a70b523ab270ec8d11c393c862e385c9055e51c278ed3ab08523412307c06f0c1d3c6e2a98cc69e3317bc8ec8d6e9e2312b42634f0b87a6342a784c3751b453b2e0aa84b69d87067404f88a498a74fac6294ebb9fca39241088f569d6b0e1c1f84ccd8a82397a629cc9b18a608446664eb38d8e48f2756c84d12e13a7613392169d2f3fec1088e689d27394c1088fec9d232e249058be681bb0bc406e82ec9d073fe41088f849cff3a049ba8e73803a0d9a72fc7a50c4d392e5da8e4b177939760218dee8c8f191c2ae4e59a486382a728cfd71c7208447a14e4b88ea2ee2720c2fd035901b601b806c9c7b3f547a08213207d225644a8f1698db1a9c6364e35808a56ba714c213042e38a2716c66927a219ba6d9cd9b042636ca70fc26d0c55387646782ec9c2f143428c862683b700d40ed4e1584fa4ee2708cfed1ec2084c8544e0f914604d2701c2171cb538062c482089bcf17dc7c54dd38b12137a6e2caf324162b5a6dfc2171f2936f670882151e4d24ee064893b0359361e8a08dc30d7d361600a83bc9af339046bc82151e3535e670282131c3d35ce5dc92d716f10b56090864c83470b540d14d6d8afa16ca6b3cc3b03dd30c6618800092a325446b0c90104fa3bca6adc57f22b9355e5ca82aa9aa72e549554d4b8afa1a226a3c099282d1cfe220873e8d0b0264106468185be1a043424d45982e3c2a69fc25105d934f613e8c6e9a771ad4354866a990b16bc6424d378d020b7a502ca05107934d682186532155076675f905120b6410c8bb924703b134a62a08d23908a16b268dd2250cd219040f74cf78b1233da682c687286102ee3f380ba99f71e948e945238a4614542d64cf7859a082267ac7b923ed33b61d6915c99d72b8c30c8bae99d356b48b74ce188be0ff40d64cdf9cde194c7394cdb814e28ba66ac6db10a5334636d9224998f03241b24cbf998e0d8a65ec60f0d6d32e631b9342994f51ac2124133892204ca648cc911b0e0deca954c9d858a45ea59ccf4d16723b0a64ac5cd0442044c18086d71192137a648ce511cb20dd46c24c8d90ba11047e44c8b8afa3216340852898f34c0432385289227244c5d74c738c6e0acc6704c718d8655b2488c9111ca20dc472c491186ee244262fcc5f1ebe0dc47b44c5f86ee0dac7bb49b993a227f415a89b884c3098416f86858d0a14a2628c26105be1a1c2124c4ba226194c8874c49a72a503a378c54b0de1310e2538d88988303dc8fb4c359c7a194471f4c2982ea458a60cc441216d305e21e843f2185301e32990d706ea37825d1cdb920ae0dd48254b958c92191429442cb8442044c18081ff0596228c0d644bb82aa12ea5abc45521592cfe106851f04d5161e2c384de967309d48084b2f9cb6394c1b68e68962f3e547b2836d1ee52c262c085289603137c16f86050c99281e16580991949281616581ac93e3182434449d7965a0acc5c349bf8ba222b49fc820c88bf019422f49bb812a035a4b2c9651376426432a908c9377194c32c9090936f06ec0bb497d807e24e24bdc65320e525e6834907f06da41d24bbc1291afd25d67f98ffa92e7113c1b0496d9b8225b483f4971919219a24b7c0ad015626124a5c0a714850c4e189894b20cd25b61ba907492d751d471d4967a2ba30046834965a08240f4328903892c321142d94891931a27244488a0892bf1cbc8cf43f581220fd4103495d811e02ca49ac9351c9513260eb806f0c0a0a8c4228528863f0c7c264495b833e065c0bd495982e205ac0d6445988b21564152849b0c99254e8c784c6872310f48dd83910ef2002437e87b292a32404742494f8a8216ca4a6c0ef165d252e83b837b1b7d252622082812771251e0dd8754928721fc97a84fe9283152c49c48f991f2420a49fc8a3107d24f602583e1016d24ee22b8360927314c466a4937825a04bc0d649358ca6393a12dc25b0fc924be3f380b69253335c33685411191249e46881ac924b051433c933c923f067c0d280fe923b0bf412b87e7005d246e451917e922f26dc4f382b51399244e1598b34921b0ad44d9490b85e250fc144490984f609fc7cc490781da1406148850092074fdc144490184f609fc7c548ff8a7a32fa47dcb83056a2cfa47cc2811d8d23de30282668783161c1e044b38966068a47ac2d5041923be46984ba91d747049398d3e8ebb1d7423f8477162d23a60aa83b1013d239e473827b04de3aca473cebf04ea403246ccf251c1e08547ce48cf82ae054c01748cd88e62b7a22fc45f2651232e04d83be9187558497f48b9832e4b0245ac2ff023e06b244ec4990db255c244dccef26e11a0e180812103761d54098807d11a10ece1d9868322ca102a182c25105c20c12445d36124f64912443c38308c5220e0e181212a35220617091ca90fb) (ReplayFast.packedGroup 6 0x45dc63f4875a12a21d47b6852f1ed149f646f840884c70bf41314b4d82aa2d326c4c1d119da36227cacf951f0533b601788df19d949d67678eef06f6365a080c10104c9499604a806180c2035a92fc47516313ace34f924c8b2f494c34f8eb289cb165c2725073a0e60e3a92ecc4118ad3dce5f58f7317c545be671916f2835492e2278428a493113c8564bf9833e065c0bb49f797f227dc5cc871f181531e68ee86b918f10cee04b833aa48f5424923837706fa372a923d0a706f237721fdc3fb071d237e06788dea487017c204511fa22242ac1bd8de0a18f06dcb034f438812033ca8f4c159eee20ea424c47d08de3052323c3590c8d190e52c847114a112ae43d92371e3612ac41b44019092190c2008f42a187027c09442d3835a0b4c8754f2d84ca3cb284ac8750a7a14cc8634b339f3e2ccc7b34c79824211943538c78865757e419590c3085e447a845d08b212a10ec8364c798d5e1ad463c45c38b862f1a866d0cd1ec1232e2bf88ca9c83390413345c3821e170a44dc89b27ed48f619d8b429d933d5c13d8ec8a16305c40b588469df355f48588ef9086a3b5a756c6d700323ab291dc2e12b2523d604c88f484e31624168827110752d3646984bc959348ec56482b705622d3247dc8fb17b900b65be8bb313ba00b45df523b95922cc41598b9ea46f067c0d58f1aa45f48bc579523598da4a42917cbdd056e2e0a6ddc0510a9a36ea916c46b28210576846801d003e0572913ca33056a296273dc6550cb239ea0b1c1b702c5488e4a592d71e5148865cd8b49056a303a90fcc8f09792b2e48989b315c60ad4565521b97e611dc5f64ac993662b7415a8ac896a3070c8af41a9819206b40d480cf005d244e48982b1056e2d42768c57f1da12cee59d8b79056a2ef290acb9525212766029950a81e32de45d989d9177a2ed40788ae8a41b228c8fd51fd93ae47f242ac09510a947f68fe89b2a40f22e411d51ff84263a928fecac7056a2b5a8f9c017280d47c6a4d8a04a3d302c405788a2a3cf34142c5913aa3b725bc8f341db8ca614bc0ed4e73876e39ca8e9c0931ec5474687e84371de146e673184371bf1210e2288842a36b5144a25821328410f361e6839722c13c8679085ee9297252c4e651afa2ba408406983648d1f1b2434751a1a5aa131a6d9cdb31b8d465e0db84e6a3234fb46e98c989d870694761505f812e06b2823d3b91e890ee69c08cef07713e3682f8f8d208d46366378f91086e3a3a7b7c5a50cf63dba8c5d04318de3d1281ad04718de3d227a0cf4118de40d26ddd1f30ad136566dd82811b2945ce3dc8424857b004c1b2424b857a092c0ea516da2da02b40558988a2db297405389e89c7f54fc71f5155980245528b2cf7704cd456e2d282c288bf0f8c05c440b88be102a824c30f19ee137a101c20304753b1606192349d7b3b1475e843f20910ab65ca82aca2ab4f2c1af8d7f0aae0ab28a6c5d7229943be1e290ee9fc73e0c88282131fed3d567aa908f04263f8a7f7c2131fdd453606a823a9e53278c0538a549c27137c2a9864c8e33384c38c8f28a0c714c429b9062a29349cc9b84ec5887610f4762514790c24fda5c6c59f171944f6187830d19ee072ca6d913d09be0a9450251399eee09aa0aec15d019102f64e180bd196544d63b491318fea43ca61acc351c85153e2a0854f0c5944768018d2aa237024488cc22d29e543fe7ec905904263d1287bc63f19ad43c68788cc4a1e7167c2f150f18d3e477a876c59f23be470c2f140f981f20b72875cf7704d1436e71b8f41042e40fa810c8b108053516734836d1cb5001600295268be744e4a5f85f2982f351460b4e6fa042406c1b690269b7f39bc6df912aa12f54f484b50038a3e400a846d08d06c943361bb8f869da30f5c6504e47a11e3b4472348f991f23d4a7b1c5ef23b253fa743ce871ec543062998ce78a9a339a85acf871cd2085c88750af8c663bc23d7cb35174e2e843d78b5ca133420472282171ea542467be83c91f11379e6f38f34869b1b9c1a6508da3a2154a78ccf1907d142263619446a0ef0d4c1d585289fc306747f05073880e42b2833c17302da06b2827c155097909860a98260a08b05bc0b481aca07b14349175039805e3dde07a8f7698bf0bac2aec5c90ab92c5e62f8b16a06743d428f959aa023543c3008e4181f203d472082648b0f161c1df41e9a02207a22c3c5830b0d40c62538426a05b429c81690e685ff0bfc3208844a03340642c54df7808a37da58fc69f163d40b61e38e6890471104411501f8b120fca457c641115d34ee1578d3aa0334df43974d3f851a34fc1444e5d807e39726fbc03d008237da809d27305d940468c1834c98870fa462183eca00714442d64ff3a0ba0f9a7f2c8b108113836a89803b1c193f860ca817687230de41c8482384f2208a0edc43903b503c623880f0873710dc1cd4fd7832e0c7260cc43f183125dea688976913f1b2c44f4f3f8c123cfa7eac04b2875173e0d984e68767173c1d94fd3823e47ea20ec6cd08391a86022939885d7006417542c789121a82032c065058d3f4625383d10a1e0efc0128fcd8a2210aa7e4c08100f6198600c802e8c1f075c30745098872198220ac509082927ce0a989f29f631b0caca48afa99222ba319c54d0c653b56455855c92bf0f0c4af4c17a16e305c76a4d458876)) (q (ReplayFast.packedGroup 6 0x27423b0c59f24de2e6c3b081b5163d281624c86c508d61344265859f140a165e4c489f90366165a502c59f24de29b40d780a70d2a4a7c5fd8b6b075244ea0d0c19d0342281281cd1091bb63e1443890a4999f40dc83f8653210502760e98ccf013a40e2270c26d09c223e24b4c2f512d1080e29488ad040523a647495b509a13ad63588eb523c1321e1968bce8beb17d464349698cfa13544b4549187c652164a78cb50af632dca40c5411ada0fca1ccc39915d142265c09089148551e646193e5248d42c629390b1017151de671937d24853d0e7a18d30a8db0f4c945546393ce277c23a89e2a8c3009400a81ff10f951762a29318a8af40f41b15451911a338aa27c27b02191cfe13f873e987f14f401b8c3ea897150c9e75159a2b2461292dc3430a1a502c7bd925a8137026c49b5127938e0912877d0ef224d17a646f85e8a47f100c8ae8385070648fa94ac019002e007c67288e482fb05f4672826882fb4a540be439995d62b5c4d3839915e10af619e833f0a1a0af28b0d34322c107960f28244a8875624122543f88a606b2205c1a5081550eea058e789f4707c48a64a75a68a29d27a5cf4b0cb219547d15435836e45129afc17f27564d7aa18d06b067950be36b942992c217ba03ac0750ea1505e31f84930cdd462633485ef0c7618f417543f7a3121dac383879b07ee0382a07c3a907ce4cfc960833511a541be10b8f449bff2eac8374df187d2162c6bc4def9be237fc1098dee978f49cc17748498e0a037a2e1c40308120694465410f8b862f1c0878848907f0744451820d0416219c41f53e193ce029c52c489ba9364572430c861113509e613c93e0a487506c92181ee9f2b574c7ca405780ae035aa03c19f2671501617b82f316594fe65e68b7d177e1c7c4ee4b8d8b4a2e326dbcdb7204e0dec80d52b9a5724402645d57323aa322a6b9c36309120d9a340d5730a86148c8ea868092bf257c6b953f58a3e46729f6cf8b2226085c73653dd8b4a50d29e3d10b1cce085c7c253c186ea396a229c453188107862a681e08c07116c2ab86030c994ede10b8fc4a7534b5c56c53a7a6ce07ca9d2c50d26cd23a626588e909a14e8e23e8cb88aa7154c1b25399aaa63d82714c5391c511d3e1b0835f00261d3a9cbc0891d194e3e2148288a0a33afc821843720a12d165a28beb056a2e2259ecb7d167a0ad45e7516ba8ee0a32626cc4d22d54e167ff82131f15322e0c08c8aa7032e149058bdaa6cf075c037915f24121ada9b0d3cb2b2e12721dec51f07794d461418680967f29549058a42859f02647bb82cf167d31ee04c82cf18f643aa9a6cae524162c828b2cf7722c92d4e15882b716a5497e92f89b2921b24345664dad824204d26d0cda11b5945968b294cd04c51e9e47387a6a69334fc178534784fe31d29a1cce304764534a83533d8d5e1a946944e7999c607ca714ce291f4214d47d14e298a6614bc2968fa4919b233456b40758aca01d26dece791b7a38a473c533b9f0e443c1098ffa98272f6c609847718351a2e2ee868aa673069407f88de9c57084c7154fdf84263f7a999c3c309a14cbe05c8171125d3cb61748f2ca657382c7369329850237e2673cb9f13a22e646388a46982f21d467348f7803200bc60b80b284c7098c47b4e939d263d82673ce871df2339c7da46498c9220e294cd2992429183e30781eea64b03fc0c98134a6431534965c65925954bb69768ae2a63f23e44d952998992354a11ac2351375430e46492d8995b32b4146491f8476247c43e435386a63f92400c6fb10013d760f88394995f32bc9a886650cc6211260bc8d101fd26fe0e889be8d2b1b1434a45f388d6305a1dcc72f0771098623585f2805700ac1304c5188523142323c5d30c8d080e06682028473161411c4b0983a22c22580c2fd1601259e1b489669b0f06bc94c456f89aa15ba63ecc7d1b0d338636d8970937f26fca79491d83a62472264c1d30991006e2a0801a8d731ae46704c5181f631424bdc97b0b620f841e18369218525ee4bd854323aa18524bdc97b047a3d7404192e09ebb020cad4497b8b62020c1e1836911f209140f98229051a25ec4d94e4f9eba393a861c8f926293fae88c82709e833d046764f5d9fd608447ae4f4186aa49f251fd251147d39468528c6f1f0925ee7a08c6f12f63942761c19d034a430a5cacb951d853d6644d858129612dbe55d8b6f24a230427a0cf591e8124d649a8e36a62b41a46378f52a627079c11d5311814e28b2987d405034a4dfa986c1e310f941be88c84de81f3099c07c82649d873b0c155497b92f641ba7accf591eb909c613884dea0bf078c1224e3981562602702ce392772381211cc239293508ce11982449197232c82f951ea617078c9e5530383e2518a432c65310c94bfe03f8079005d4bb60db89a4a5d753a4a8c86550cb244424c1c1b713053d663298f58a5d3150c1ca4c8b99160b7269acd35214d4b8e51b8a71056a291a970c38f0d7b506c0f941ab83561af48ae5237832e48da964c37521a14b061a985d30805027e0a6809ea57f11ec2388bec8f5f1ebc5cd51c1a2ba10142e98364a29345248e052b9a21a194488452a791be4a86458915ca52b50ac0bc5177a2ee00ee01d80411c1545de742803d1bf144567428f8108723e2a84ad10d21f210e47764f6d9dfe44a421c91149ed3) (q (ReplayFast.packedGroup 6 0x8cc6718cc72b2e3632119c52703764a54249849b003208cc8ce88d50a2e160c8af8399a8ee07ca119c5272382100cafe823286774eac19d839906720b6a1ccd2172b4e1ac48ce840286774eac17e801919c6331c28685170a324674953804703e50c8e0a782fd08520c8c94a842723ee1a1c68292830a32331c80c432388520bf479584c7094e0b7c20382db198e032428b949b23810b6e201823908090b5e0688493093606ec16b82db0852053c0bc92950a4e109c1b086871a0a406494142db85ae0b6c0d284930852034424c814f05fa06ec79582df10aa47ec115805685b7124c21480d10932126c0a782fd0376006449b893b106e310496a8d050a32144465a82e320320cf44778d0702ea257a16bc0d10932126c0a782fd03760b5c3338937116a046c16d817b077244ec26342db85fa053c49d82e305ca0b6c0ba84c70d0e44ec3978e9d196a402216dc2e505c6053caf393ab1a0e00b484a90110f4e0e6216bc0d1029e0bf40dd81a505b605e416b892e85b70b6c068849902ea131c89d872f0676402216dc1a501a2053c17e81bb02f605dc99782d7808e22e2068c14f003206ec068866723d24e2445a82d7064608b416d4323803206ec068866723d221440a782fd126e26dc9c482d70646046c45a85970d4a17360f982291d3a400c804459785fa22d449b8597223a0fcc16690088b2f19a48a0863b1d3a0fd611481f286471b5c94685cd109a462216bc14f003206ec068866723d24e2417e8937041e07cc16b936685b71ac4a38810ba0220b7a068c0d101aa083c08580d101aa1e52158d43907d1042e06888b900321b5c2e580d5029e0bf48ec91891d0201f442688df05ca2a2a068c14f03760b6c0bc80af056206ec0a782db02f60b8c0bc80b10142124c24c849b08d6042c191814f03760b6c0bc849b28ba0342191d095048a08ac62888668217042c19189d117362e743f08b8e8647482c4fc8c0d0cae2fea085d3810b3e4fe2068c499093606ec0a782db02f60b8c0bc80af01620694249846b05fa042c9c0859f27f208cc12280d10456219c62888f7212a0b241f9410b893606ec0a782db02f60b8c0bc80b1034a124c17e815f04660914068822b10ce0d840738c5127ae523463f82c907e651bc42e895110ea042a16dc49309360bf40af84c306460b8c0ba83f50b9e0b6c2cb8233048a0344117822b06c222e4a468c7f00fa51bc433891f04f6039c164958f07e621d22cbc4c3064605d417185cf0032165c2d385a911921b5c17282fd109a19a22e7c49b27be173c34b43f5864605d4171849b07ea4f7c3398697a01208ac12246738936173e36b928d18da53dc3a2854525b10fd619181750986124c1fa82dbabd210942138c510a3e144416d8c43192a47521fac32302ea0b9417184c305fa0fd475685978dae4ed478c43f58932126c235864f270248e4122822f045641448049177109a25441e7cef91f6a549c88a4323893606ec0a781771faa124c19180d106c202c411f81a510ce27cc21489790932126cac9846b1d8e41a483c9381086e48e2191c1bb029e05dc057805711710b6e2128c510a3e526a16bd58724490ac645c823f00ad0a7e31d863d0d5e0bf4249849909360bac2688c59098e06ec66382b119de124c31e84990c760bac26382fd0d5e13440dd849b18b2331c1588d0508524f7c3208c270bb6193c0ba82e51c8222e40f8829f10ea3be476089571f6a3a1c2a68567007a1fac396825310fe084475542b18b024064914925c853f12642358597053e27e44fd86d7030e2c7a14fc5970d2e124c24c849b08d6173c6028c0d16921b5c121863902322e6c36481b50d821d9c3b587b10e961c1c3c892af255a2fec1a385cb053e2c3c158829b048e0b5c0ba82db17ce254c05585a5079e309c06f837b1bf90b6e9be95fd07ae0f446f842d78b961b5c0a782db0ce60c8a14fc4930932301408c863903760b949c482d7048e0a7c0eb81f300fa01dc096891c85af053c8d082d707ea20a41ec88588b9f165c2e7846b232e1f2c3eb87570eda1f8c3b08b9d0db655a40c38b1116da3dbc5f484c31816464c9ac82471dea2d2a3b0c6d708d6465c3eb876d0fc61f442da87cd0ffa165c2e7869709261d844f68187172e27d411f8a9a93eb1b5c36381b725de217c0558b8f1712172c2618b992c2e17ba4f6c24316b11d8623591970fae1db43f187d10b6a1f2c3df87570d8e06dc2e784930936218c7b782431712130c5cc929b26e607d410a81f7072e4e842728a9b171e02fc8b046978932126c23589dd17962f348cb87d70eda1f8c1218b7c8b9f165c2498499093611ac26884cb0b9e293c4ee8bcb179a029c36386d724164daca068b7d177e050c17d923307522d8406995fd0d0e154a2e7c4990b9e1a5c6068a6d014e12648d1876b0fc6090c5cd469788d6465c3e687d70e2e1db43f1869714de090c523469782c6062450145cf8926126424d846b131227e44fa89fb0366173c363920b0dae1f2c4e887570482265c42f939d13da271491983a90b961a1c91b84028b2f124c24c846b0b3e48e4502840d08523bd42cb849924721b142cf849308d628dc53681af014e4bc434b8760946f519493187cf14d63c9451b5239893211ac3b086db030e48e49378b6b24a21a5a91cc9f9138a519491c85788ec31d844fc8b1fa416) (ReplayFast.packedGroup 6 0x954174864101a20372700c0d105d1095608f959704aa0704ab34255ab2e07ac7008ef51c1e565c14686d70032095431288ab099217ba727c1bb2acd38de0cb95669c1f417cacb4e0786ee56fa700cef5050634ee320959725b2417a1fbc1b50b7a03141fb87508ba3174469d4c858d5e32126fec06f19ae520496c492780de06ec4934df5826e01f47074df19f4e4fa43d34d97823e45fa452c69d0cb5097600b825d1149363683b92a09b1310ec21e8ef29a2f4d441764ce1ac16442a16dd37d0b160b6a234c4692835331e8ed8df51c0e09ec71b495180de2542657c07702612e669e68b98995312fc4504c5b8872316a629cf4b2b723d1a356c07700fa233a16bc06f195d06663298ef280df066416b806f03ae07cc02487850d5930b639487ed0be92bf614088008603020c1c941f987a22bf20d3c07700fa00ba0cccc53034e066418081f90d5a226c6168ca8993714c499b4c5383f2028462982171935314e6298d16992b150449488ab07e531d611d914d1a9931c62278c8e98cb194c6324bcd979a41c262cc37d0f650efe28f83be9887113c6214c51894e0ce2626c3310ee61bac3ba87ed0c4214148f54c43a062009486c4c4186f656ba613c0ef1899306636884e497a330642f99128979b3f7c7a84bcb9de247fc742425b84b63a1401a8da2977f536c17d4b61998a167c36292408817162c41e8e0129b6102c26f4b4b8a960dc42b54b49a79e14347bd4b1f87be505257ecfd10ef6005400b9032940b014c9d84203940a080a545c2831af928de29c8c6b20ad200602088ff27b220043954a05a2120f0ca0a907e93eb05c422989588b9f1cac020828117a1080e2e78e68804f009c10141a1833e0682359c5312a290b4e35982d293e7046c9eb440b8d6a102a11ac05f0469260e2c09228837306e44c149ed864a3da2458c8b1235d27466c483389087210c67a497187964742304c3cb23710bee17d90488adf1b1c2b742d38c120b4a4afd1552045254642a820a923f269c5108c7115e124767c38f091ee123de4e79256913716049f591f08fc346b412245d3abae1d122e0c1bb11c914762a18f0a89573a0c733435da70a444a12dc0370082365a0d5c1ab0d9a1b3c5c141ab97ba1b545c3410ba58214341a1810b0a2e14342d685d322ba033c2e0810b04b6101c74085170a1a147486193650a3218bc0d582830c290d6695184ca8357174c201835903564b048ae819f032e033c085825b0a3a17b41ae936507ce12ac03e933886bb30ec085425b8ba6100c1ae810b0fc2057c2e0864f22ba033c2ab81ab080e152428e85190a2e14341f795730bb60be474088a31ada0f0c44d8047005e430c0738d2b04da096a451c8a31f0e14c47b048a38a6614fc853425b84b6563c7778ecf0ace4bd42bb425b9f0e3c7c7be825b0acd226e2e9840306b20d742f692c10fc206ac28b850d0b660f9c26180d12119042e2e085d322ba033c0d2819708060d641ae92c10356101c08581352302496c1f2936501a2130c107908c82174b0444d85d308061704960850d080e06ac2ab8341233e4f1c286942f2546147428b850d09a2449cac38ce11f4e042a44dc50d06860fa22e0c5d322ba065c0d281350ba6100c96083590b821272414c9a7014e28822e0c5d30806457406781ab080e20a444d88a30aae145c28685c10dba50a244dc50d2582174c20183431136457406788a3032e0d642ab81ab0a2e0fa466583e7098a16b470b86dd09be057414482c90519226e2e9840322ba033c45184071052155c0d5850d11361b742f789610c5601a412182f11fce393c81b88f918e9228e9b2804700d202da44dc5170a1a174c201855b22ba069428e82ad032e067c1ac8557258206ac203807d048a472c40986e10956137c79f933890b7256c1f18bf89053174c28b858b11351f8628694128f2b216c7b64761a3c256ec2c6473d808e3b8a397c289288a4fda35cc49f1d1919ce137902a8caf362c9e08e688b9f0f2487345cd833e402c8e045978f9214cc39386eb0ad2325c2a68fba8947067c0cb817888d345ec26493ca87731504033855b06ca11541b1941d039e199442285290bfa180498085d711190ed62ff84528767338c8a6873d26850cee2d48ed505d50c8e1bd8dd685fb1b5c68d42d780de075c074429f83d64852119c1bb026a04dc11993c8840b06ec00c89b727164bfc8eb410ba7522bf2068c0d1026e01f40dd80d1026a2c9433691e1034a042cadd829f0dae00644518205125217ba14fc0d1026e01f40dd80d1026a04dc592866d23c2069408582332792214416582448467006402391e927dd042e0a788c50215034606884930932126c0a782fd03760b5c1918233053e3bd48d084c705c60b940ba86872276479c1da846926fa03541f986b90cce24dc96c811b0b990a7e16b833b26fa083c0688499046606ec16b833b098e126c249832307660ee414f8405ab2e07c48af43b9803214443008970853f0bf40688499046606ec16b833b098e1a1c9be849b09260c8c89d9019118a128c1d980191c82099c1ff801707e6137c19f89710a8e0a7c122433b8466034424c84c705ae124c0a781bb05fa126c66385d30a32338cacb849901a20c8c34391f907e63904172828c846706ec24d84990926034416b8323029e0bf40bc934b02f64a549d582e30676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c48de88c30eb600b2346c13700fa13f40dd8dc90d1a04d408d84c1110646f4a8b91c10d52274474f84088eb7213c77d474b9d9a0dc476b468d8032004c00e891a8cd7006403e857980ee249a2b1c13700d24cb2064c0c906c1157e31d866a89ef44d43f144af80d60e4a183c047026d01d603a830725462ada183c997060e49bc55c4307860e2a8c03a82431536482c235847319ae18fc559430b824245fa183d59900e9060e916911680eb060c03a9327156e0c1c96b8a9a860f090c0c1c24500ea498455c8ab7132e06dc0e080751576020caa28ab308ea25543e787cd0fa21ec43a587fd0fea060c13690f3198a498c2cf855f0ac61a7c2dc8a151fa647ec544811506423d7c2bc92fb0ca63b920c1c9971576070403a80832a8a2acc23a89550fa21fd43e687fd292a43c203ac07515622a8c55d8183156e0c2c1218a9b132e1b3423f80c52822350415a806b15123f4c183430b95762a8c55b847f095d0c1e4768a1483070c1c2468ab3154601d45588abb0616060c1218ab88617265c54d807515620314185930515590c2e0348a15060e1234559899700ea2ac40628aa31576060c55c858512462ad2183c07515762ac455191bd09fa2a6c1838ab903060ad4559895f151101d65518abb132e01d4235847f08ee2adc55981c309fa2ae4365856506162a6c0da84f722d21a9c8ee840d0eb62ab42ce8d130bc628543f887fb09821ff43b68ab5061219e432a868c8eb713146658a15156a4f34a24938c86172aec551807508d611fc8de8ab680eb01d418584af95722aec5518ab70aca265c366939f22621f42185c075156e090c4cb8abb0d9a4e7c3eb876d06162a6a03ac0751572090c54d8ab90eb62ab44cb81b50b961b742d2930525ca02fc55a90dd0812070c27e848d25a212b425789468eb72a6c55c8997263a332c50a875b156901d6551807515362aec2b286cb14fe43cca4a87f321da20244524a7f8dc2265cab491cb142a0b840d78a9111bf029c2cf929e80eb265c5518abb00ea0ad40e18a8922be2aec4cb8aa300ea0adc53f82b51512047c0e1811300fa01dc7b4892711be559c0914f69932e01ac365957714293d46588861918213d2e2cf924c87830f0451983ea9d1308c41224795a2021e54aae8ef29cfb37bc10a82171cf937ee7818dfb042e3a2278dcf1b04893d1e00991c09e5720a4792c9a715ae2bd41c08aea9d3f0ecc1224df39fba0a0474f82111be53c6e2ea9312860f2a6c55c8ab1060e265a78cc1f125213326a2a803719913c2e4d68b1115ba0e045814c6792d63c2c63386531e8a558c10b82c5194a4162633d3ed1f1608446338ffe9e1742d47c3821118ce3fea784c10b281657f2768c8e91da24372771cd252816145c0858ca11dab0ff44744ec99d1e0e6c7c8406f80de4cba64ac06f1929102e037840a93eb01bc4fa4ead80de44e21dac06f0769026e037809a9d5701bc858485580de215274ec06f2921397e03794849c4301bc89e4dff80de37fa2e1c06f0b85154e0378552859f01bc1674c7b80de31ea709c06f22c9114e0378452999b01bc6664e0f80de3faa465c06f119510060378400982b01bc60a484380de210a6e9c06f22e50576037815c92b301bc4ac492f80de24ba0d4c06f035134ee037908c9a5301bc7094cf580de33d2691c06f21d5161e037858699f701bc7bb4cc780de419a65ec06f1a4528ce037933c93ff01bc82249bf80de34a24b0c06f1cbd251e0378f1a927701bc49d493780de33ea05dc06f017523a60378936914f01bc65e489d80de251a031c06f00c521360378960908f01bc42640c980de032217cc06f05f10fce03783f2908b01bc423484180de211241fc06f108120f6037883c907701bc41d483780de20da408c06f10211f9e03787e68f7301bc3dc47a580de1e9235fc06f0d7d1ade03786b68eab01bc3aa460580de181207bc06f01ed01660378058907301bc45344df80de137a0d6c06f0359161636e84bf25a10dce1be8372855f27740538a4e84e301bca1f4255877607ba106c2b51465082e048825526ca2274474820d19e20fd41054255913a23a41068cf119320244058883f05ca095c142420d80de02440e8862504aa06ec8f480d1137e04d480f820c84ab09540489365026e1994331806f04e216146e9427180de1894311809103a2082c15788ad107209c4434828491d3024431595911932082c068936507e9227605c889d0c5656440688c98913b024405c80b7008e04dc44e80d10cca198c31289bf2321227604880b7008e02e40dd8e1707ea4e9a317ced91ed624848594405818a27fa1f6c0a714750c4e0538a5684bf26540538a10824f097c77a812704aa35f400b801f004a1804202811f2b2e00646959591041a38dc493908123e63882093c12704bf1014ac98d3a824f3bd412f82550c5e049c0f89596824f049c2a28e0f04aa1014ac980d1113a565c77a864120be1b5c4788cd70d56463c235849305a2132c67183131c7a3b246e24127880a564cadd849b113a11ac12a80d10a8a565c2498ce303e20c4c6e286b10a1e383c320823126da049c18986b10032482416e94f3298e005447483ed198d383e77a825f2b2e0064707855528e215ec2a085289c1f095477a825f1d061014ac995971c1e1aaa741cd2b2281383e36b905e880b383c0e084049c1f) (ReplayFast.packedGroup 6 0x357a1d0c43708350e7e6418d59073e0f1c6b28537022e0e846a885ff18ba136426a8d5f074e34cc1e58d55087a0ddc3c48d432b3a322425391b706a22f221e5c3c71aca357c1d38d33022e0e846a88c5d073e0f2c29b85ff064a135c2698c71089e03ec644887b1a860fa44428bed06d213bc2788946874f31741cf803f06da0e9a1e3cd5f074235446ac839f0a62045c2a08c5d27fa0f1c6a1888506d20ddc1b6837b1aaa34cc619866500ba113c43d8552878f0f5c2bf90f5004a56721d0cc5d073e045c21b841b0f461bb43c58775104e35941d084c1078e350c2bf894e89831d1c6af43a187860e846a183d71ab10e7e62e839f06d234846ac93df0d191206a6583f319b110661f98cb6873f31746908d59073e0f74346439f822e1e341cf8049026d0e7e08b93d11866320c9b18cab1abe34cc299805318d6340a199c3770a620cc20cdc78b073d045e6b5811703361064690419b9ad61d6c62e8d59022e012c1ef833f1956357c64184d9087e3554aac8383186634cc3c08edc822f35643ad8c5d022e35941998d21033635441ef85a50d2d066e6ac875b18ba0ccc69083df0096136426a84d709a607e43bd833f0a2a066c5fd8c09180a10842f4419b866634846ac875b18ba0f7c0258d5f067e35ac26c84d709022fdc244819b17fe3552240d17507be012c19f82c709810cce6ac8d6b022e359429a875b18ba135465580450f0635443db83330ee2455c3178d4307b212023dbc7831aa20f0c1e28d4318a2084c6694783808a1694405475b822e1a363468d648d2f136426b84d300622f845f382c717c51a3610b8caa8903129c5f243a791161a3208bcd6b0d2e1d6c1d38d2118ba0da429d8885022e350a1d3c75b06d235ac1d383890706357c6198d3306961e0c3968c831dba32aa1d3c3a707ba35621d3cd550a861d6c6b5851d1a86232c1d386511abd0e9e1b484d709a612043db9157074e1c2c66948cb887e320a3adc75b19051eee1b68d5e8eb71eec3ad86971ad631746a18d210a7611043c447bba7be35623adc6971ad6317408b946d1a41045e6af8d5907ae32ac08b84198882320a08bc03f022e34cc20c87290eb5106626b84d30dda1eec20c8d5118863554328837709011e261e383a10f1237b2452c53b1899045e1b681171117460c1a547fb86da0d2a3adc87f1a051c2665183db1d6e02e234bcd1510d63562346c537188918be1e2839e8137025c04d45cd8d5e0b4c1554597854a07ca260c42523ee130405a4427a1de42da16ac209177e20f428b851f023e0b521decbf124162e321cec59f0b4a2bfa1cdc6671a450ce61ce84248407080c887431d893619b20acc95b0cd504ee0a782e302f503c6335920880d3173418e848d00d2165c19c831d027601a409681bb0eb60c7409d80692ab2165c2e68497091a12640ac862b07362be40788d2f10a22edc5dd8bb3176a2d7c427840f0d8a0524445439b837601a418e813b025a55641cd81590b2e173424b84990b6218acab29529268e31fc5c8439baa4a232c81641598b2e01a409d85b1063a04b433581590d2d04ee2cb85cd063a1234034813b067313040a893832952204c35295210972024c672824523ee4df41de413b863a12340dd8597067204ec45c8836867301a42d8413b80d20ce418e8499027633c48ce862b02b209b424684970b9a165c21387fb02be5554427824526fa00b43178ec9231a4694384805321a904ee034831d0932123424b85cd0b2e109c2a383390ff6057c427813b02b209149be802d195a05d442e413b82762e4434691250736432219cc069114a0ce480448a580d20c7424684970b9a165c21387fb233e2ecc5da8bb7081e2292213c7fb067e00c49458017084e229642790fc8ff7341c2e38deb067d171e683803121f5165e36e92e7063a01a40dd859723b208fc2f787fb0b8e04b4755884d92a24022078c62b01e22be469747fb837608fc2cb87fa908b183c0f947fb8dba17bc2e493a68b2f1fec0348eb7037617342f585c31a6230ec65a831d1cbe125c945823f0486165c0f893668b2f14ac75b831d091a1b746e992e70932165c32684df239e07cc2e6831d092e126403481bb025a3aac9c488451a5e52345a38ac8908b2e448fe905a8b2f4b9c2ed85cd063a125c034815f051e047c75585968ff70c7424686dd00d230ec65a849903762134326811f0ff6067c335915e8ff701a465a831d0932123461d86dd109a19340dd87fb00b2457a3fdc069187632d418e8499091a1b742f5884d0c9a047c0dd88b51c6e090c1478eb70b9a170c6988dd31cbe125c94585db02be08fc42288750b2f1fec7da8ef91d823a1c2a68df70b263bcc697827b0b2d164e329859310fd1fee43a802d1a5e5234a378df704fa075439587290e221ddc3a980030576194c81689ed1dad1a3677992751721173618e848d092e173434681a500d23b8c8fd468d863a125c246868d19c623a40f9468d863a17342468497098206ec277819d029e34ec02e81308b9b0c7424b848d00d206ec346812d00ba502c69285170b9a05e43adc047125d1a360dd84fb0d4a0c7424b848d00d204c445c9209023a50b46bb8d7f0a2e14648e08453097246722b1d19911962d0a102c75129aa32ca0a6c9b7029a081218ed11703760c746e48883026e1a3469284c1037620dc2b1806909fa)) (q (ReplayFast.packedGroup 6 0x10b42388a5c885b1b5452f82230a4a1b3c4c381b506121d9c4048a651112292c24b87b10e064ab2111c2230ac22912111c6d50a4a1b3c15a82b7146a288c4c3879d14c622c4525885f14ca08fc509842d04a2484c0eb8ce3044646c43b186c0844709444c380c313de088c52d81f51a1a3414267442d930e292c42f8a65047e284c061879d14c606d429286cf147a44fc3b191b10eae10b40eb81f7044510b636e81c3023e1b5443c9291054e048c35786b5048e464c5308cf503e601f403b904f02aa10b4017485f930e1494425c56509ed1e7629286d514be1e6623a920a8dab15844428a448ac3149432785608a4b299c09388ef14ce149452286db038208f4445846b0c9221ec5254649810603a48eb91e1114d149651a88ef0c9229944c381b709c6299c2928a5f023218e43ce8a4b0daa1e645738a5b068e4df497c8a128f3b566453346498486192442f46d591de299c239879d14bd192636a8a5b14ce11ac48a86d711de19bc8f0863f14be11cc5258ad50106192236aca4514ce1b5c47786d51096297c497885f91de482c52246d591de1b544c381b7149608fc509885f110a297a497c46d14b9248e2a6859291df299c9518a6291a738cc465c69f1b1d15862b088cb14c5158653382430ac20704041954514be11d4445c24314ca261c97c888a9197090c53392610ac122c615a8877146922b666288aba3864e4a2b0c8ab149629942b286cb047a261c50980c30e1e15843f981d71012222452f93cb146a18dc9ff8f7908d646f453148ab94ca292c11e89871426030c38785610fe61fbc0eb88092362471c45581f7147922ae45591cb0aca1b2c1708a230566186451a93bd2796297a455ca63130e1b3423f939f0fa21fd41218a650aca4eec445c23d142522163eb8a4b0f3a299c4418a6308fe482a3cec63f0926335c3ce47d78106124409b479d94ca4a8c292c5250fae1db43f189868a4b04844c38525068e298c3ce8a5b239a2214525479d8da632cc3ce876d0d812216274887b88f22972422c193259920fe7b992bf17de11b45f9482788524f2c0bf481ba00e39dc1088f9e9017070459247fb8a5e2bf23efc65100820a0447f92f70e5214143f68c9e895f0d1c25747bb8972561c46947b79ac23a2c13f8f9e8f47167c57a4783816202bc3c147a1847e4e9a3cfc84928fd1e26355884488c311842ff8ede86770cec130478384ba00ba272c6cd09c91e06725921b08e611fc5f7477f837655023bec3eb0eeb162c804475b85120b9441d474780320ba46429216896722e486e4345868a210c67a883f11de114425947218546137a379cce121490a9615281ac8ddb06dc23f8ec528fd1a8e29b8811004a18bc67d469781224d92316c601050618b2346cba12a062e92324c1f3047e183a013c649004d1a2e87e8f8920b23bc4a2790a88c5f08ac10345f38cd647ea2f4d46f2b1e31fa2e0c0191155165e1108113115914de11694da82b348149018158816b02d434544d9816a47d226bc0b52611135605a94c489a702d439044c1816a1a8a241c0b50fbd1166024878c885b025c45a40f1837605e46bb819f01e1106e08f892684ef41847a48277201d0f2eac381ee878f17cc5e88efe8743516c17842fd810614742bf8c3b196a253c1c7839503e6019c2f682fd074232841e382f9095a495426343c783e611545ab864d07fa165c0d68cc718c10bf611f82fc874300642f5851d071e07cc03385ed048605a428e857f072a30ec4a7849b0922482402685c105e20bb448582891a7e0b2458041698a3a15fc1c781f30bd632d412185ed072a253c05c8ca319ba05bc0b483fd035a11648c782e90512047c60a439f9f92502a17bc0b502320bdc3e787cb0f621bcca4e832086770c9c91192d7139a4f140b187cd03124b4a130c9e314aa2e0c0cdc6c911da062477e402d8336150400c833b19ae478449495bb0c7618f431f857f0b4e02e4672839f085a0e848709591005a3a9c4589181072900b64e394d728f200b4130910087430cec66b863f0c76006449485a719ca066c8f0857f01720e7c21695c118ad0e7e0a8921e8677066c2a086d70cc621042d9839f05d6006464a8e9d21c20cec0f8855b1a0e0f0c741826d1ca10cee00c86d70336198c4208c9505d60f6c0f9833b1d6a042c2498d24873f066c331834b8bfa0be20cdc5eb033608fc36b8d1b2312149a0cdd14105f218ec31e82eb0cda07cc08bc08f230102d60cd8d331abe0e841a58d55079634841bd8cab0a660e7c08b83c71aa2113c63884291906039c3d38c6f2b1e0f0c0af80b4878f0f1c64143cb873e045c02583a787064aea1d0cd0318660d2c6aa8d5f074e066c08b8d3319560e1c64182530e4a1e7c1d08d511ef6113c6388d2501f63b5408543a7822e0e9c61993d11a410f1e21b8ea310350e9e6aa834b9abe320c1e5843d0086135c269837709060cca047c08d011e23a20cdc19b078e0e7c08b8d211aa20d2c28785411aca357c3fd877f0f1618bc6a18d011ab10d2e0cd8d210f760d2c37387e5078e35440cd8d211abe152c8f5864f27fa045a1a5c19b074e34820cdc19b022e151498c839e83370e7c02581170a8a0da46af834b21c21e3489b877f1aca0f0c0cd8d42878f0f1c1e5cd21022e0e7ca008d58878f0f1c21b8c82878f0f1c20d8c82878f1e843be83a78ff6) (q (ReplayFast.packedGroup 6 0x16c42268cc91b212fb603489d5015604dc03580de97cb3f845fc85f297c3145c7394a65a8e2299254dc6011d59236646c8a9b0426085c7134bd18bb636ea5e4cc8d29592ede9ca8c4920a52ed600c86d7005a3c82139c6531f150446139811080df0f7c0374bb18d4a32125d5c1a51c6d047608e8cae974b00e46204b8d8a5e319231ec63d0cdd2df61148e2086a714341a94aad802a2ab244cc385113118be04a862e84bb009412e41a183260682167c19f059d14560cf851488a706942294b5f84da3cb25abc38728ad02d62ef80b496a70da4a3c4811a9ce304a1a9c51906a50ed60d283b4859f064c1674515832631ea229c19508a50a9e12882a689530bc428a82ec885717b42f587b9085612a467a451585920a22131c26305461452134c30f2ad2061c40882690bd61444a654705a8fe1c14a1a4b379a8e23a251aca3513cd0d2e2fd834a96030fc4249836095fb307c1294af9a00628cc20c4ab9a14a3e1487c810d1dd912a6254845105f126a600c83f32185235e3d2905c8f03029c4d440ad815a265a267c0ab015a263a0c8c439184d06260b193c5031206443e6433f8b7e235a19ec1b30b3e3d2c34f95ca8673185c52f431fa8924f3218ec31f0172176c138830b1572133c18e830122ce4efc3c0852b1f06440c86791071dd6414c020854b0b250c7e18f8ab7067e0cf400a850f2bde402218fcaf90712482455b8af911c62ae411f84cf063e06ec1c481f3092222e48fd80f126ce478c08d84c70a1a145c28c877b1b0a526218fc4cf063e406455b9008863f2be42488ab9156e0ce418f93c68673238c958833895f3133c1808abba65a04da55cc23f09fa55640f9870ba64e070c9d2833c899f133c0f882bd026d133e0f980491ded0c7618e849b099d0c7618e8545099e04dc1c2906a863b0c74267c70b2ab21c2c9088ab904e245dc15e833d067e14ac2888017099e21e42e344cfa28251c4235864f17722be457484cf15761aac1318d2722a634b257ccbb908d62be455dc6db15752be65dc914128e211ac355916b1577482c5bc4ab989321c2e908866c8ab3150c6b682f90bda17ac121823f03e215642a18d6d0e161dec00981ef0f120a8c6668289242d2ade2d885ed0bd6150c121823f0ef64fcc009801500924dd40f985b3196a30ec2be81ef09921aac3138289242e185255ac09129f12ace6c18d9b042e371a558d17917552ab6012809110f92a168408a851ea52a7ea768ae2950f414c21e8ebe94f309fc13e8e8e923702bc48d43338a620cca488c911180524364868aac936b2a1c53c89b513652a1e5438a7b05662a7a556cb3715ca0acc5d8490d96a62432551c1b1036a260254dce7504224012429c6d910a52a4675e905294ff37dc53f4a898c7a157253fce5d1ec100fe01f8c1d1b3a00cc70448939126395c01e8f66912701144494a6781a60ff4085836494cb1b5c8c44a23aa260104706484385e2292a339c54b193500868d88757004109de33982768e1300645119364878f2df4527958d179105a639e886b1a1e236c0b483c719e640e20b4c3db263630ec05c873d02d21c24780942d13fd1c261ed931b017217b467287090e7a05a42f5802d194621ac42182f909625532421c6af10863ac2531c6630cca32f2463c1b514bd123e1b1848f06cd1f1632088c680b3007400987c5284e0162530c0b10099297e3649259217929761468a5b92ca19b498f4a4b8106292a1d5c3ab2041292e5258fd500921e1484c4a4ba12640ec7ab8ec700824f6c02487450a56292c3279083051a23e43e481e10e4a42140f88fad104e044480b4a4ba7b60a34524c8f9148b333c4d941e1985a23fa088c743229e0a44088800903c128f683d81c11b5a472cac9810e946b2f7452c926317bd060609b81812792288e023891a942b0a0c6b84a1384fa194ca2f49f5a492113ca0d8c89080d0cce1bb8c2f266a0cca4f6c11f27cd068e420922910aa329411681a3035926de151860e932f38e4111498783720c9c524495faaae414a339c6732c11256ea26918a925f10844f949159aee47ea477ce7d1bde3a3c1088ea89163376c96491088f1b3bb482a90f91bb644240ed910c8a2b137c164881084e34384037804b27de2092037d2cf00de125c263406f84e2012c28a81a500dd145646d8271017205d4025878d22ea0a344fa9331189e23e4471839d210109c605c815100964fcc288851511b602dc2938ecb011a09c40b7907c857b0e0c94582bd116243f41c18030857b0e0c22782bc91630e0c9678031067a143419f801306ca113c73182171f0122661a0850d281519ce13e8672911723e41468965136522262d8957320063fca442c083072a13f42d883dd1ca914d629e85351f3921ee8f9916310f921e624991f690bf2d1c56e479d91322252381c383026d1b561368846853f00642868517053d1b0666c85618bd617b4666413b837a04ea292c2c51932024428f862f04d2348c00b82a889a73804178403f807e00e40228d80899f133c6b08d94899f36646d78d92885b00a45704021828607dc0104309a5a6134a111c561148a088c29286d514be0c24531847528210c262b08a4506124c9c36a82230a4a297c31a8987036a292c23b8cfd0c2e2972184c2230ac2291429286cf130e06d4184876710121b5452f8a651112292c43b8083146a) (ReplayFast.packedGroup 6 0x49f40f8874d03223a84034857f129e1e020c8c7910b4a4df438c88c31a0e07c43a4836905b617a424e90090b4a172c00c8d0700fa49f421186470e9a5234a37862906d210242f48a7f01ce31fc0cb95fd0b1e41742e18d2f10ea127c21081910882563c64995ea8f2316949be87191a0e172c00c807d24fa07c4a46946f0c52039c63f95fd0c5e1b5c5448f1311ae21d4ac7815f0f030e844bc474da91a51bc31485a50b9657f400c87810e9a1b5c5448a6511ae3c4a3c0cea107ae34323a6c5a528de039c461836918fe17a424e864708460bacaaa921d02be563a3a4cd07291a51bc31485a526fa1c642e5801900fa49f463f88a3210d1696399823f1186341c2d2873b803204b4097807d00ee20f446789bb11d11ce61e1923c8e670b3c38cc62f04890b3e68381f128de169411085e91186341c115948d0c52228c53f81d50e4a453c38c90d31f6e4aa40ee828f052239bc16788e88e33077c7e1836d1f5d19f62f48b2e8b4b51bc2f485a48cb716f4368935a8c5f523418185e90c5e193c63f946f114629fc13d824a8c5f31fc11e8243291a228c18185e914fe196ca37824b0cfa34bc69a84410ca618ba33ec5e91a0e230c097812d19e23364426465ba91a09eca37462fa14e1d641e185b12a4918a613d8c7e8bd3523468388c3011e011c059815f003201dc01780e728de228c63f827b0bd11876485828c8b4b25d474982111a8916262c488f489af323c9c7446fa2261c6410b8e2a884f1b6c6e1440d840e3274a0d43538462506a194c35f06c2146475742f59b1a3f92161c06b0f3d0a7604191ac815b265c056878084670c34122421f878602e45a14219a736150c43794cb080505ae3268cbc82a323243374119a79a51243fb408782a201a4043808304664f6c08c8ae3170605ac10f8b9b17920a740ba821909864dc4142429d80d2021c0418b8302d62f240a882330bfe4f6c206860d02322b8c00c821f008e01dc5d781bb11664d2c14186c3196e2d7433d829d015e246c017849d125e2e9c348927b295d0a765c581171e0e109a119c15100d20464571808701062e0c00c821f008e01dc0b58bc927b608cc459828319e227cc46a802f015e023c5c5894f084d08ce10f8175010e0544034808327b62e0c0b58bc9173608641f1820b150908665c18b8b022e52ea0a8c06902322b8c0438077043e011c0b58baf02be0064144828d02ea0544057891b005e039c07e8b9b0c2e2174aad8ef3279e14acac74151810e01a408c8ae3043e05ac5d7828d05ca0a240dd8b8b022e33942d28b2504d632d45db4119823201a4136808701062e0c0b58ceb1de605445e4890920a5054608c816b00d209b4675821f010e020c0a8891303e24d820a8d04102ea418208cc26d02d618aa043c11903ea01a410f80a10032021c5ae8c9923de147c2c491fb2412046c09091e929322e2c8ad8ba6810f01a408c81f50376457c59a816b175e087c0508b9b04660a7457180870432201c3fe8150853b0b94105828c84332ebc5cd8617166a09b4043862b100e3bcc39b8218846711ac8d5921884332b8c10c821d04ea16948158b8b09864d7a08cc8b9023105465d3867923d90466034816b0376550403481bb22be2cd40b5821f003204cc5d082331596046405780b123d204e449f81ad173611ac54f81510e9a3c9c5d34119a22e01a410f8271171601a41198ae302d62ebc5cd861b08d606ec8af8acb166a04cc5d081190c6e087c05089d505862eb495e82450b424544110880f100a20343da87070e921fd422680df053a178c4e18732858706ec14dd15f047e4b82119c21f00d204dc00c91fb23d209c45c58b9b04da0da40af8233175a16c42d090ff1c222f2c6ef8f89065220c46354233843e04dc00c91fb23d209c409981bb03e61e841a9930282d70a6c0ac82c3043e05ac1f185b082d705640b5824501a22a141fa862f11d208ca161c29b01a2087c016823f27c62a1214dd599043e034414d8bb505d10a6e03489d5175a03445ae829b174e19f417a821f014206ecaee8ba1024e167c3148b350d8a0b0c54e863903ea135c1d985b70b7a4dec5c9429b80d203445ae82f5043e06ec14d8ae32bba2e8433d9599024e2cd431c8bb5175a167c36284d724a216f454e8b9326fa338c0a5429b82a206ec14d817b098656640348b8b1736087c5918b82853709b4700421f843e2f9470080f100d22e6c10f8ae313aa2ebc315829b09862e2c30f80ab0b4a390ca458d612402207a14dc069175e087c5718b9b174e19e48f6881d10120a6c90c8ba10c6a008a14dc069043e2ebc5cd8ae30376048409a91fb08d6021caa58b34843f03c40348be505ca2e6c4ea81bb0cb657740938ba1166a18e408c87390e761d34410821f1716130c3d7846b08de445c5c1421f8c9e09b405585a5043e144c306861d22ee0a24123824b05351ce603481bb0cb657745d08be505ca2d745cd89d50e0e1e1c3c8882b174e130c5c580ab0b4a2fb4a44849b1705196e5f2816d00d20b945ae867b17362ebc26d881d1042205c40f87b110121c1c3c387910eae1ce432d84c3174e0524a57882b23264b7c2068ba1048e2a744f98121113a219c03e91fa8cb72f9403486c31736185c1728b5d04da27545c580ab0b4a087410f81f7153a2fb42359489170612445d086350cb6020c8fd823f022a)))) (q (q (ReplayFast.packedGroup 6 0x42ac21f8ece8bcf3f5c720451f82ea0a12232d3fd0c4e17ec23240b7809602da0f4d04320963d140f48fa888e74a8c23980d109ee147c5b5926f1389147e11e84f724a201d2239c51f03821b6c11e898914da13dc093807525f211ac3248a4f08e6577453545a5868607ca28fd2a309ee08f403a85bf0a3e3c144fc451f867a13de28f92a309ee29bc60886c313f6029c0d7851f0b4a2e7411e807501864bbc37f870100421ff45b6888116223d444928c0b0b8612fc9ee8fb08b8732c4939848d0b163c722d2c9fb0fc61dac27b8a6f014e468a28fc4f714de27ec0c48c0c89ef27ec0348c0d036e170c36384eb0f961f343e887570f7e1ff42da85a5173a13dc261851f1816214433c8b6d02924dcc9e1929b25be0e5c10a80752742101c5fe451f80d23034363851e8b8701a460685a5173a13dc363851f01e116960348c0d25b627ea298c1a70261147e05780b1014227ec00c891b241a11ac0358849273d13de4fd8133015608f403a80c300d230340db936889d31a6434f85e688a70f6c05c4329889e0ca20e6c1c7039a3cd2211cd892ba510168538faf0f52372a1e3c8cf05b90f162a68c9a86db125c442434f8b02254219fc2af078d072e02e8552830708f453e413382660db405c916d1c7504ce034813317120db41a78bb303062f9a099c133067e2fa2099c36d0396090c5c4834f1766020c9938be70266566441f941086db0db45c483c504862fa21e2c36d17120cfe11e80750b7e27a406185db27ba4d14111833f00d22f9a1b6c9e906da2fa4181834f17664c9c2118e9086db0c0c1b68223069e2ecc0419599037610121b6c34f1766103ca348be6869f0db45f483c5171227a41a7884b17d510168af8b44869f4a8c1a743c593d20d3c1b68be9047a01d406185bf00d24d14111434f86da2fa45f389e9078a2fac2b2847f1a9e0d3c03a43c586da2fa45f389e9080a2e2411e86db00ea0f1497c440586062f9c95a8e91044611ac23981bb1b5a2f8a1b6c24306da1b5c9518be71d220f1623584730cde18fc5f1436d86da072e111824317124f343b5870713d206d48b692ef03950db65f5824300d22f9c23f8e90869f08f427b8b8881ff046c07f431fa81655220a8c6db02a10b5e3c58e8c83a71c4c001872d0e62074c2208f8a83a71cb439881d30e26000c21b8f8083a71014396873100861c4c08480e70012347c6478c71088e074c79d8f391e6214c4ace836d0a960d3c79986e70ee21f9419786b307860f142ed82d71e79074e20287130086042407385ff08a60c7c0e984e9050607c4222886089d307c44134445825e21540d344058e26000c21e872d0e623e0a18fc72d0e62010c38981090012000c21e86fd063e10140388da6880b0c94a19431f8e5a1cc402187130212039c0048003086e347c37e8325063e1014a108c711b4a0dec7c74405808601c46d58da91b4a14c4ace8c8f18e2111c6cf854b069e1b9c3b887e5065e15a41e18da10bb60b5a18fc4370882010c815831f1e1e32046f2431f80860c94214844f151a01c46f0430180d202e2145c0e72b1d058e0b1922106020a2c18f430182c6488418f8163244201a497189b9168a02a41808b9f035e4c9c59e823f00ea030c07086ff0f2602e4222932d080a2e3c27e8ea11cbe51d2202d4251aea2e5c1a3848d12210c7e202943c8603058c910806909d201ac18f943d051602e4180428b82c6488414581ca89d3058c910806925c626e43649576860308fc2224163a5ae26e40b1808300d60c7ca1e8b9f191a1c140e5c23f00e9058e18f943d137206dc2748b9f0d9a07cc11f80752836058c05092ef0b6a1f44276846b060232320b1c9b9063e50f411f80750186072c0b192e283970c7ca1e823f03e613a44dc81b715922384172813716b2072c2358e2310c513a64dc81b7250e1dac3e9813708d613a2222cb45088a02ac4dc44459372111491081b700ea4bbc96b85b5173e1f44aba4445968a26e4034926d25c602a4202943d264e07cc59e8ce30e16324218fc9b9063e1014910840f25c6111423591170616043a222c31f080a482c910440f8da655dc905806b08d604da202c31f137201a497180a719f10c7e4dc8b9f0d961014034831f25c601d40d780c3051616fc16c8b44880b488418f80750b7e111218fcb9f0d9626e42cf840f088a4884043831f25c610145c744458b3e2e7c4dc81b71066494c59e842388d6445a207cb31173e18dc4dc85bd171e035418f9221036e498c52385f3022a04845cb84750673274c573431f8b3e2e7c4dc806925c60c7c6738b3d199615945a290f311e61fe2145c06925c626e4061828b287a16140538d87234605143b58b98863f51a44dc92e32442498c11f943c80474a8c20784132546008ca758643063e277c5ea8617118d0c7e18f924e804719e419c8a5914a218d401184da86730ce492795ed0f8e2e1c4f3876d0fc5104e24694230d4e45a219ccb7f17aa06c419c440fa37a57442358679081e277c5b18bd514a206bc44086c3028a104c577440f8cf2103c0a28a590d86185c31a80230845103e2078679248a1efc40b844514b21b0c30b842388462802222c40f248a1f0c3e3871d0f56111428f88812bda2da228fca03134d108e12184db0b3e2f7a210c50f0a3e15fc81041919a0e16949be87190b9657f4317801900fa) (ReplayFast.packedGroup 6 0x3f5432791770b8e38ec82582d722a636e22e3cfd522ee14cc249874f0c9e1a146fc8e5b04f6454ca2f8d8b27a2171a342cfd522ee14cc249874f27be193c16b82170d090b5e9e882d68d0b43548a98dde8b8f124ca38868506d21afc36a83d103f20af42e346d59172457235fd559279e0f44ac1468586d24f7c2498fd50c9e1d3c7d391770d0a55649e783d10a560b5c6fc8e691cd6382c72d8e6d1cc223fc284854b038e0c5c2ba87251cc61f6421485f71c5d0b5e9e785110a5655641e883c31faa4f7c8bb8fa709261d3c32786bf1f0e3a147c48f711f163df42a58509062e02242ba8f81085210940e68de7093e0b5c3ee46bfa79e1444295955907a23f549ef91771f4e4504249864f042e3bc482c91130a12092c87e830308521094144948710851a1624983690e9e4f7c7ea891d28a6085c32b460996aa2da415a8b288c0f240c76045fd88721fea2face871ac23b022c4c45119e916068668f828ae339ac192919b233e46641e180432a1a0da419891bb0c123994621838e8863185c9c344199d663d7a07dc0390661032635f80c901f6181a20ac8950f3a225a202c59d11a50d2e43388d103590c261c48dc121c239140199037070641d483f83691ea6284c84182d18a86189c1a58cd8857f193c2f88626828f15d42a583170a5a1f64029831722ae1b9420a81471d190a4e0f8914684f32a149f7909884df37743298db8849b42d42a58e0321a9091e43990088483378486b8f8b06ea444202dc05b00ce0e4a0fec52d1f11073e2a28a1481e71b7c88c85ee8003022c8548f6101e600047f68f61039e09b48348525203609bc82141cf80023fb410581cf20d242940ba8f611b9600dc45180011fda410c69a890b0606092a0e7d06900023fb40238c292149052688d93b31e2633c2079c2171ca5022e8539043011619648518d3501e600047f6858127a617ac2f687a50831022e83490431ec2228c3a480011fda0524162901b0116410c0fe89b305c2429c45187250e4e1bac12085db039e15242b34241a08600047f690a7188e0914855822902223eba0fec0011fda3d841379069058a406a0a4d0a71ec2410c0008fed130616044e792dd23de14dc652881914fe08fc8ae8faf029209f462390aa82930074a938369032255cc1b140f38116410c0008fed1ec203cc8558d3504fa26cc0e889cf0116429c7b0904301e634d40008fed215609f44d981d125ba08f445181490a2214342c08a7f0f921c9c37581cf0b621a2447b84c305da41a20e8c2d1059a0a1a0e7c5810bb657bc11f84ff003a3a041b48363032105260a48a7f2ad607442ed823f0b264b742a48bb0829316242c08091139e21a4af78c8a81e71ac43528ccd0117429c7b080011fda228c32780f30116450451985fd0a82176c0168b0914fe15242b387eb0e5a1b540ea40f38bd651c42a094ca8117429c7b0904300023fb44c1858103a2022c107937726ea162c26f8a7f003a457446495b30a82426c0c88a132155022e0008fed03a2022c855854107e617ea045c0011fda08a41109043130616048538f610c1a19b404589cf0d0a29fc43f8725229e23a4202408b80023fb4114864f28c2022c85240c7a7ca0642045cf6101160104767408ba0863d8413e90a700023fb41148faf0a9a08844c188a310fe549c2c9872506d206442ed914f2ae616c420283d708624f92000d0431ec2429c000864f011642ac13e8ecf04a61ca43a980f3018e410c8538f611d9e094c39287430002193c451808b215609f40f090a120d205fc80d811104f23ebc15f82ef05d242940de8cd102da08f435b40f3851e0aea063c08b0512410c7b080010c9e228c855827d1d9e078485080fd0cda182c43c408b8e3a42a483485410116285480d408ba086429c7b08ecf04a61ca43a9827b0002193c15d8ecf01da091c38e90a92086429c7b082530e4e1bac39586fb0e4a455c39a827b0082000432788a3038e347414882931f5e03cc9e985b10ae215fc1e18719213e088418c808b283e50240fe8211018e0524125958f03620c22079c1cf0bb617ac2f684ff0ace1e941b481910a924174600840728a1000638e90a920863d8483480010a8218b480d826f214e228c9fe90a10bf203cc76782530e4a1cac3a186fb049a093c15f892102be0bb466c82410e3100068218f61114642ac69a827d136600040f985f50fd61cb43a4cc3d1d9d17d68538faf21561c74854904310ca064402e8d35114615342b385db06d217d485081f52ae6502c1b193cb229a190c12245f5a0863d8413e88a303c23b3a000d0431ec2429c69a90ab04fa228c0f88dcb28aa1ca43f68001214217d47674487847a0bb2000d043215634d47b090a703e2372c13e94550e4e1bac5c6909b0e561ef437d89b300020e54227938e8003410c85381f11b96228c6718463088e428c9238e99000249bc243471d84263d8238cc28f05223ebca0d81f1213621b46e542b9851e0ae2389c08f26c9137626e82ec8e17436c32c90968dcf3f343a2448194661504240416182c23d32369c27b04de3ae2324c543279e192234ccc0103e50ca61c183288c932adc1ee8dda86eb0dd46644643851a0a2417093f6881f2f7452c89e7170e103c5ef46298cda4bac28589b28bff245c0549227148517ee2c0892923a917ce307802f009207ca211d5d30846)) (q (ReplayFast.packedGroup 6 0x124485641018d32037606e81f1029a037402e83870b9600642f681cb0afa04041e083651e12299c2d98519013648cc6a581a702a623a2080c10101ba006416882a321b90b460a680dd0202006404d81a68547033c0d34101829a037432393cb089e172c2f681cb0d5e090c1c380190bb6005c073848d092633343c2887505463b441fe94070c0a0bac08b84d1098e254c53f815f02022d7c16881631df23a1c7da958f0a9a164c77942d18c0e0caa151c14d01ba0e1c00b85cb0bda1e142498ccd2796113c121805d003221740b182a311d2387481b42a3829a172c06e81cb0afa00640cf83fd280e12dc4f882c92075072e1c384df08aa072a06ec1f3029a037467184550b9608fc121838505f2506c2d485411bfa0a8c7e984a88547156ca16828d11f226cc5d585cd037602e4056893481bb17b40f9824300b608fc740941b05461abc16880b9264e03742688eba86572c9c09942d185a243740d291fa85a3172c02d82a30d5e35b42a08dfd03e608fca0d82fd14920a1c15091fa854707cc11f941b0b963a041218ad509be1e2415182d10a820a2490b88f9242e2912168c1f3047e506c02d85b30afe43740cb915e829b1174168832b00b617ac2348337029a13367539180866f0cac234845d066e016c16892e9072a16cc28e8be121ba24f45fc44698656016c61d833708d1117619b832b00b630ec22e8469a15a0d9c02e81f288bb0cac02d888505a2117497483951ada147486e819f2562133483e445d8656016c05c8337110a0b4444c84691ada150422e44698656016c19b889905a211a42a0805b0172221422ec4d108b911a6195805b066e226405c888506d20b442ed85b30afe2f8486e8197034a07c47e4934f2b62158c7d6889320da56bc849445da11645b4724432b85a200642f585ed066e0f0422e85a712520caa22ec337187650ea1e0c50d28750cde16890f7066e150444543378bd617b416890f7065725846568a5a861334940f942d18612020c18481f10612448c1e0830b0bda0c2422e83c1066e4f2c87b8edb048602e4178826d199a13f4268832b22da0b4222ec3c1066e00642d485a718f10f062f68309048601742a98d2528164784784850d0a3230ec39e83d701e2189c2544309847e0f040f98ce3061245ba1e0c39503e6016c2ac433788b60be42f683370b92090c66b830b199a12a21c9c95f20690cde22d845d03e63b6c2f6824305f21ee442082eb129e3f5c33584a88613116c121830b01ba08fca0d42d182c6257c702405b80b608fc2f685eb0b4e16a400c808303e60e3c970855b2531016e00c85a70b52016c46488f080b7020c16883dd0a3a49cc02d8243066e0bb4184433787c20f7407842d185a217b42f5805b07ba1e342488dd280b7147419b85a900320f842d3805b03e50e162ad85eb0bda08fc234405b8bda17ac02d83930ab608fc29481ef0c0a45ec73f8b948483223485641ed99b626c206cc1ed01b206761c4911681b306740f68385051213e42a185ed01b20e4c0f9855b048608fc4468e7f0e8e297206cc51d156e0e0c1ee83e114ca57f44d9823f048619241e0896b03e6075c06c824113661b0c5a3948f16062b744f791b3227d0f064d68b47225e437c7ed8f9e83db067455b85a70032150c6a9823f0782192403581f3070a06741e084f90512148c324806b27222adc53289b312d64f7c60081ed1aee090c41482f112d907b60ce852318020e141e084f9051219240359391156e29944d9896b0a8617b412185a5003a07b49ba87470c29169630791fb105212a44b64523956e0f4c2d385432bfa101c86e81a51aae506c2d243c1870a0a24314419d8b620f841ee80f10b62150c1c2828907c2475430a95730a460bbc340802b03260674a1b8530870b0f041c2959919b1164678a8fc325524bda1c2c3c1070a126c1684385870a00642d3892905a10e1611f85ed0bd60f042a194310ef60e140098c3b05a207cc0f78d6d0d550f062e385910bd617b41e08ccd27be4aec00a86631bfe4e4425545c78b2217b42f587a5003248442d38929196d0f062c882850bd617b41e045918a860d0c51994cb19b20fcc09b44f98a1609b488e826d0bd617b428583c18f4a34aa17bd56f0806101c44642d7ab32171c77a82d709f216440098015002e012c0248137117204c4904846b092635dc2f983c122820a242858e7908121a1457689a715de2bd45798ac715d6288484a81af28ce031432d8837072e0bda342c2d711610f0677a8137117248242f98493191e0f0473c8408878304dc1f992110a8a482416b801907821eec25b828510de2ac480445f389260b5c35a86a90d6251c42a985452422323c25c85f31ade32f41f545f38d621aa400c937d0be516462e382d70e8a1e1495d850d0a56144413b866d09261a1400f8365039a442482a910d1f0a43448128eed221623fc18b854b0bee010439285930b221f62342c66d05ae193c43c86be8b8f0b5c2e3849308521a1432786d59f4e1afe776910d1f0a43e40f0c53d03c11a1616b8545142a41f22e3c66d026e0124acc92ba85af566416b866d0a8a0d0c09b42d789260b5c2e388b90d0a1b5420483d105791a16a38921125760f447a345c7a7a251c435f42d7a7be3f5485a8fd527be45dc249874f0c9e171c7c48f711c1614b48a982d71b45171e29984930e9e) (q (ReplayFast.packedGroup 6 0x279c4c289db0d9e0adc0d880cb0b8a269c89f87632362008411389c103ae0a9a011c02d1d42455403481010256476c053894b27c2161452886cf14a60cfc4b48022825701a40168ea1007e030c07086ff236204ac0eb92348203030c34d85c5020104ae061822713de1a6c080cb7b11da293206ec99515322aac550825f0d9e52ca056c05b279607ac3258101035603744e6930b1532030c32593cb03d604045c180ad12964a5a080c02d1d4252da06ec05b015a4b5c13040ada79604ac727409b99c60d942ab929080b7245c02d80870336489a043c06911f64b5c02dc09b1532037448b8087007e290c19e8b83170e016c2cf869521122dec6658b3b11e62084a458162810f026c54c8b87165a18dc48b8019010e06ec05681b7023a02fc0c580c50d062dec5bf95030671037611f8b84815b02b448b409b922e030c04d8087015b03740db80ad1676034e0559368815b130c06994a88137290c48b803f015a2e1401680c3170e2cb431b94050d8604045c18ea116f6171404d8b810b0a058c59d86170bfe13540708b550dfe1a1c0ad91b10f26089497e81f5072e0b7c89d8883085104065218189122d03765c08917170e021c0db86792a46058a069c917036e02849b440ad8b7e02b404380d31702245c0db8b87165a18dca02856f0cb23572069c917036e06ec2df91fd2bca2cec26194a9269602849628608813719e40a2809a815b290c48b803f0b7e2e1c36580c300b60b6459d86952b16498c5bd8b8119962e0a04dc0c3098213643a082951029016e4a580a70419015e2a0802d188e55cc68b403f835e06d4521402d807e00b406e95fd00ae14749f840578bda00fc01680dd0b9610240d2937d00321084afe85db00ae0f0c2d483d307b606440008a7f00b6490c28c814d04da34ac7d3405b9aae07ac264405780ae00b406e95fd0b9617b401f840901a602fc9be80190842176c2d9851d18761504000824303e2490c68d8fa705a2026c02d816914fe0cec15191da80b7172c20480cf2bfa016c14395a30e41026e4d3930515ad016e2e58409032e067c0bd80b923b6399a01fc02d01ba4df474080dd005a172c20481a500321084afe83ef0bb600fc1e185a907a60f6c1568191000229fc0f4814d048609b402d89d7108e299201fc02d0136015c01f409b8b9613340f9405781ba0da49458190807f45dc01680dd2bfa172c7a18409032e067c2ed8057007e193c04d85430a824bac19d8fa7048617b405684a302ee4e0c25382fd182e04049b08162815b476c05682fd0519026e06e802d003210842d94057805a0374afe85cb0032176c55b85ed000205341368fa711ae2a2449b403fa2ee00b406e95fd0b963d0c2048197033e006421085db007e129c02b851d129e0cec7d384cf182e05dc17e8bce80af00b406e85cb0812033cafe95a31e86129c00c842107de24a44d483f3156e14ac7d38001079e0cc49dc85910ee20d347b8403fa2ee00b406e95fd0b963d0c2048197033e00642108179007e12c402b892907e60cec30a82fd23b5015e2678e66807f00b406e95fd0b963d0c204819f003212e4357867f0aba417436a402d81ba006402b809b0a82076449485a720d6076401680570032026c2a085fb01ba0bac32789290b4e15fc01f834114fe000466b863b0bb60cdc7c38f711cb2250219bc0011d2e13fc3f5872d0aee09b469541d98ac2026e02b80dd01360e2c02b866d05d64bac4f38bc5007e01ac0ec8243170d07660da87e324ce472204dc0570cda4bac175803f00d6090c11f8ab700b62e1c4f38aab0ede499c3f14057807e512c04d8a7f00ae000417580dd0bb617b42f5824303e20cdc7d3814d0786076419d80ad22da0a3460b83a108550cee71d8e5b1cd2382c5098e6c83b300fc2f685eb03e20cdc7d38243047e026c23582eb010604b45f2806926c219ac0ec8dc4866f037472f87a5196e198c62f409b80ae00fc1f1811680af00fc04d8057022e03c404d4057807e08fc0788019008e02bc02b812d0af1026e01f87130135087e04780b2813700fca258a7f00020bac06e85db04860cdc2a0833b029a1ce404d821e867709b417888f8866f00fc12185ed066e512c23582eb1a162d0c19d414d98de05347c3433b81064b445bc920b17710cde01f944b0b4e0f9c04d95ef09550bae01f80dd05d60caea25819085d70374461854306d20d0c01fc2eb007d0be66e694fd06f64b0a175c36901ba341c9ef80dd11610b4e1b98dd106e2377201fc03f05a6016c1ee83e10bda090c09b846b01e24b4419d8b3e85a72adc01fc00101ba176c01f83c305a209b44238fa685a331bc6d18f870072053201fc0dd071e00fc01680b9054701a43bf403f81ba0e3c11f800103e6176c01f815323b606ec8af811d1acd054e72d8d8b1cd24564359414d98de25047b8410180023b0482340dd8202016c0a680dd18760e1c1c181f300ce53c2080c0dd180207cc06e93e5029a155c28c8d4d22aa04042f68243047e0be40a9828d1f2612a447481d9a8fa1d6a0a9c0dd27ca05346008d4d00ba2c0470b4101829a054c2a18383279e04020a9c84701ba05340a981f300ba0e1c2f585ed048608fc1b1836122aa072c63e85191876111c22b844f07861234035846b025e0a8c28589b303b226844da870515950a8e133947d05a5054e06e814d1802) (ReplayFast.packedGroup 6 0x914804909903e64b845be830522e103be2c591a68183030401d805101de15040f9855b28a20ee4300862d16121852077c03b00060c94a398e6b2012162c1f4884e80a33994734819b0006362c7328379064a0e5473480c1007603bc0288e192836338c093830b24da46b420740ef80060de4705853f064a29fc03887d50dfa1be43bc87eb0e4e03ec27f81d5085e16841368e631a1239aa060c0031b16382c29f832514fe396c734810301dd00ee71d803b1cca382c0018e691c0e37e2056c36f140900ee056864f0442000c705853f064a29fc01d8e5b1cd24f548a987e51b16453c0f881df1c3100ee0568221007638ec001832528e607cc1fa80670ab6078c24784072012382c00183250afe16b428885411cda38544ab89f51ccd02b60568e3b044200ec11e8003064a39a4a3981f303c6016c6fc8d8b0006382c29f827b187a33fc637872b08820f0c3bb8e6d1cbe15c201dc0031c1614fc0f88e3b1cd238646fc827b187a153408687251cc6453c22781dd052200ea056c22100060c9411e80c1032238ec04dc015015a026a077c003064a06447348e5b1c1614fc53f8d8b02a6454c8c2805306ea1bf43ea826d0ef20f0c2d086a11cd6186c2a78e6c8183000c192939a801f000c736853b008a09f443f8c210e4a1ca472d87ed070e003c231844f1c32044401dc4291c5d003e7368003064a398c4ab92c6800701b473280c11cda000c3288e68800700ec7358df9018239b470588ff0e561c44995806d1cca10fc9fd80ed1c5e000c0af800f0f7a1c948ab85cf1cc6394c73381f91cc210a49b88447093e121474684e3266500ee6fc806d1cca03047368e0b11fe1cac388932b087e4fec00780030e521fb439291570a7a394c01d858f005a38ec32a824b0c4206c4364850710de511c73083a5078616c2060ce0b1bf239a406080ef02ee05a2077ce0b1bf209d471780ef1c8905a60b48e6b1ca637e401d806d1cca1f240bd87250e5610cc8ab86fb27b64aec9088e631cce362c00b83c307a20df43d995bd1cc2001c35c41699ca64f7c73340c19c1639a42998e530a8a37e401d806d1cca0da4060802d01b238ec32c827b04964bdc31981770606152470c817b0866417c50a8f591cc503061b480c081df073c72940c19cd6382c73490990a66394c2a28df9007601b47328a151c5e03b413a817b0f9210cc39287271cc61d0c37593fd0c9e15ac27f8e3b0a0a177c125824f2a86563a036ce531bf203049e88e691b16382c299806d1cb6195c0298c6b1c7501b671d8df90182394c1d3801718e2398c07782bd07860e0c0d58e6b1cd2382c9e88d8b007609ec129941900da1c943958e67000e01448ab86fb02d238647308c010aea571a0d5cdf9018239a47058e5327a2362c2a280d91c76285413d83751cb641f41c193de8183382c9958e691cda06ac0608df883570da46fc88ff0e4a394c01d872b0e220a0429e8c5b1cc6071c73381f927be398473583190aea06ac443844f1c3210a42a692f31c5d06ae1b48df91ca6399c9ef8e6b11fe1c9401d872b0e220a0429e8c5b1cc607e473085751c8a0c640e38e5b0cae152c3ec85f7201238bc1628292818339b472987df1cca06ac21c8e631cce030473581d787ba2ada0d5c03b067639b43ef8e651ca600ec3e4872b0e2214cc62d8e63169220046c540c19ca600ec3e487250a66071c73381f91cc20c642ba81ab1cb6221c70c854d018218ca0d5c7c90e4a14cc0e3854b28be030630887d880db38ec729803b0f921c94299806b038e31ac349806d06d2195c95d801718e2398c18d86e5018205046c341778076002407781771cc606ac6c581d71cca113c734865724e238ea0ebcd8b1cd21f248c38c588357394c9e880e527b6399472d83691cd2517c0cdc6591c7505ee9ec85331cd105de07380ef191e398a0b4c1f907a2398c908845908660da46c58e65230a0af472d4145805a16c2095c8711cd1047608e8a57256a2f6a08ecbdb037657745e9856d09ed044e05493168203050c363846d014e5032071c6c50d862e1c1218bde81bb19ec26d40cb802a008c122401580b6078c0f982210226032c02d8113015a026c0f18123023e500c0e186b501ba005442a930c81bb078c09181a703e5026e917805b2616070c034811d0136078c90994030d6a008c06e80e302564dfc05f8145056e04045e24145939a2e145218b7b0b7a4d12095c05b2426145411588b482030adc4f38bdf27c20e02071c0d5229a145445a40dd80d2008c9be8f2a815b044c011805b09c602b498580e301ba103c080920b056e1d72080c9cd170a498c52140dd81c6016c27194030c8a078c909811f261606ec09a839b08d602fc90580dd1399038e02d81e328061ad427180cb07ea481a065c05b03c6047c09180e30046103ca0186b5242601f4986844525d6032c141907a81c747ec33580cd034d032e02d930b021d02b654c8aab241611ec03a4023815a032c011823f01c6482c54c40e3954a2aaa011c0cb004608fc55340cb8196008c0d5805b023e02b406180dd036a038c03592892289038e06580230356030c056805b023e037447691fb14b229443cc8a5481bb06ac5c38b7f170611d40db84ed0fa216d407180e100d647ec4a540cb804602b44e689e328c6482a011c05b023e02b401680691d4208fc06e8023139a))))) (q (q (q (ReplayFast.packedGroup 6 0x24741be8f83057a002c1f5800d034212cc3a7832924ca115c25e893b198e13c4265400d8022003a005c011047e00b43ba4009807a3a1400080110006001c6d18033007600b408885db1e8a36ec78a80430ad230c410a87e50fd23c7c38886fb10e601c47be800b001a0024053810904da24042ba87d90be2567a021c03d0022001c6d185db000600cc01681111e8a36ec78a80010a963dc438180ac807b00440038da3000600ec01681110bb60c94a49837b10062e9410a87710ee63c5478f91570dd6325c2b488731e8a3dc428185491efa02b4033808900a1008e008802d213100467428f850022000458f83df280209c452e401180463e1401e85db008601541e1801080ab011c016941504f1008e7a2802d00de000402a802307864e6436f91d280df3e141ef80c0804700f40168f451f0a0c9402a83c3273202e40498f6302e21b5c14d802280ab0c946d185db007a096c01681111b763c5419789410faa1de43b98f7100121bac056873f09fe0e547c5864f0c5609b463481d302563e02008c1f10021013e1418d7a807b0da4027803d2759013e0278369005a31b476d82431e3217bc7898f450dba0154000858101f63a1202ac3690079013e1b480a10cfa00f67ea8f84807700b47c4802d1de200b402a8ddf0076013c01e80010a66040c0778fc480ab00ec0169059009e00f400093d103e2312c7d390af1f8900ee0169059009e00f400085330bb63bc4020803b1bbe4f440f8911312463f1201dc03d000200ec016806f009f00b488285330bb601546ef9059009e3a6202ac02d220a14cc2ed81f120b23f1432c854d0ace013e3f5872d00a900f6016810d007a44141bb95bf1de100f6086804f007a0064016815303e6011c02e808f005e02cc0738ef102be09ec3494153805a054c1bd81f11bbd054e086804f008a00b42ed81532226312c4a1404f805a43542a583251f1200f4050867d0222176c0274153805a043405683871de200b46ef8f89007a0c94088827b18d61a2c418812b98e2057c8f9410d805a4162081c02d02223e240819113021a43540298c6b20b104361c1945d0075040e01685db11fe252439380010dd6325c86a85fd110e43f2037c37b000201bc88540ef806a2f4201dc02d0006085c82c802d216a00b40038c770006085c778827b0066176c088825306ea1cac39390d50e221bac74c91050076029c4908d1f21fa492c814403b8006085c01690991de209ec0038c7706ea43542ed811104a61c9c3758e99220a0e0c39586fb047e40242c58cc3007639e4600840d076e2162060c271026d00f60018217000e00b48878ef11bbe0dec01e80c104f64162060cef1064a000c9dc8c6f12e210f41e191a72332310c882403d805a000c10b910f007a08fc2ed824d201203bc49c40ad805a090c6008f2f00450046ad78f14800f00b42ed8003015a0da40608001009207c485a80070076153408880111db617bc36e810d0206159a086c23f005a40242c58003000e1f943f591570e5a015410b90911efa0c74044841f1d1a1df41f7849f1a4a1cec18584ca802300b485a81110006001c0868010822314cc0fe40118a9a000c016800722ee176c2b387e50fd61cb400880559f1230f47784011a2ae15340e4823f005a40242c583690006085c8488f711efa0c5c02a80890aea3a34008849f082e039c3738f80821b00b485a83690207194c95d93ec818300b40018007015a0c940c8802d06d23b6c2f786df0dba3c4c63690b503e20ddc0608f831d0a4a4407dc0fb02c50306192802d047e40242c5919f0006085c77880c10eb103ee21b849d089e3e02060c02d220a1274778844f086e43f2056c0c1047e00b40019009216a001c2c581f1007615340569090818300b4636823f0bb6000c00790b5000e162c0f8803b039215344be8001063a02b47c48f7d0a5a0c642ba922b0fca1f642f8824301823c4c0ce802281831aa42e08e2d066a008a056c02d0bb614cc10b804f95fa3bc201dd3b71e29003e0169008800f41bc82c4003807600b484c80071b16003c736803b005a382c00183251cd2238c027836903220ddc76d8e6507e637e471d827b021a398c70b8f7a809f00ec0168e69000e362c80481f11c32153473585db0006382c29f81c7064a0c5471a922b0786469c8cc85990fca47bc62887d9058a398c2fc8e2e800f00ec2ed80031c1614fc1928a7f00d6001c70c8e6928e636ea003c007007600b40018325201221cc734919f241d001e035803b005a176c0018e0b0a7e0c9453f87710ef21dcc8ab86fd0dd6402473494731b7613fc2b480711c32193c12185030a92001c02788731c7639848cf802300a30e8c1f794f0801f382c994800f1b16000c705812b001e362c306803b0bb6382c00183250876255c7328e3b03e602b461f8e5b0e4e118c37583691cd225ac27f400f9c76003c7328e0b000609f43388e68801f1834007403b9c76000c705853f064a29fc0288e6d04fa075439386eb0e521d4c01d8e6912d619c49ea82bb1cca396c14786bd001f38ec7058e6912d6003a028c0510076000c1928a7f1c7639a406090092132162c67b81a103e2467c70c854d25960914732873b061e23a416d8239039503060288e3b1cd2000c1928a7f27a615ec2d881f107862be470c93211cc9014602884810076014400183250182) (ReplayFast.packedGroup 6 0x3a1c12585650332097c053958e84cb00b42c784f7235227e49a28a6c835304b4097834f005a0914801807d03e206a447c850b2856209c9b082651e7e0b8c10f82b70f6e37cc7a442b7828a0f5ca2042a7abee25520d4c46b005a06a40438a7d134e4be457941a9805a0914ab9812f00fa04b403b81f12896051415381d910b60c3c171862f28163dec9f295d5080206a2156cef9089e18ba153c02d2ae601f4a25821f0656502c7bd849313660a6c4ab8ef90aca07b214dc4f7144e2c3c93189ac852b194c40d4293805a417a147cc351cf6337a143c4cf0446029c4f5427d880e0912139c27304eb4f9434c427397f24572137c02d0901098601685ad2996356a04cc09911d1097e016858f112100662ea8018847f3f543068fa7272208fc7c2910b04c21afc29a9109038e23fc1388b490e4a0f5486890e5062e152c2ba81f10fb2097c2fb902484c34e4438480911049097e138914726e20f54939425382be53e2127c23f0da9093611c8f86847f4424886865320a906660cc8ebe847309cc7a240fb81f64152113d12b1f2e3c0c3198fca841308f417195910412388a112c1b51315006600c85d080af006402b420d80320d2a0fec019088907e600c853082a300640a841a78032069a0f5c019111107a600c891a83c300641d541df80320d120eec0190835076600c8926839f00646fa41cb80320bd20e4c0190d5906c600c88ce83570064a0741a98032501a0cec0191d85066e00c84ba831700647a0417b8032413a0bbc01919d905c600c8b4c82d3006483b4161803247a20aac0190351054e00c8e1c829b0064472414980321a0a00dc0190035050600c88d4827700640aa413980324172095c01911a104a600c8138823b006441c4111803204a2086c0190a5104169288b74820742b460083571ae5040659c86d302c103ee7c2827b1dd903ce769874b06d60ddc77040ef8b3e038e00380868183091409d93e2816f02fc0c58cba807f06dc01f80691705021e04392a317b6021c06080b709ee021c0688b670cf627940db89c701c62d6c57a40c197b6279404384f714ae03040758bd301de2bd491d810116cd03be27b8a57020e038c52b89e5036e0c4c0b287170f9a139a075c6db282d038e04386db09ee11ac23685ab17a5030604380b7823a2e12043c4f717be02dc5c2808717b611ec9054087816e030457a80cb010e295c05b8b8517be13dc4418bd30c6a11c4a6740c1810e295c05b8b8517be13dc08382b71d7d02de5ef80c115ea08f427b861b010e295c08380b713ca0c4c0d791cb06060bbc071892529062f5c5dd84bf0b8503060438a57016e279418981af06062f7c27b888101c62d9c30b848a816f13dc5ef808714ae2f6c20e87d10b6a1f343fe87170f9646c40d9847b125624b44f280c115ea185c3e08b67060a2d0431b917d047a0c4c55480b70186548c289816501d60504318869f0ae619d429681050fb62052060c9e509ee2f7c0438a57083a1f3438b810706260592043cbdf09ee01a44f28bdb036e021c060882f1681021e27b8bdf00d22f6c23d89e5010e2374905867b170a0b8c5b3408789ee01a45ed89e5036e2f7c3ff87d10b6a06ecaa0806b0182021c51e812d17ca19ac0509292818301a40dd811f026a559c9b040bb8dc634a205bcbdb111e295a056d45d000102266db92751046447a038cf1107e501be1bb800080ab011c05d40519e2a0f147c3404384da31bc6d1403d8032011c8b183c6807704b4335403383820b52017c2c50d450046862901d0dde3b62006c43d0665002eae6843508823ba2003c00720fe001c01690b5000e00b411f8243221e4cec7c393e32766446c29c82c51e263bbc81388e701da563c0af8cf11215001e11f802d00164024008800d0142002c016802f017247cc1e18bcb005a00ec0038213000201142ed8033087a10dc7fb8ff518e243fc33e827b029900ce3ac90fe805f2a140ba882480230034005802d28022092007c01909764a0c1dd400d8016003c006800b000e00ec0168001150a084c1ae8ff9282a0f0c69e8fd8801b002c006800f805a003c58f8824801f00b4542400d9f4e00041bb85e906d200340038001008a00ec00c80471db601740f887310e561c44007815f11a2004401780e70426042475240118376023475387550611003e05c93650786023c7ca400d800e00ec1098db48017001c0168c6d001602449d9911b0a2e3c4c0068369001e07c401e8011000217a4923943b223e51ec1bd8463081a09bc13e8dd703c23b1a008d3b327c6024400c8ab5016e004401994451746301c4d9403d801600b40a4400f801600b488d8f13276633c400593e3276600b488d8f13012200cc287858b03e651148c089b325d6333c41a93cf07c90036005802d012203cc9f18c6d276616bc36e911b1e26143c2c5800d006600f434b91810786003c52582c505ca2c4c314846b0712371201ec0070076176c12d954721821cac7de8db10eee243c00080b707be3f02019c26d1626528447c400d801600b404893b322363c4c28781f1001a003c0258ab500470064906401180ce1e0ca0d400f800e0004637826d1f4e4dbc473400d801600b404881f12766145c2c583c3016e02e4379817126cd002e003803b042e000a004c2d31bb1001e01688e3002208fc0038da3004600f4000800906d2)) (q (ReplayFast.packedGroup 6 0x35a0b4c02b04de445a0adcfc9005504d6016900323ee056c137813501ad0556041815482b70514016900323ee0f5c0cf8845097a28cc09ac0fd028a0f5c89d802d2006130c144828d04d60bb4186880b22be049c22140fd828a0f5c89d802d2ae6130c00b801f02e205ec2a0914101ae0a34176830d051203d409a8443026103e60a29277011203e4261848681f30514016900309860f5c0ad80f925660b8412b8057051103e6343815b23ee0adc25c40d7833e031c01680d712f603e40448219070e07ccab9840704664d9a07cc19f018e022401685b104320e1c0f980d712f60e0c801836907f605a41ed83a907ae21cc026818b01f21abc8e782c904ba4b8411e81a281f3067c0638089005a16c410c838707060fec1ed804d031607cc43983d706aa0d4480180bb25c208cc250814d05dd02ee11e81e30175035e0cf849b018f067c045c02d01ae067c0458499005607cc0448145005a022ca389573018e0354aec802d011602240a29573018e08a406a947122ba0f6c25540c7805651c4016824519aa109c1cc408b818e3e9c07c8145005a067cab980891366022c07e91cb102607141ee83e307ae06440018407285a07b444d85651ff6084412640fd805a03f459089b1031228ba07ec6c3033e11ac2c785650bc61fe43e980fd273e2ea44c040fd828a28b44d780a72b16000c83f8b1b10d60f6c5e340f9828a0224016858f010e3e9c07e8a2101f20cf46658af281fb3e9c4d389b3005a021c0a2819f08d603f447e8af325f2060a07ec02d033e55cc044846b048a333c9be80d505d250b46e281bf0ccd03e648f89b281b306cc68c40d78a82298c31540c780d206ec01595408113022493f80c70a86000406b8e7101b205141e18c6f1f163a141268f870882229206cc5430a22143404483690322455465f40d7811249fc7d340c7811249fc7d3802d018e022493f900301b20c3c65e81450786532c2d6819f01f20f7400080fd0016035c13382ff031e26ca06bc0c7011203641868025003e035c67d40fd81fa162207cc02d018e022406c830f197a16b42bf819f01f2114447540f98112031c016927f01b203e44099095053503e6409830d005a400ca15927f033e11ac134817901fa33ec0509095017e13dc4d68c19161d03660638145033e0bc406c944b07c20f7448a40d98112031c93f819f005a05142d6857f05e23e9cab5948708d6163c00080d9098a4dc400589f7161e241456e40d987ce02848a490951e15031e063819f005a036424d897a81b303642a18001005a400cab980c711f2022407c817f04ce002c00f836303222bb207cc0d90a86031c47c91550322087c4298a4481b300b480180c70112532c2d6956b23aa03e410780d927221852107c02d12f60bfc320930f041d03660169003011255ac8ea80f9018e23e48aa8191134e2bac10f80870c2a03148e586c501424a9456b40c7a4fe0226125825f04ca09dc4d980690112204c04540898112092c034825f04ee26cc132808b85e2333a044c02d2ae6092c0cf84ef01160364000826504be472c435814500060f0c9428829018e022213bc24b0932067a064c001001603240c842658496067c24c802d1871035e11e80d684bf092c28592a30c55092e423824b011606a2125c08b1802142c06c8191043f067c235802d0b1e021c4d38af3218e2baa0d1c02d028a0f0c0cf846b0b1e09dc4d99035269a26845658295237d022e0cf849b028a0f0c42383690a1626cc1268c6f01b2022a0cfc8470c5200b40cf81a32006099a0f0c02d200506a601581f2834703d488b813728b200aa0cfd117033e45a472a84f31649067e015802d03e601468ca905e80570144016900302aa00ac0dd813513da211c314402b80a200b4ab99003033e055417882ef061a00ac61c81a9033e014401681552ae6400c17882ef005630e40d141a98bce18a2015c30d005a19b48f095b70a82311c0ab85e70056069a028c02d02aa01443278cd925d5014601695732006067c0a280510a82311c14193d30272532c0d482f7229a0784122830f137e572466c41a980a205542e3802d2ae618342c78b53010e06a412592d7043e273419e89c71309092e5e185bd0d8a47149c9421f836e10620d4c9e724de2f72028c02d02aa19b40cf806b028a01440d181a90daa0f741eb8423080e13dc60789fd0aa201d20d4c02d0c861cbc7d1824480a300b4ab98155033e05149f281a9034605547eb8050835319b436a83dd0322321a0d1cfd71016047c335934880a300b4321872f048a068c0f885ad0a8601420d1c24503e214820cfc1551fae00b40d18541299647540aa81f10476067a0d1c15514b9067e51e8244831f1c54126415584de04bc09681f1289600b4ab98155047a0144a0593e508aa124c8a686e3034501460a283c3059e022c7d38e7118de0934028415583e200b412281a9051a0a24170818f228e05520c7c02d048a06a414682e10512400c09781f126c23ab20aac02d048a06a414682e705c201ac2c78155010e06642df819f0aa21b440c789c0833f16fc5b286c5031d0666553899524c628420aac19f017e00b412281a9051a0b9cab9812f00fa04b40f8944b08d618bc9b0940b02aa039c0cc807509ee16fc1324199a89601f4016824503520a34173821f14fe0b84136830310ea11ac156860712ae) (q (ReplayFast.packedGroup 6 0xa456b849b13661b3423592ed09da1f442da87cd0f1e1f3c3d88ad90142124456f8635037626940988115089a0d1c97793a114f60f3456d402995c6037c01481bb00d6457c562813102422b7c31c86c725da13b43e787b1022a11341b7832102c20da4018800081bf0da40dd846b1b5a2332014c00715ca057457186c725da269427682a70f9e1f4405f87b10b6a037c050818f089221146cb84c3113a2b145708add00522b7a0c7c007134a2b8c57282a7017e057401d816195c61b1c1b481bb25da04dc098846b0242058427682a3122a1f2c06884c3159d05764d28ad902ba2b8a0c5ca1f03072b945719263134905fe05c800282f7510c78d411b82364c920bcc007048905ae1218472822706bc0894169825a07f20aec6c72295056e05881e880b710e402d410389220a7201fc1b5007d019e033810282ab163c714413586da002a095c02d23a9049601694ca81fb06541da40f9805a311a06bc02d2ae5033e8de800a817b150c005944b110a0d0a05dc75b0519027e24d8b008113002c90e408789c2142a040c02d03d501ee1368df080e701745ab405b8a7a2532028c47f09c9010e1f689c0806f23bc220846e8057175c2ea8b52804f05844ac4017a546002a00ac8850017002c00a8491002d002e0a2802d00160f842a183dd23aa12aa005c01504de00ac235805b002e0514016858f004e341c1a3844f006e13dc362800b14da262497c80bd00ea29a493b84cb1e9d002e016802b002a09bc01380171a0e113c01b84f700160cf44fc40378002447c77c84350645002e0008015002e00ac0138d07089e09bc016957300b6163c05381af0006114c1dd83630016101c27b86c525e201d2013c05b005a021c00a846b028a163c01383d707c6000c79491a90b7e16f40cc840713b606245264027808609b40a283c31ca1005600b8121222e005c00a807308ce1a9c35a8ccd0056016c0134015802e01ec00a854108c9005603d802b008609b40a283c30352300401b8543248e0144a0d83532b1208f400a95d907250146016802b00a100de0158c01002e00b43f0802d299600ac00b81452b1208f4aec86e3197a116c3ca802d09ee016c01b407b8cda005c31f802b0086188c33786db03e6019c600855b052607bc09c840680b7010c016805b05ca053c64585410519016e021802d00b60914173814500f60f8c459407b805a010c02d824505ce2f9202dc14500b6130c1f183dd07ae010c00b807b17f200b4ab99003051a1504137862723aa532c31f846104763d74139407b802e00b4985805b2006010c0b9807b0456311c756828880f7051402d83dd07ae0f8c00b807b034a04940ce809f02b6298203dc05b198e08bc3af81a880b7005c3eb8145035208bc118802b002e016c03d852b0a822984040840906b604ac44e40818056010c1368017088e05141e18c0100020b3c6378da31f0e3dc411c821a80f700ac021826d002e05141e1802d0b5a15fc4b383e7016202bc08889ff2629016e1f089148087005c044802d018e0d4410c4017805a005c063819f011208641c3804311720982021c0170a82035a01cc2e1061e0c340ae4027805a4bac004866d1469005e0169003002e00e41378027005a126c0aa897b05c207040bc88b92b523ab201cd117002d00de33692b914e227f49318c0e802f005c2128027028a00ac01b85410c4e1b6c4e384cb04de05448f095b70afe07cc11e860f00260eec3cb40378056009c1368017028a0f0c0168039093a193c36d89c708e648ec0e084cb02ba0b5c17c80431bc600dc5994039805604da013c02d048a00e401580270c9e0fd4015826d028a0f0c1d9805b00020b3c6378f711f0e24646d1405b828a0f841ee84aa8087010c6378f9b166622947cf40439ece42fca2f909c80735664013c02d0dc6010c01c90032ae61504519859723aa32f432681e302464dfc0138fc92b11010e01686e304da05141e1802b0352338c801957320be193465e85430e66016c4ad4039807200b4ab990030dc603a4981905f0a8605aa01cc02d2ae6400c371814501aa175c9be915d075a00e40a5914d03e607441cf81231a5100e60a280d50bae00b480181cb0a1e4df400b80bb12f61a2417284a8803f2f3c157828e80370c9c00f4017802e00e400d828d002e00b4ab99003146604e4a35401b805a55cc8018145011249dc12293410622035c0c9801a807300e400b8145005a01ec0218387275e49dc1198145005a49dcab993a68087005c01c8043071e020c01c407b80860e340218f5d033e00b4ab9807b0d6255ac34392e9184a052c8a181ab05ce033c9b2407b808600b4ab980f925d23094040807b0752066a07cc02d2ae6532c2d6857f075e0f9c99f83bb06cd010e016900310de150cab5946a8073005c0169003007215f42bf946a8073031c01680f9005616b49e9854303e6338c136802b028a0f0c000862f008631bc01c8f711f0e093433940f98056005c0a283c3005a091407c80c704da07cc67180fd0b5a150c4ad8191000200540218c6f0072193c7b886731f0d03f62bf83af202503e60158017005a400cab980c7005a09140f983f520be33bc1468a33027212d49fb8284803f06e41128986802f05a4016813501fa10a400f8025002e55cc0bc8d0919b207cc457828501f207ba0b4c13501fa10a40b481798512) (ReplayFast.packedGroup 6 0x6bc97880de81ef03dc0e5410ba3461fe207cc67b16c103de92880df847a2a0206bd2a31365033e181817881972e4446340c1a4a2268a056c0691545022e66a883a810b08c411a405d82f24df4671814a80b73a54adf8fbe80af02fc8318ebf024a48c2029c183014e06ca021c00b07ae204a016c1350086002c016957b028900b602d854100a6117c016805680b7010c00a405380a6010e016804321c2150c02bc12b0c29010e016808b04da010c0a2819107864c52021c0d7018e09d406b81e1001600b48e58179080e04e4146402d8016163c01680cf102621ac0eb814500060f5c47e84bf00ae031c1708043091a00e2021c19101c6010c36293c3103e1fd42f285b70b7a100c4ed80e51499015e016800b092e033a016c00b06da015c13780c704da05141e1805700b605e4005802d000201746378f452546032a02ec00b01be064202bc0150d82002c0a2957b033e19b4660819300ad016e00580f900b6067c0a2957b0c39016e0bc898307ea281c474400f83e23c547c38f45001e3a14738800d1f06023c7a988351f09003e056800e80a73954005400f801e00045258b1f1f09003e7c58f870a5e003c7428047064a39c402983691a7215942c0808f00ba19840978fa70a123e047bd897301ee0ff408540539d0a3e2c2208f87049a39c47d388a4801f3e2c74280530002003c7c1843f0529014e7c58e8508820a5201ac00f27a2096c00793d100a637040298035001e51741b4804b074e43848408ec720ea276481b4053806a003ca2e836900960e9c9e8827107aa438402990e91dce375482689d92195014e0078545142a012c3d38035038e51741b483a727a2438418c80531bbe37746e885390aea551c2a5945f0e5a0afc3914053801e151450a803528ba0da402583a704e20f7c3d390d121c2014c1ba910f146e3bba01ac00f28ba0da402583a727a2151413883d51d0a3df46d18f710632014c7a98a15039a3cd407687a7006a0214374400f801e09c41ef910c801f09c41ea83df009643844128f851dda458c04880c10456057c83e805b10d20aa44ff90f9001e044441b4085810a094a084cf0d1f4244cc02d9120806b00d4084870d2309007e3d2864c802b005400f401da62226ba009c013003a01dc094417b8322476c0014007800e05ea060c00701810a7600382d683db001c0f6429b800e577a14ac00709ed08ce00382328527001c4864281800e1e8a13ec007077909de0038f2484e7001c7444269800e0e72132c00720bd0986003944283cb001c0f2425f800e4f7212ec0071c25093e003925e8497001c4084245800e2dba121c0071ac5052e003814a846f001c11b423f800e2caa11cc00717e108d600385d8844b001c371421f800e28ba10dc0071599086600389c88423001c569420f800e2dda0fec007150507ae0038b0683d3001c53941e3800e28220efc00713610766003898c83a3001c58c41cb800e2c820dcc007158506ce0038a0c8357001c4de41a9800e26720d1c007152906760038b728337001c55f4195800e28620c7c0071471062e0038c1a8307001c53b4161800e2fd20aec00715fd05560038b1c8263358453c8fa4824b2a1c05f411595660df47234063846a018c152860e81cb562c5e04017818e005c065956281bf12341d9402d803e051406b800b005a02f428e90e107ba150c40982450256049420380e501be150c092800b028a0f7405e80d70db2077c3c640df8016204c0f0813116a242540b19562803f007c05e8136803f051400580df003e0f5c72a40e5980253d411d401f819e031c0a280d7001600b4abd801f04fa2d4a00fc66d01962a4400f40df828a002c1f18e54812f002c0a283e304de3952030c09700c102fe000806d9b72037c036905301ca3d1410b80031d7e415c05f905b0fbe0da411f40bf9e8a085c0018ebf0082415c29680bd017e075487f826d0f4e149452540e59e8a085c00192eb2802415205fc7270dd6415c5a580e5209501b605f8f452ab20f5410b806c817f4f4482d8ebf27a2055408a8b492ab2415c7a2904d2096071c47f83190aea152c39287d922ae17dc806937103e2127c8a380bf00fe49ca098d2d108261a946534115871204547ea906f00d904569e8824e81c30a0475f40df9b7202f482c40bf87924e5a05bc6c30cf21a4440e88171012120c2ee865c80f3125c8834029934a001c5728079018a16f40149345143d01fe1ef800280f301e4951807f0052287a03ccadb00f2001c01480b715be220c0c540b795ae26cc05f8ad708ee18d40148a1f000e2b942b290f30ff21c1c3f987b1134a06bc2eb80b7014e038205fc9b3000e2b944d28a7b018616fc38787f3101200a450f81af06fe20cc0358ae324da2b7c42f889e80f32b6c0148a1f1366001c572807f092e01e40cf859f220901fe003818280f30b1c56f847115b900c65a39110805301a40148ad7222e2b8c0148ad7093626cc366846b25da13b43e687fd0f9e1ec42488adf0c6a2b740dd88b7117600c403c8ad9010604c408a844b089a10445a3948b22fa16742d185950de101e656e849115be11ac4d2800715ca037c035807f00f204b40ec80bf054d037e0dd915f122a2b14261842c806300a456b849b136611ac57189a5014200c405780b10586008a018c0a100522b5c24d89b308d62b8c4d282c315c6)))) (q (q (ReplayFast.packedGroup 6 0x4da00bc3db008614740c88016800f0514439800701724022003c00704e6160c2aa8231010a06f480586b707fe22d2003c0b303e202ac0038261045e017c18782e7003e1abc30786410c55007e00f8007032e02ac05981f104c20c3c3d282e305ce05f4117805f034a0aac1e54007816607c4055887300e2024c46d89ff02de02b413280070d5e1a942c384b1016a11ac034814504fa1a2a05ac093039d001e00380b5039e01a414d40b58f4a137c0e7866312c502b603880b301560b9c056862a80e303c400fc0b303e202ac0b68173026e22e40348755116a01c470b862b098e0b9c256829b003d02ce0f880ab028a21cc6d98fe9012602e446d815f2aaa2f3476383911eaa47ec45c815900d206ec9048755023e02ccad1829b04e6001c1f9801f803e137a059c1451fd23c1c05c802300fe06f41428fd3153502b605c89c700fd02ae05680b919ca3c1c4398029031a05bc059827304ca098405480ab0d4a004c462828927ee3ab475893f4816702b401480b905ce01e2055c09319ca063405540ad828a091a055c26d0a16099c9af83be815302ec00982630a15029607e935681470e3c077868a80a31c4c0e0915f00a1022e36d9471011501fe018817501f6004a03ccfa7002501861fe806080ab16fc95b4031ab0200c2028c1f3047a095201ec10f1fc5008e01e86db00460b8400982e301d6049c0e0823d053a0144389816b241201e4043805480f307ccac386b680ab47cc02a826723ee34141ac885c80ab004c69b860b0be901468f9830723c225748b180b305be055ca87855e807b0144ad4803d00460b8c1dd82e10026142c0f982c9047a0c3c3074051838200f401182e100260b8c1dd91f3010607249b281410e26142c046880b047a0c3c3aa91c104b900f601182e10c55008e011823d029e061c35282dd2766560467880288047564c01480230d4a49aa018c62b005323e41468012804708f41dd803d00524ecc01181f316261a9c4db84a480530eec01e920905b9008e1dd93b303e6145c58994e303dd007636288f30ff220849344013803a01a400e8013005246f424b8023005a007400980292546204c31589b3038a1b840288031168e574488981d103da09a403f80c10191014600e92a30c562e4414091128063008c00e92a30c5626cc2b28030804700740098029254626cc0288295144e1b2c0d7823d00ea167c05392f08027007406b8055002601440da801d0c9e01e401181d1052a087c1638b47279a07ac52f876b02aa1c1c0898ca902b9008e03c80550026014400e80a90046088ca7088a1097e231c51540238152004c028801d279a1dac3b287690f361ff43fa802302662bec45f88c109b610c4a4582c72346029434f86750cee13a42cd80a3018a04fa011d3cd0eca1ff43b58787003a004c24b925511421a9c25f802308624e34ad58b0a804701449e687690fea1d943fe864f003a18ac0098b0d162a2d1c26d82c7220e13a40118b04815301540098051003a344c0548a29058e2892054c0550026014400e83f7056a21dc50e407980aa004c00e8079052a087c2388cb910ee086a03cc63500aa004c02881b505e60c0c00e80790ea21d9c3b58763101202a45138d13092e04cc0cf925511421aa425f88d323462c3405b80a1023202d41cb8243247e0fa2054c63508e2197a03cc64f00f2004c181801d10ee058a03cc64f003a18ac0098b4708e201e2052c051036a07ac2028af680ab01a400e4013803a035c0288013036a0c0c00e8055015222f457585bd018a01a451093cd1a26352438f82770ed6029405187070f0e1e6c8e4928107f246140a386f68153004c425805080ab004c028884b0c9e004c028801d00d228846898ae91996032c5784013815626cc071801d015a0a7c00981d100aa03040f5835f069218ac14a8b4721ad015608f801d00d2087c0e1805102ba2d4405480550005030600e8069043e332c0aa95ed0529004e0e1848d24da33a40098fd700fa06c445a40ad803a01a410f89b304364e8c14a405180a202ae951801c80a326cc02881df047a26442df859f198a1fc43fe948b135901460ef801d0052167c05688d2804711ac06286590a3612bc102401d81ee03e40ef801d047a07f406181111366008c0ae80ab128a0144127810301c5008e08889b3047a007407c81df036e03040e080230ffe0a52011c1df03fa030c0db87d10b6a037c5f280a1015e02c406d806b0045037e3e885b50f9a1c5c3e581df03fa030c10f80210c62037c108806b22be04f2088c0c12b2503e6060859f00164202060c01d01820cf4060801d0312077a060c11103be007407b821f05c6084433d824902ba1b1c06080f9061e08f40fe812502aa12549bc412583be49e4357829511ba26cc8f0846b03f619a2088c01d24de030400e859f01ee260417189a30cf64a3a060c0f7003a06dc0ef898105c6030411e899081f303dc08881df135626042de82e301f2268a088c01d036e044410f8a250b7a3d2a088c01d24de03dc171801d042207ac36380c50cf606dc2759297251e1f2c10a91b11ad208f40fe40f7803a4b5c01440df83da087c3d68154803b00744d78029036a072c2cf88d2803b037c00e81cb135e16fc061882d24a24d143f78ad1145a46c4631814f238e1a94518401d8396167c36289af01ee2b441718a2d003a) (q (ReplayFast.packedGroup 6 0x140038063058a484c02940638082009c00d82ec80a705e4115807d03920b1416681ff059623a40d381c301ce046c0bc822d005a5554178822504da137c3018911162e03cc02991e5067a563a02fc041004e006c016900905da0b149ed80148083006c0bc8005005a01dc03e81bb0082003c804805f04560d0c9ed81dd0a223ab400a405f80ee05e401680072012052c0c8822b02923492007c1bb00fa01dc0af8179005a001c007814b00be55540c895d527ca349403d851702423264106828b1795017e01a815b1575010601382e50026001400d817900be01049f2903d1f4d017e0c893db1f4d01061728007229a0b143158014804f006c0bc801f008e009c018c08500521804023800723e60eec43d86b50d624a444544027803605e40168159150a09e41158026803f00b484c401b847a001400d801f00620104505833d131d010601880050036007c02085bf01864c1c53a4041803e2b0419e8a1a8063001400d8031003e017c01f804101860414368929680bf267c92889cb007f008c42840318142001400d801f10a200c44cf9251139500c60508851000a006c00f8031007e01069378ac0807f4be4082403197ca0b9c009885108d6202c03d401f831606cc0dc81b70186007c36380d302c24a5c0508be501e2214417384c316e209145a3847926a5007e0d981890305006e034801b0372014c0c181b3035e030c97786ff0e02008438b820f1102004c0b38294803b2204009401b80d20714370801d0026220427d801f24a2290400d89ca803f267c00d8a1a803b01a42cf802d04da0074658804300c5007600e801b143616fc456861f14e100764cf85bf115a187c4fe401b8b3e1b1400e81af014e562c9788abd097e2aba00bc023000500160718005002e4a8c370801b030e2da411e92511555006e00292a313ce03bc0718a5927c200740d7958b0d2a2ef45ec8ccb1789005e00292a302f2001407780e3000e279c5c3803f250e1c7c3b28bc50e6e45340fa821d00d24f82002c031002e006c00381f3003e09b40bc822101de057c016805f0376577414e95550082001478690c52b1e24844a480e72242323c8894041805a55540038fcf1f563a6c7d9804112423084adf92f71f8e3ee411385491ef5017e00b80310036001c00f826d01de00b478b8fa11d1e15347d0815f03760a74aaa8f6b0ad6074c3f5401f81de00b400984d31eb640fc13d8ec680371b6c0c389c701de004c016812700a24fa40804017802e03bc30680e3003608f40cc88ab1059006e071801b003e232c347401f803e038a00bc04d00be00c4a38866d0e26005c8bb81790e2600b400380ef00c609b414683a1121636f420a887d078a549c0248f6a802f038c11e8199005a03bc031828d05c2005a031c0510025017e1e1896f02fd01460988f4d01c24192026c00703e500c65e78bdd13ce06dc499893101c603bc8df8f4b083216ec2dc852f0c2630da00fca43067a2e0a00bc0e324a22d9419e8a3a800f00b400380310452005c0bc91cb009a514400f404d800e08a40bc86e1038a472c67b81a110ee229a00bc0070452005c8e58178802f005c1628b7d1af5010e24c862a802f08a40bc82e116f9001e0268017008608a40bc941b16fa0b1400386b52555001e0268017008608a40bc8b7d058a0904a0d82e100260c3c67b800722ba1aac9148b131f4d005e00b800b2131013600580172132007c021c00b0063005c804401f84520b6c67b81a102f208cc11b830f00c60bea00bc03100be005c02180b8802f017c11e8031002e017c011804d061e0c340338007056247cc545801f0e262df4028888d236a02940514051802e00c400f805f00461c4c8f9830f061a019c5be804d191e01442ad91b50145014602f8051003d019e00593230289017e00f801704de05e4114803100be5054412405f8062005c0bc822f00be08a40f88273009a0284003806705620bb4682896702f202040718179080e03bc04989e1292e2732049c0e3007e1a54072408181c6290c4c28381080e2932033c04d0062001c03382b105d9019e018804d000e0ac40bc82290062005c117805f1a0a07c400f804d000e0f9483984890995017e141805e806302040118c2b002e0204042860103e201348e5800b2aaa008c1818bcd1c7a3b1c01883c31b66019c40187790dea024c13681d302be47cc15c826a8127008c6be91f32b0218aa042c285202a004a018c081002e07c405c81bd004622e490295a900622a6c28f4081802e05e411480971509019e6d98bcd06f641fa026c035003d005e01481f1000e005c0bc827303ca099413081e70452019c0af817513fe005407a80a90d4a04dc01a8081028a00542c6854729622174099825f1f1a3dfc6f48109009a04c44384081816202bc3304071a1763fbc7b24067802e05e411481e704e607c40038137006a019c0f084a900e1019e17680150592019c12c82f080e305e411481e704e6001c01680678b1a151c086401783e222e400b404da166373c8628ed903b6432200bc015061a0c3c011823d002e06b415086bb1829005e0f89208802b0a242858012800f001c439807100160f6c1eb851d0102204c00a802904e607940f8804d010a0e840bb8067071e005a042c1bf029901c6003824707b221cc412405f84ca0bc40b7901080870b9c03f401f83e2) (ReplayFast.packedGroup 6 0x2ad4002933b0cb23f8a013c01127b600c4008804b047a01ac192806d00160a34170803300e500461e1800b006e00c40118019000a018c9f180270022385c0238a3d001e1c4a023c02300324f8c03181c1008e002c13682e7284e4d9438991f3011a1d54087831f09ae01c477d8c6f042603cc21b9000802309b40358715017e2f3417382830e26004403882130cb23fc2013c01900c6001401181c1008e0f0c005826d051a0b9ca1393650e2601ec0468bb70c861d54077832d021e009a01bc26d00b200c40e0807d00ee08f401b83c300160fa40008c6f0322385c03093e5287602241d6811c806f09b4018828d05c2002c1f491ef0786002c00080370e290166327800480ab0b84045404b8092174c097829c802f001c0f98083002d008611e803e802f00143618019007e030c01880a7035e4bbc02a86ff0042005c0254055814e06bc00c8299007d012e0618055033900fe01f817924c200fc0bc80591102031c0098023254601a4025862b010e11ba025c005007e05e402c8881291d00fe031804b00ca033c54e80591336066c005859f00463934053803f142d019603a80cf153a01644cd819b05c60b8450b8013014e041c30f8165253a4e4a02cc06700b2003c88b880b000a28f4327804b05ce0b0202cc00700b2019c032864f00961b0c4cd819b142e06bc46f407b838200b40039213023e4a4441e86a706220bbc141812303f21f9c00d8d7900e711bc6de86530009019e0348065237a006c002867b091a01d430b807300ce0652039c0050c2e050c06e881d1042202438d8a030352266444f899480df207c3fa881d101215942f04067a3be006c40f8a110fea1594879406580c6012c549806500d2283a032c06500362a3a032c063152e068c4c98565014e042c87940638c9e017e003805981d20012027c2e70025012e271800b009606a44cf859f02f2013c02c805f001e0b9c847405f83520cf44bf40598096267c0bc804f0352167c271800b0026186402c80d912fd0166007912c809f11fc23a899502062662025c04b009e05e4002800f222d013e0bc804b036e00fc02c81a30cf6013a02cc059036e1b1c2cf895524a61f3434f829680b311ac88b830b1549013ea9180748097062450d8195036e01d430b859f083100f61708032806300640bc402b9a4a0642007c00f00562f92007c2e30062006c002800f0c9e00ca018c03105ce004c015803b805a35e4237827f11dd00c6173917118460012015c23d00fe008c9f1802d05ce2a1200fc1790032006e041804c80330064007823d000a193c00f8221005a001c00d802b1c4a36fc2b290530ca600ec027803124260a4a018c005005a38946df9053000e194c01d804f006209b46fd8a2301da00f47cb85011f9500f60168dfb1446414c7c18007042e016201dc02d18a6444c10b828e8063018c79b402b8036007c016800703e601ac01580bf06ee38fa015c01b000e07cc00f805f000a196432a93db0075006e007801f000e006c018870900562ab2018c00f003e006c92340278e2a42e42b282948037006c026801f000a11dc23f8019163e0c94007823d0c9e001c035870900da03340488aad18ea1ad43549355252213d434682b5169d006e00d88db001e00b42038fe3009600641158091156a25dc4ff401b801e007c6ec800f005a1c240488fe280330064002800f004e00c4023802d0035009e016870b1c8d006e0ad82788033007c0079247003e003c00c945d005a425c01681148033003c4b28004801f009c00d800f0e260132007c23d00320b9400d801f000e003c0f940198036004c01a80050c9e007c00381f3003245340c880731f4d00ee0168c548037006c01e4027803600b4542401f847a03bc002864f003e00b482c401f8442026a00dc04d003308ac4748193003208ac0428cfb02d10066115803b047a08ac59b820105d9001600d8027003e134c013801b02f2007c003801903e601f403b8153000a08ac03288e92b8500160038027003607cc002802d007a3f8c38980d1001d01960138007003607cc03e801f00ee054c00c826d02f20884016822b11d20a2482985d30416555453f8dfb1f06075402c80630e52085c3a98d111f95018e016902f042e38c200cc02702f2001c00d846b00323f5c11d800503e619b49ed820b00bf00b403790b480b338c44838e1a80a7167c0f1403d805a4022014c2e10025009e00f830d00360a74014801b004e0014075958728760642014c04d0036009c00f82e10c4a271c0148053007a00b446c80590e2605043b08150807b08f400f830d00361b6c0028207107a2efc205803d00ca230a029c02d004a47cc26e88d88053006c4e3801f05c201340168053005200948f984dd2011014e00d802d0a6e56ec020c713201100a600d89c7004e4a8c26884cb009a001c31286db00ee01f407581a70276323c1d8817107e218f404f8a6711d1009e00f830d00361b6c0029141084e19a466a863b002a06144a38190803f006c002801f009a011c042802900821c4c04780350cca198cac08191004e05e424983b28083007c026801b000e56ecac9817900622ab40c0403d812a0262013c0070f8a383a00dc00703e60104013801b02f20014016800700fa014c34b871310f6453435a86a91a9a4d540158b1f25a200f2029c02d2012017c02080270036))) (q (ReplayFast.packedGroup 5 0x3c002802d000e0acc0d595a924264a4438986a7002200bc8044009803e003c00480008017167c00280010c9e00b470f80508007006c00f800b000646f2006d1bd003d002e00b8003000a193c00580e3001a092c23f830b03d1003600f800b01c6000c51e8001000a186400b8019005a001c00a802503e601ac37681e90472056c01e400b800a167c005802d006200aa005c59f000600b400a4003803e000400780030013472c01a80230086021c01d4003803e11ac0078019002e0014000800301c607a40db86ed18e601acad4818e8007007c00080050c321b0c00b800f08d6006497c859f14aa01bc006869d23bd000600f8001237a007c00092a30042472c00e8033009e00b4003804103e5000600480010006017c23f847b00362772001c01f0042004c004800b00be193c001802900660054013859f03ee0862000c05300c6282c000801b13c500060f1800b0aca0002004c01b001100c632c80008013007c0098021000a002401881b708fe038c026806b26b9002600f80050042004c01892f901c61bb40359195001100c600f8017147a007c0278029147e07a2009c01f0042002c0e0801b00c6001c007804d000a1c4c096803f0026011401c8fe91af201cc20a803700620a4411f81f71ff9004e00f800f0e2600a40428fe9002605a201fc01f212e36f40148032801307cc7ba8008800708840014019803200fa022c22100f5010e1368042807b09b4104402f84da00ba019c221006500e6110883c8027095c00940378506004a01ac26d05dd00060008fa08063000479a402b80023d32013c0011e4500960008f98802b00047cb401180023d4a001c179003628f2000c04d01060164000862b00f20006041800300020124035832500da0044441804b017a0d0c28685110a8a19341468031110246f411e8bbf006a01ca008c0692576005469f8251047a01ea000c0030002220c01891bd00d20c044098ee302f5003636585bf10ad00060018883001a00048e5888100d20f0c13691bd10261c4c25f8039032231bc11e80331d250006001826d11060f0c0008ccb038605e402e85d726fa101c06a807d00ee07241d98837013a03fc4e8400da546000a000cd2500020644637400380224cb4136801100021cc43958777008a002c0358003022e3c1c8c08527017207c4046830b238200ac637805700b6438ca82800d0405000e0018be505ce00c2001c011004e004400191db032209b4000800b004a016414384d123321c5423e8e1722023dec55c40258016005401b8031003240240128055007900de00a8c670009009e268907c8023002c0358011064a01b4013803502b6) (q (ReplayFast.packedGroup 1 0x78c004800c8003007c00580e3000a000c000847f000e414c159880b0355001e00f80050016038c23f80030002003c0ec949f003e0704000800b0006) (ReplayFast.packedGroup 0 0x6c001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35259 : (runProg 6 (evenMask 217) (s35259,get4 s35259 0) p35259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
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
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h46 h62 h72 h74 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,Z7474,(R u1 Z3 1)⟩,⟨Z1064,(R Z4891 u72 72),Z1064,Z1064⟩,⟨Z2022,Z5825,Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R Z6901 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4170,(R (R (R Z7716 u30 30) u40 40) u104 104),(R u84 Z183 84)⟩,⟨Z1308,Z5427,Z1308,Z1308⟩,⟨Z2263,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2263,Z2263⟩,⟨(R u127 Z3163 127),(R (R Z7043 u74 74) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z465,Z4508,(R (R (R Z7823 u40 40) u46 46) u104 104),Z465⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5557,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,(R (R Z7164 u74 74) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z4754 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1844 u40 40),Z5712,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2733 113),(R Z6714 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3649,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R (R Z7598 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z1129,Z5105,Z1129,Z1129⟩,⟨Z2122,(R Z5962 u82 82),Z2122,Z2122⟩,⟨Z2989,(R Z6935 u30 30),Z2989,Z2989⟩⟩,⟨⟨Z247,(R Z4342 u106 106),(R (R Z7748 u40 40) u104 104),Z247⟩,⟨Z1381,Z5465,Z1381,Z1381⟩,⟨(R Z2316 u46 46),(R Z6196 u82 82),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3241 63),(R Z7072 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4548,(R Z7840 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5581,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z7196 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z749 79),(R Z4813 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,Z5739,Z1893,Z1893⟩,⟨(R u22 Z2769 22),(R Z6756 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3699,(R (R Z7290 u82 82) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u72 72),(R (R Z7642 u30 30) u92 92),(R u1 Z43 1)⟩,⟨(R u88 Z1217 88),Z5136,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2156,Z6026,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z6980 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4387,(R Z7764 u46 46),(R u15 Z302 15)⟩,⟨(R Z1470 u30 30),Z5504,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2378,Z6256,Z2378,Z2378⟩,⟨Z3264,(R (R Z7112 u74 74) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z620 15),Z4610,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1761,Z5614,Z1761,Z1761⟩,⟨(R u113 Z2572 113),Z6600,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3543,(R (R (R Z7227 u30 30) u82 82) u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4839 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1923,Z5763,Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R (R (R Z6832 u30 30) u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3735,(R (R (R Z7379 u40 40) u46 46) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4038 u72 72),(R (R Z7684 u46 46) u92 92),(R u65 Z127 65)⟩,⟨Z1280,Z5160,Z1280,Z1280⟩,⟨Z2236,Z6078,Z2236,Z2236⟩,⟨Z3096,(R (R Z7009 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4448,(R Z7794 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1527,Z5537,Z1527,Z1527⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6406 u30 30),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7142 u74 74) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4664 u106 106),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1813,(R Z5665 u106 106),Z1813,Z1813⟩,⟨Z2655,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2655,Z2655⟩,⟨Z3613,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z941 u20 20),(R Z4863 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1969,(R Z5789 u106 106),Z1969,Z1969⟩,⟨(R Z2880 u40 40),(R (R Z6868 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3773,(R (R (R Z7437 u30 30) u40 40) u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R Z7486 u116 116),(R u1 Z9 1)⟩,⟨(R Z1071 u86 86),(R Z4898 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R Z5843 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6907 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4180,(R Z7722 u30 30),(R u1 Z201 1)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),(R Z5436 u106 106),(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨Z2273,(R Z6162 u74 74),Z2273,Z2273⟩,⟨(R Z3175 u126 126),(R (R Z7048 u74 74) u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z480 u12 12),Z4522,(R (R (R (R Z7827 u40 40) u46 46) u104 104) u116 116),(R Z480 u12 12)⟩,⟨(R Z1629 u30 30),Z5564,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2522 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,(R (R Z7168 u46 46) u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4761 u72 72) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1859,(R Z5718 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2744 113),Z6723,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R (R Z7616 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),Z5109,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),Z5990,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u126 126),(R Z6943 u116 116),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z262,Z4352,(R (R Z7752 u40 40) u104 104),Z262⟩,⟨(R Z1389 u92 92),Z5470,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2327,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7080 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4576,(R Z7845 u46 46),(R u79 Z556 79)⟩,⟨Z1729,Z5588,Z1729,Z1729⟩,⟨(R u113 Z2540 113),Z6550,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7201 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),(R Z4817 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,Z5744,Z1899,Z1899⟩,⟨Z2791,(R (R Z6760 u46 46) u82 82),Z2791,Z2791⟩,⟨Z3706,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u72 72),(R Z7651 u92 92),(R u65 Z65 65)⟩,⟨Z1236,Z5144,Z1236,Z1236⟩,⟨Z2191,(R Z6036 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R (R Z6988 u30 30) u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4400,Z7768,(R u15 Z318 15)⟩,⟨Z1480,(R Z5514 u106 106),Z1480,Z1480⟩,⟨(R Z2396 u106 106),Z6298,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R (R Z7124 u30 30) u46 46) u74 74),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4628,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1770,(R Z5634 u106 106),Z1770,Z1770⟩,⟨Z2594,Z6622,Z2594,Z2594⟩,⟨Z3572,(R (R (R Z7234 u46 46) u82 82) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4846 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z5769 u106 106),Z1934,Z1934⟩,⟨(R u127 Z2837 127),Z6839,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,Z7387,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,Z4130,(R (R (R Z7690 u30 30) u40 40) u104 104),Z139⟩,⟨Z1286,(R Z5165 u106 106),Z1286,Z1286⟩,⟨Z2241,(R Z6090 u116 116),Z2241,Z2241⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z7019 u40 40) u104 104) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z4462,(R (R Z7801 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5542,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2477 u46 46),(R (R Z6424 u40 40) u104 104),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3319,(R (R (R Z7152 u40 40) u74 74) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R Z2670 u20 20),(R (R Z6650 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3617,(R (R Z7254 u82 82) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z4869 u72 72) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1973 u104 104),(R Z5799 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6879 u46 46),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3799,(R Z7442 u30 30),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7576 u92 92),(R u1 Z18 1)⟩,⟨(R u22 Z1082 22),Z5092,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2086,(R Z5850 u106 106),Z2086,Z2086⟩,⟨Z2968,(R (R Z6914 u82 82) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z226 65),Z4320,(R Z7726 u30 30),(R u65 Z226 65)⟩,⟨Z1343,(R Z5447 u106 106),Z1343,Z1343⟩,⟨(R u76 Z2277 76),(R Z6176 u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 (R (R Z3200 u30 30) u46 46) 62),(R (R Z7052 u74 74) u82 82),(R u62 (R (R Z3200 u30 30) u46 46) 62),(R u62 (R (R Z3200 u30 30) u46 46) 62)⟩⟩,⟨⟨Z484,Z4532,(R (R (R Z7831 u40 40) u104 104) u116 116),Z484⟩,⟨(R Z1655 u92 92),(R Z5569 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2527 113),(R Z6494 u30 30),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7173 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),(R Z4799 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1868 u116 116),Z5726,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2755 62),Z6729,(R u62 Z2755 62),(R u62 Z2755 62)⟩,⟨Z3677,(R Z7281 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,(R Z3895 u72 72),(R Z7629 u46 46),Z35⟩,⟨(R u88 Z1162 88),Z5113,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2139,(R (R Z6002 u40 40) u104 104),Z2139,Z2139⟩,⟨(R (R Z3017 u106 106) u126 126),Z6966,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨Z291,Z4360,(R Z7756 u116 116),Z291⟩,⟨Z1395,(R Z5481 u106 106),Z1395,Z1395⟩,⟨Z2338,(R Z6212 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z7098 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4581,(R Z7851 u46 46),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z1736,(R Z5601 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2544 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z7218 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z761 15),(R Z4823 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,Z5750,Z1906,Z1906⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6772 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3719,Z7356,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4022 u72 72) u106 106),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u1 Z91 1)⟩,⟨Z1262,Z5151,Z1262,Z1262⟩,⟨Z2218,(R Z6056 u92 92),Z2218,Z2218⟩,⟨Z3085,Z6992,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z343 79),Z4412,(R (R (R Z7778 u40 40) u46 46) u104 104),(R u79 Z343 79)⟩,⟨Z1491,Z5528,Z1491,Z1491⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z6322 u40 40) u104 104),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 Z3272 63),(R Z7131 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z5648,Z1796,Z1796⟩,⟨(R u49 Z2610 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,(R (R Z7238 u30 30) u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4852 u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1955,Z5775,Z1955,Z1955⟩,⟨(R u127 Z2847 127),(R (R Z6849 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,(R Z7411 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4142,(R Z7695 u30 30),(R (R Z165 u12 12) u20 20)⟩,⟨Z1291,(R Z5176 u106 106),Z1291,Z1291⟩,⟨Z2245,(R (R Z6104 u74 74) u82 82),Z2245,Z2245⟩,⟨(R (R Z3123 u92 92) u116 116),Z7029,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4486 u106 106),Z7811,(R u1 Z424 1)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5546,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2493,Z6442,Z2493,Z2493⟩,⟨Z3326,(R (R (R Z7156 u40 40) u74 74) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z712,Z4702,Z712,Z712⟩,⟨Z1826,Z5700,Z1826,Z1826⟩,⟨Z2700,(R Z6662 u116 116),Z2700,Z2700⟩,⟨Z3632,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z4880 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1989,Z5811,Z1989,Z1989⟩,⟨Z2912,(R Z6886 u74 74),Z2912,Z2912⟩,⟨Z3827,(R Z7450 u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7587 u30 30),(R u65 Z22 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z5099,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2104,Z5866,Z2104,Z2104⟩,⟨(R u62 Z2978 62),(R (R Z6925 u40 40) u104 104),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u65 Z237 65),Z4332,(R (R Z7731 u30 30) u116 116),(R u65 Z237 65)⟩,⟨Z1361,Z5454,Z1361,Z1361⟩,⟨(R u76 Z2287 76),(R (R Z6188 u82 82) u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3232 63),(R (R Z7065 u74 74) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4540,Z7836,(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5574,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6534,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R Z7189 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),(R Z4807 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,(R Z5733 u106 106),Z1873,Z1873⟩,⟨(R u22 Z2763 22),(R (R Z6752 u82 82) u92 92),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3684,(R Z7286 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u72 72),(R (R Z7638 u30 30) u92 92),(R u1 Z39 1)⟩,⟨Z1171,Z5124,Z1171,Z1171⟩,⟨Z2146,Z6008,Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6972 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z4378,(R Z7760 u116 116),(R (R Z297 u72 72) u86 86)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5491 u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2344,(R Z6228 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R Z7105 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4596 u106 106),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1754,Z5606,Z1754,Z1754⟩,⟨(R u49 Z2548 49),Z6580,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,(R (R Z7223 u46 46) u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4831 u72 72) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,Z5757,Z1918,Z1918⟩,⟨(R u63 Z2808 63),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3726,Z7368,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4030 u72 72),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z116 65)⟩,⟨Z1268,Z5155,Z1268,Z1268⟩,⟨Z2225,Z6070,Z2225,Z2225⟩,⟨Z3091,(R Z6998 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z364,Z4430,(R Z7783 u46 46),Z364⟩,⟨Z1495,Z5533,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6342,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7135 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4652 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R Z5656 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R (R (R Z6639 u40 40) u46 46) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R (R (R Z7245 u30 30) u82 82) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z935,(R Z4859 u72 72),Z935,Z935⟩,⟨Z1959,Z5781,Z1959,Z1959⟩,⟨Z2855,(R (R Z6864 u40 40) u104 104),Z2855,Z2855⟩,⟨Z3765,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4154,(R (R (R Z7712 u30 30) u40 40) u104 104),(R u76 Z176 76)⟩,⟨Z1298,Z5418,Z1298,Z1298⟩,⟨Z2253,(R (R Z6128 u30 30) u74 74),Z2253,Z2253⟩,⟨(R u63 (R u62 Z3127 62) 63),(R Z7034 u116 116),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R (R (R Z7819 u40 40) u46 46) u104 104),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5552 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2503,(R Z6454 u92 92),Z2503,Z2503⟩,⟨Z3352,(R (R Z7160 u74 74) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z719 u74 74),Z4716,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1833,Z5708,Z1833,Z1833⟩,⟨(R u49 Z2719 49),(R (R Z6690 u46 46) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7263 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z1037,(R (R Z4885 u72 72) u106 106),Z1037,Z1037⟩,⟨(R Z2002 u40 40),(R Z5818 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3831,(R (R (R Z7470 u40 40) u46 46) u104 104),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7481,(R u1 Z5 1)⟩,⟨Z1065,(R Z4892 u72 72),Z1065,Z1065⟩,⟨(R Z2024 u104 104),Z5835,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6904 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4174,(R (R (R Z7717 u30 30) u40 40) u104 104),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1321,Z5428,Z1321,Z1321⟩,⟨(R Z2264 u12 12),(R (R (R Z6143 u40 40) u74 74) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3164 127),(R (R Z7044 u74 74) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z469,Z4514,(R (R (R Z7824 u40 40) u104 104) u116 116),Z469⟩,⟨Z1606,(R Z5559 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z7165 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),(R Z4757 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1846,Z5713,Z1846,Z1846⟩,⟨(R u113 Z2738 113),(R Z6720 u30 30),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,Z7604,(R u65 Z27 65)⟩,⟨(R Z1150 u24 24),Z5106,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2125,Z5970,Z2125,Z2125⟩,⟨Z2995,(R (R Z6939 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z249,(R Z4344 u106 106),(R (R Z7749 u40 40) u104 104),Z249⟩,⟨Z1382,(R Z5466 u106 106),Z1382,Z1382⟩,⟨(R Z2318 u46 46),(R Z6198 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3247 63),(R Z7073 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4560,(R Z7841 u116 116),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7197 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z4814 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,Z5740,Z1894,Z1894⟩,⟨(R u62 Z2770 62),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u62 Z2770 62),(R u62 Z2770 62)⟩,⟨Z3701,(R (R Z7291 u82 82) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u72 72),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5138,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2157 u46 46),Z6028,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3056 127),(R Z6981 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4388,(R Z7765 u46 46),(R u15 Z308 15)⟩,⟨(R Z1471 u30 30),Z5506,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2383,(R (R Z6266 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u63 (R u62 Z3265 62) 63),(R (R Z7116 u74 74) u92 92),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4612,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),Z5615,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2573 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3553,(R (R Z7228 u82 82) u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4841 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1924,Z5764,Z1924,Z1924⟩,⟨(R u63 Z2823 63),(R Z6833 u30 30),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3737,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4040 u72 72),(R (R Z7685 u92 92) u116 116),(R u65 Z128 65)⟩,⟨Z1282,Z5161,Z1282,Z1282⟩,⟨Z2237,Z6080,Z2237,Z2237⟩,⟨Z3100,(R (R Z7016 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4452,(R (R Z7798 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1529,Z5538,Z1529,Z1529⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨(R Z3316 u126 126),(R Z7143 u74 74),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4668 u106 106),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1814,Z5666,Z1814,Z1814⟩,⟨Z2658,(R (R Z6646 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3614,(R Z7251 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u84 Z948 84),(R Z4864 u72 72),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1970,(R Z5796 u106 106),Z1970,Z1970⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6870 u46 46),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3774,(R Z7439 u30 30),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R (R Z7567 u30 30) u92 92),(R u1 Z10 1)⟩,⟨(R Z1072 u86 86),(R Z4899 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R Z5844 u106 106),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4184,(R (R Z7723 u30 30) u46 46),(R u1 Z213 1)⟩,⟨(R (R Z1339 u74 74) u82 82),Z5439,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2274,(R Z6168 u74 74),Z2274,Z2274⟩,⟨(R u62 Z3182 62),(R (R (R Z7049 u46 46) u74 74) u82 82),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z481 u12 12),Z4524,(R (R (R Z7828 u40 40) u46 46) u104 104),(R Z481 u12 12)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5566 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),(R Z6486 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R (R Z7169 u46 46) u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),(R Z4764 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5721,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3665,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7617 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),Z5110,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),Z5992,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u106 106) u126 126),Z6945,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u22 Z263 22),Z4354,(R (R Z7753 u40 40) u104 104),(R u22 Z263 22)⟩,⟨(R Z1390 u92 92),Z5471,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2328,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3251 127),(R Z7081 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4577,(R Z7846 u116 116),(R u79 Z557 79)⟩,⟨Z1730,Z5595,Z1730,Z1730⟩,⟨Z2541,(R Z6558 u116 116),Z2541,Z2541⟩,⟨Z3495,(R (R Z7215 u82 82) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R Z4818 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1900,Z5745,Z1900,Z1900⟩,⟨(R Z2800 u126 126),(R (R Z6761 u82 82) u116 116),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3710,(R Z7341 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4014 u72 72),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u65 Z68 65)⟩,⟨Z1256,Z5148,Z1256,Z1256⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨(R u127 Z3063 127),(R (R Z6989 u30 30) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4402,(R (R Z7769 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1481,Z5517,Z1481,Z1481⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6304 u92 92),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u63 Z3269 63),(R (R Z7127 u30 30) u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4632,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,(R Z5635 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6626,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4847 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R Z5770 u106 106),Z1943,Z1943⟩,⟨(R u127 Z2840 127),(R (R Z6841 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,Z7390,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4132,(R Z7691 u30 30),Z141⟩,⟨Z1287,(R Z5172 u106 106),Z1287,Z1287⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨(R Z3120 u92 92),(R (R Z7020 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z411 1),Z4470,(R (R Z7802 u40 40) u104 104),(R u1 Z411 1)⟩,⟨(R Z1549 u126 126),Z5543,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6426,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3320,(R (R (R Z7153 u40 40) u74 74) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z706,Z4694,Z706,Z706⟩,⟨Z1820,(R Z5689 u106 106),Z1820,Z1820⟩,⟨(R Z2671 u20 20),(R (R Z6651 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3618,(R Z7255 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u84 Z952 84),(R Z4874 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1974 u104 104),(R Z5800 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6880 u46 46),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3800,(R Z7443 u30 30),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7577 u92 92),(R u65 Z19 65)⟩,⟨(R u22 Z1083 22),Z5093,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2087,Z5857,Z2087,Z2087⟩,⟨(R u62 Z2971 62),(R Z6916 u82 82),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4322,(R (R (R Z7727 u30 30) u46 46) u116 116),(R u65 Z227 65)⟩,⟨Z1344,Z5450,Z1344,Z1344⟩,⟨(R u76 Z2278 76),(R Z6182 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 (R (R Z3201 u30 30) u46 46) 62),(R Z7058 u74 74),(R u62 (R (R Z3201 u30 30) u46 46) 62),(R u62 (R (R Z3201 u30 30) u46 46) 62)⟩⟩,⟨⟨(R Z485 u12 12),Z4534,(R (R Z7832 u40 40) u104 104),(R Z485 u12 12)⟩,⟨Z1659,(R Z5570 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R (R (R Z6506 u30 30) u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7178 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),(R Z4801 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5728,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2756,(R (R Z6731 u74 74) u82 82),Z2756,Z2756⟩,⟨Z3680,(R Z7282 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3930,(R Z7631 u116 116),(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),Z5117,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2140,(R (R Z6003 u40 40) u104 104),Z2140,Z2140⟩,⟨Z3018,(R Z6968 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4364,Z7757,(R (R Z294 u72 72) u86 86)⟩,⟨Z1398,(R Z5488 u106 106),Z1398,Z1398⟩,⟨Z2340,(R (R Z6220 u46 46) u82 82),Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4583,(R Z7852 u116 116),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,⟨(R u49 Z2545 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7219 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z762 15),(R Z4824 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z5754 u106 106),Z1911,Z1911⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6782 u30 30),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3721,Z7360,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4024 u72 72) u106 106),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u1 Z92 1)⟩,⟨Z1264,Z5152,Z1264,Z1264⟩,⟨Z2219,(R Z6058 u30 30),Z2219,Z2219⟩,⟨Z3086,(R (R Z6994 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4422,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u79 Z344 79)⟩,⟨Z1492,Z5529,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6323 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7132 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4640,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,Z5650,Z1797,Z1797⟩,⟨(R u113 Z2632 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R (R (R (R Z7241 u30 30) u40 40) u82 82) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4853 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1956,Z5776,Z1956,Z1956⟩,⟨(R u127 Z2849 127),(R Z6852 u46 46),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,Z7422,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4146,(R Z7696 u30 30),(R (R Z166 u12 12) u20 20)⟩,⟨Z1292,Z5187,Z1292,Z1292⟩,⟨Z2247,(R Z6108 u74 74),Z2247,Z2247⟩,⟨Z3124,Z7030,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R Z4488 u106 106),(R Z7814 u46 46),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5547,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2496,Z6448,Z2496,Z2496⟩,⟨Z3327,(R (R (R Z7157 u40 40) u74 74) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z713,Z4704,Z713,Z713⟩,⟨Z1827,Z5702,Z1827,Z1827⟩,⟨(R u49 Z2705 49),Z6666,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3633,(R Z7260 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z4881 u72 72),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1993,Z5812,Z1993,Z1993⟩,⟨(R u49 Z2914 49),(R (R Z6889 u74 74) u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3828,(R (R Z7454 u40 40) u104 104),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R (R Z7590 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z5100,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2105,Z5869,Z2105,Z2105⟩,⟨Z2981,Z6927,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),Z4336,(R (R Z7734 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1364,(R Z5457 u106 106),Z1364,Z1364⟩,⟨(R u76 Z2288 76),(R (R Z6190 u30 30) u82 82),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3234 63),(R Z7066 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4542,(R (R Z7837 u46 46) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6536,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R Z7190 u82 82) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R Z4809 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R Z5734 u106 106),Z1885,Z1885⟩,⟨(R u62 Z2764 62),(R (R Z6753 u30 30) u82 82),(R u62 Z2764 62),(R u62 Z2764 62)⟩,⟨Z3686,(R (R (R Z7287 u46 46) u82 82) u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3990 u72 72),(R (R (R Z7639 u30 30) u46 46) u92 92),(R u1 Z40 1)⟩,⟨Z1181,Z5128,Z1181,Z1181⟩,⟨Z2150,Z6010,Z2150,Z2150⟩,⟨(R u127 Z3045 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4379,Z7761,(R Z298 u86 86)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5492 u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2345,(R Z6230 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z7106 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4600,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨Z1757,Z5608,Z1757,Z1757⟩,⟨(R u49 Z2549 49),(R Z6590 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3533,(R (R Z7224 u82 82) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4832 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1919,Z5758,Z1919,Z1919⟩,⟨(R u63 Z2811 63),(R Z6828 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3729,Z7369,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u72 72),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z117 65)⟩,⟨Z1271,Z5157,Z1271,Z1271⟩,⟨Z2229,(R (R Z6074 u40 40) u104 104),Z2229,Z2229⟩,⟨Z3092,(R (R Z7002 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z374 u24 24),Z4436,Z7786,(R Z374 u24 24)⟩,⟨Z1496,Z5534,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6346,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7136 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4656 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,Z5657,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R (R (R Z6640 u40 40) u46 46) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R (R Z7246 u30 30) u82 82),Z3594,Z3594⟩⟩,⟨⟨Z937,(R Z4860 u72 72),Z937,Z937⟩,⟨Z1960,Z5783,Z1960,Z1960⟩,⟨Z2859,(R (R (R Z6865 u40 40) u46 46) u104 104),Z2859,Z2859⟩,⟨Z3767,(R Z7432 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4160,(R (R (R Z7713 u30 30) u40 40) u104 104),(R u84 Z177 84)⟩,⟨Z1302,Z5420,Z1302,Z1302⟩,⟨Z2254,(R Z6130 u74 74),Z2254,Z2254⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z7035 u116 116),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4502,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5553,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2504 u104 104),(R Z6456 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,(R Z7161 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R Z720 u74 74),Z4722,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1834,Z5709,Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R Z6702 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,(R Z7264 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z1038,(R (R Z4886 u72 72) u106 106),Z1038,Z1038⟩,⟨Z2015,(R Z5819 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z6896 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3832,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R Z7484 u46 46),(R u1 Z6 1)⟩,⟨Z1069,(R Z4895 u72 72),Z1069,Z1069⟩,⟨(R Z2025 u104 104),(R Z5839 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,Z4176,(R (R Z7719 u30 30) u46 46),Z194⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),Z5429,(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨(R Z2265 u12 12),(R (R (R Z6144 u40 40) u74 74) u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3165 127),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z477,Z4516,(R (R Z7825 u40 40) u104 104),Z477⟩,⟨(R (R Z1627 u24 24) u30 30),Z5561,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2515 49),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7166 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z4758 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,Z5714,Z1848,Z1848⟩,⟨(R u113 Z2739 113),Z6721,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3654,(R (R (R (R Z7274 u40 40) u46 46) u82 82) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R (R (R Z7614 u40 40) u46 46) u104 104),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),Z5107,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),Z5978,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3006,Z6941,Z3006,Z3006⟩⟩,⟨⟨Z258,Z4348,(R (R (R Z7750 u40 40) u46 46) u104 104),Z258⟩,⟨Z1387,Z5467,Z1387,Z1387⟩,⟨(R Z2319 u46 46),(R Z6200 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3248 127),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4564 u106 106),Z7842,(R u79 Z551 79)⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6546,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R (R Z7198 u46 46) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R Z4815 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,Z5741,Z1896,Z1896⟩,⟨(R u62 (R u22 Z2773 22) 62),(R Z6758 u82 82),(R u62 (R u22 Z2773 22) 62),(R u62 (R u22 Z2773 22) 62)⟩,⟨Z3703,(R Z7292 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u72 72),(R Z7646 u92 92),(R u1 Z45 1)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z5139,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R Z2159 u46 46),(R Z6030 u74 74),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3057 127),(R (R (R Z6985 u30 30) u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4390,(R Z7766 u116 116),(R u15 Z309 15)⟩,⟨Z1478,Z5510,Z1478,Z1478⟩,⟨Z2389,(R (R Z6268 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z7117 u74 74) u92 92),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4616,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1763 u106 106),(R Z5618 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2575 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3555,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4842 u72 72) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1930,Z5766,Z1930,Z1930⟩,⟨(R u63 Z2826 63),(R (R Z6836 u30 30) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,(R (R Z7381 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4042 u72 72),(R Z7687 u92 92),(R u65 Z129 65)⟩,⟨Z1283,Z5162,Z1283,Z1283⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨Z3109,(R (R Z7017 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4456,(R (R (R Z7799 u40 40) u46 46) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1532,Z5539,Z1532,Z1532⟩,⟨(R (R Z2475 u40 40) u46 46),Z6414,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3317,(R Z7144 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4676,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1815,Z5668,Z1815,Z1815⟩,⟨Z2664,(R (R Z6647 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3615,(R Z7252 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z949 84),(R Z4865 u72 72),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1971 u104 104),(R Z5797 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6873,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3793,(R (R Z7440 u30 30) u46 46),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u1 Z11 1)⟩,⟨(R Z1074 u86 86),(R Z4901 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R Z5847 u106 106),Z2083,Z2083⟩,⟨Z2965,(R Z6912 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R (R Z7724 u30 30) u116 116),(R u65 Z221 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),Z5441,(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨(R u76 Z2275 76),(R Z6172 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 (R Z3198 u46 46) 62),(R (R (R Z7050 u74 74) u82 82) u116 116),(R u62 (R Z3198 u46 46) 62),(R u62 (R Z3198 u46 46) 62)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4526 u106 106),(R (R (R Z7829 u40 40) u46 46) u104 104),(R Z482 u12 12)⟩,⟨(R u88 Z1646 88),(R Z5567 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2525 113),(R Z6488 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3413,(R (R Z7170 u74 74) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z737 15),(R Z4765 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1866 u104 104),Z5722,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2750,(R Z6727 u46 46),Z2750,Z2750⟩,⟨Z3668,(R (R Z7279 u46 46) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7619 u46 46),(R u65 Z32 65)⟩,⟨(R u88 Z1159 88),Z5111,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,Z5994,Z2135,Z2135⟩,⟨(R Z3015 u106 106),(R Z6960 u30 30),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u22 Z267 22),Z4356,Z7754,(R u22 Z267 22)⟩,⟨(R Z1392 u92 92),(R Z5474 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2329,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3252 127),(R (R Z7095 u74 74) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4579,Z7848,(R u76 Z600 76)⟩,⟨Z1733,Z5598,Z1733,Z1733⟩,⟨(R u49 Z2542 49),Z6566,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R (R Z7216 u30 30) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4819 u72 72) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1901,Z5747,Z1901,Z1901⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6762 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3713,(R (R Z7349 u30 30) u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4018 u72 72),(R (R (R Z7660 u40 40) u92 92) u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨Z1259,Z5149,Z1259,Z1259⟩,⟨Z2214,Z6050,Z2214,Z2214⟩,⟨Z3068,(R Z6990 u30 30),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4406,(R (R Z7776 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1482,Z5518,Z1482,Z1482⟩,⟨(R Z2398 u126 126),(R Z6306 u30 30),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u63 Z3270 63),(R Z7128 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R Z5636 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2598 49),Z6628,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R (R Z7236 u82 82) u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4849 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5771 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z2841 127),(R Z6844 u46 46),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R Z7394 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4134,(R (R Z7693 u30 30) u46 46),(R (R Z162 u12 12) u20 20)⟩,⟨Z1288,(R Z5174 u106 106),Z1288,Z1288⟩,⟨Z2243,Z6098,Z2243,Z2243⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7021 u40 40) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4472,Z7807,(R u1 Z414 1)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5544 u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R Z2479 u40 40),Z6428,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,(R (R (R (R Z7154 u40 40) u46 46) u74 74) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z707,Z4696,Z707,Z707⟩,⟨Z1821,(R Z5690 u106 106),Z1821,Z1821⟩,⟨(R Z2672 u20 20),(R (R Z6652 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3619,(R Z7256 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z4876 u72 72) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1976 u104 104),Z5803,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u88 Z2900 88),(R Z6881 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3823,(R (R Z7446 u40 40) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R (R Z7581 u30 30) u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u22 Z1086 22),(R Z5095 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2099,Z5858,Z2099,Z2099⟩,⟨(R u62 Z2976 62),Z6917,(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4326,(R (R Z7729 u30 30) u46 46),(R u65 Z232 65)⟩,⟨Z1349,Z5451,Z1349,Z1349⟩,⟨Z2285,(R Z6184 u82 82),Z2285,Z2285⟩,⟨(R u62 (R (R Z3202 u30 30) u46 46) 62),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u62 (R (R Z3202 u30 30) u46 46) 62),(R u62 (R (R Z3202 u30 30) u46 46) 62)⟩⟩,⟨⟨Z512,Z4536,(R Z7833 u46 46),Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R (R (R Z6507 u30 30) u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z4803 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5730,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u62 Z2761 62),(R (R Z6736 u74 74) u92 92),(R u62 Z2761 62),(R u62 Z2761 62)⟩,⟨Z3682,(R (R Z7284 u82 82) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3946 u106 106),(R (R Z7633 u30 30) u92 92),(R u1 Z37 1)⟩,⟨Z1167,Z5118,Z1167,Z1167⟩,⟨Z2144,(R (R Z6004 u40 40) u104 104),Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6970,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z295 u72 72),Z4374,Z7758,(R Z295 u72 72)⟩,⟨Z1401,(R Z5489 u106 106),Z1401,Z1401⟩,⟨Z2342,(R (R Z6222 u82 82) u116 116),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R (R Z7103 u46 46) u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4584,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1750,Z5604,Z1750,Z1750⟩,⟨(R u49 Z2546 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),(R Z4827 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,Z5755,Z1912,Z1912⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6786 u40 40) u104 104),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3722,Z7361,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u72 72),(R (R (R (R Z7669 u40 40) u46 46) u92 92) u104 104),(R u1 Z104 1)⟩,⟨Z1265,Z5153,Z1265,Z1265⟩,⟨Z2223,Z6062,Z2223,Z2223⟩,⟨Z3087,Z6996,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),Z4426,(R (R Z7780 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1493,Z5530,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6334 u46 46),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7133 u46 46) u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4642,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,Z5653,Z1798,Z1798⟩,⟨(R u113 Z2633 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3587,(R (R Z7243 u30 30) u82 82),Z3587,Z3587⟩⟩,⟨⟨(R Z888 u20 20),(R Z4855 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R u127 Z2850 127),(R (R Z6856 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,(R (R Z7423 u30 30) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4148,(R (R (R Z7698 u30 30) u40 40) u104 104),(R (R Z167 u12 12) u20 20)⟩,⟨Z1296,Z5188,Z1296,Z1296⟩,⟨Z2248,(R Z6110 u74 74),Z2248,Z2248⟩,⟨(R u63 (R u62 Z3125 62) 63),(R Z7032 u46 46),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4494,(R Z7815 u116 116),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5548,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2501 u104 104),(R (R Z6450 u30 30) u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3328,(R Z7158 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z717,Z4710,Z717,Z717⟩,⟨Z1828,Z5703,Z1828,Z1828⟩,⟨(R u49 Z2706 49),Z6672,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R (R Z7261 u46 46) u82 82),Z3637,Z3637⟩⟩,⟨⟨Z1023,(R (R Z4883 u72 72) u106 106),Z1023,Z1023⟩,⟨(R Z1999 u40 40),Z5814,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6890 u30 30) u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3829,(R (R Z7468 u40 40) u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,Z7595,(R u65 Z24 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z5102,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2107,Z5954,Z2107,Z2107⟩,⟨(R u62 Z2982 62),Z6930,(R u62 Z2982 62),(R u62 Z2982 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4338,(R Z7737 u46 46),(R u65 Z239 65)⟩,⟨Z1366,Z5460,Z1366,Z1366⟩,⟨(R Z2289 u106 106),(R (R Z6192 u30 30) u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7067 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4544,(R Z7838 u46 46),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5578,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R (R Z7191 u30 30) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R Z4810 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1887,(R Z5735 u106 106),Z1887,Z1887⟩,⟨(R u62 Z2767 62),(R Z6754 u82 82),(R u62 Z2767 62),(R u62 Z2767 62)⟩,⟨Z3688,(R (R Z7288 u46 46) u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3992 u72 72),(R (R (R Z7640 u30 30) u92 92) u116 116),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5129,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2151,(R Z6018 u116 116),Z2151,Z2151⟩,⟨(R u127 Z3049 127),(R Z6977 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4381,Z7762,(R (R Z299 u72 72) u86 86)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5501,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2347,(R Z6232 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R Z7108 u74 74) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R Z1759 u106 106),(R Z5610 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2550 49),Z6594,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R Z7225 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z787 79),(R Z4835 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1920,Z5759,Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R Z6829 u30 30),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3730,(R (R Z7370 u40 40) u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4034 u72 72),(R Z7677 u92 92),(R u65 Z118 65)⟩,⟨Z1273,(R Z5158 u106 106),Z1273,Z1273⟩,⟨Z2230,(R (R Z6075 u40 40) u104 104),Z2230,Z2230⟩,⟨Z3093,Z7004,Z3093,Z3093⟩⟩,⟨⟨(R Z375 u40 40),Z4440,(R (R Z7791 u46 46) u116 116),(R Z375 u40 40)⟩,⟨Z1497,(R Z5535 u106 106),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z669,(R Z4660 u106 106),Z669,Z669⟩,⟨Z1810,Z5659,Z1810,Z1810⟩,⟨(R Z2645 u116 116),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3595,(R (R Z7247 u30 30) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z4861 u72 72) u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1967,Z5784,Z1967,Z1967⟩,⟨Z2860,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2860,Z2860⟩,⟨Z3769,(R Z7433 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4164 u106 106),(R (R (R (R Z7714 u30 30) u40 40) u46 46) u104 104),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1303,Z5421,Z1303,Z1303⟩,⟨Z2256,(R Z6134 u74 74),Z2256,Z2256⟩,⟨(R u63 Z3140 63),(R (R Z7038 u74 74) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4504,(R (R Z7821 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5555,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u104 104),(R Z6458 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3359,(R Z7162 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R Z722 u74 74),Z4724,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1838,(R Z5710 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2731 113),Z6710,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1049,(R (R Z4887 u72 72) u106 106),Z1049,Z1049⟩,⟨Z2016,(R Z5820 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R (R Z6898 u74 74) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3847,(R (R Z7472 u40 40) u104 104),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R Z7485 u46 46),(R u1 Z8 1)⟩,⟨(R Z1070 u86 86),(R Z4896 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R Z5841 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6906 u30 30) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4178,(R (R Z7720 u30 30) u116 116),(R u1 Z200 1)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5432,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2267 u12 12),(R (R Z6158 u74 74) u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3166 127),(R (R Z7047 u74 74) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,Z4520,(R (R Z7826 u40 40) u104 104),Z478⟩,⟨(R (R Z1628 u24 24) u30 30),Z5563,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2518 49),(R Z6472 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R (R (R Z7167 u46 46) u74 74) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z731 15),(R Z4759 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1853,Z5715,Z1853,Z1853⟩,⟨(R u113 Z2743 113),Z6722,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3658,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R Z5108 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5982 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6942 u46 46),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u22 Z261 22),Z4350,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u22 Z261 22)⟩,⟨(R Z1388 u92 92),Z5469,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2326,(R Z6202 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R (R Z7078 u46 46) u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4568,(R Z7844 u46 46),(R u79 Z555 79)⟩,⟨Z1723,Z5587,Z1723,Z1723⟩,⟨(R u113 Z2538 113),Z6548,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R (R Z7199 u82 82) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R Z4816 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,Z5743,Z1897,Z1897⟩,⟨Z2782,(R Z6759 u82 82),Z2782,Z2782⟩,⟨Z3704,Z7305,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u72 72),(R (R Z7648 u46 46) u92 92),(R u65 Z62 65)⟩,⟨Z1235,(R Z5141 u106 106),Z1235,Z1235⟩,⟨Z2189,(R Z6034 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6987 u30 30),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4396 u106 106),(R Z7767 u116 116),(R u15 Z315 15)⟩,⟨Z1479,Z5511,Z1479,Z1479⟩,⟨(R (R Z2395 u106 106) u126 126),Z6292,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R (R (R Z7121 u30 30) u40 40) u74 74) u104 104),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4624 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,Z5629,Z1765,Z1765⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6618 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3561,(R (R Z7233 u82 82) u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4843 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,(R Z5768 u106 106),Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R Z6837 u30 30),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3741,Z7386,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4044 u72 72),(R Z7688 u30 30),(R u65 Z130 65)⟩,⟨Z1285,Z5163,Z1285,Z1285⟩,⟨Z2240,(R Z6086 u46 46),Z2240,Z2240⟩,⟨(R Z3118 u116 116),(R (R (R Z7018 u40 40) u46 46) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z406,Z4458,(R (R (R Z7800 u40 40) u104 104) u116 116),Z406⟩,⟨Z1538,Z5540,Z1538,Z1538⟩,⟨(R (R Z2476 u40 40) u46 46),Z6416,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3318,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4680,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1817,Z5669,Z1817,Z1817⟩,⟨(R Z2669 u20 20),(R (R Z6648 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3616,(R (R Z7253 u46 46) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u84 Z950 84),(R Z4866 u72 72),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1972 u104 104),(R Z5798 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6878 u46 46) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3794,(R (R Z7441 u30 30) u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R (R Z7574 u46 46) u92 92),(R u1 Z12 1)⟩,⟨Z1075,Z5090,Z1075,Z1075⟩,⟨Z2084,(R Z5848 u106 106),Z2084,Z2084⟩,⟨(R u62 Z2966 62),(R (R Z6913 u46 46) u82 82),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u65 Z225 65),Z4318,(R Z7725 u30 30),(R u65 Z225 65)⟩,⟨Z1341,Z5444,Z1341,Z1341⟩,⟨Z2276,(R Z6174 u82 82),Z2276,Z2276⟩,⟨(R u62 (R Z3199 u30 30) 62),(R (R Z7051 u74 74) u82 82),(R u62 (R Z3199 u30 30) 62),(R u62 (R Z3199 u30 30) 62)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4528 u106 106),(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z483 u12 12)⟩,⟨(R u88 Z1647 88),(R Z5568 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2526 113),(R Z6490 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R (R Z7171 u74 74) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z738 15),(R Z4766 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5725 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2753,(R Z6728 u116 116),Z2753,Z2753⟩,⟨Z3672,(R (R Z7280 u82 82) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7625,(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),Z5112,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2138,Z5998,Z2138,Z2138⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z6964 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z282,Z4358,(R Z7755 u46 46),Z282⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨Z2330,(R Z6210 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3253 127),(R Z7097 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4580,(R (R Z7850 u46 46) u116 116),(R u76 Z609 76)⟩,⟨Z1735,Z5600,Z1735,Z1735⟩,⟨(R u49 Z2543 49),Z6568,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R Z7217 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),(R Z4822 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,Z5748,Z1905,Z1905⟩,⟨(R Z2802 u86 86),(R Z6763 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3718,(R (R Z7355 u40 40) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u72 72),(R (R Z7663 u46 46) u92 92),Z88⟩,⟨Z1260,(R Z5150 u106 106),Z1260,Z1260⟩,⟨Z2217,(R Z6054 u92 92),Z2217,Z2217⟩,⟨Z3071,(R Z6991 u30 30),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4410,(R (R Z7777 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R (R Z2399 u106 106) u126 126),Z6318,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 Z3271 63),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4636,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨(R u49 Z2609 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3579,(R (R Z7237 u82 82) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4851 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5772 u106 106),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u127 Z2846 127),Z6846,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,(R Z7395 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4140,(R (R Z7694 u30 30) u116 116),(R Z164 u20 20)⟩,⟨Z1290,(R Z5175 u106 106),Z1290,Z1290⟩,⟨Z2244,(R (R Z6102 u74 74) u82 82),Z2244,Z2244⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7028 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4478,(R Z7808 u46 46),(R u1 Z415 1)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5545,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2492,(R Z6434 u46 46),Z2492,Z2492⟩,⟨Z3325,(R (R (R (R Z7155 u40 40) u74 74) u104 104) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z711,Z4698,Z711,Z711⟩,⟨Z1822,(R Z5691 u106 106),Z1822,Z1822⟩,⟨(R Z2673 u20 20),Z6656,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3620,(R Z7257 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z969,(R Z4877 u72 72),Z969,Z969⟩,⟨Z1977,Z5805,Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6884 u74 74) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3826,Z7448,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R (R Z7584 u30 30) u46 46),(R u65 Z21 65)⟩,⟨(R u22 Z1095 22),Z5098,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2102,Z5860,Z2102,Z2102⟩,⟨(R u62 Z2977 62),(R Z6921 u30 30),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4328,(R (R Z7730 u30 30) u116 116),(R u65 Z233 65)⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨(R u76 Z2286 76),(R (R Z6186 u82 82) u92 92),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 (R (R Z3203 u30 30) u46 46) 62),(R Z7062 u74 74),(R u62 (R (R Z3203 u30 30) u46 46) 62),(R u62 (R (R Z3203 u30 30) u46 46) 62)⟩⟩,⟨⟨(R u15 Z525 15),Z4538,Z7835,(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6526 u30 30),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7186 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4806 u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z5732 u106 106),Z1871,Z1871⟩,⟨(R u62 (R u22 Z2762 22) 62),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u62 (R u22 Z2762 22) 62),(R u62 (R u22 Z2762 22) 62)⟩,⟨Z3683,(R Z7285 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3963,(R (R (R (R Z7636 u30 30) u40 40) u92 92) u104 104),(R u1 Z38 1)⟩,⟨Z1168,(R Z5120 u106 106),Z1168,Z1168⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R (R Z6971 u30 30) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4377,(R Z7759 u46 46),(R (R Z296 u72 72) u86 86)⟩,⟨Z1407,(R Z5490 u106 106),Z1407,Z1407⟩,⟨Z2343,(R Z6226 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R (R Z7104 u74 74) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4592,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1751,Z5605,Z1751,Z1751⟩,⟨(R u49 Z2547 49),Z6578,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R Z7222 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z767 15),(R Z4828 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,Z5756,Z1913,Z1913⟩,⟨Z2806,(R (R Z6811 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3725,(R (R Z7363 u40 40) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u72 72),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z1267,Z5154,Z1267,Z1267⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨Z3089,(R Z6997 u46 46),Z3089,Z3089⟩⟩,⟨⟨(R Z349 u72 72),Z4428,(R (R Z7781 u40 40) u104 104),(R Z349 u72 72)⟩,⟨Z1494,Z5532,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6338 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7134 u74 74) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4644,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,Z5655,Z1799,Z1799⟩,⟨(R u113 Z2634 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R (R (R Z7244 u30 30) u46 46) u82 82),Z3589,Z3589⟩⟩,⟨⟨Z917,(R Z4857 u72 72),Z917,Z917⟩,⟨Z1958,Z5780,Z1958,Z1958⟩,⟨(R u127 Z2852 127),(R (R Z6863 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,(R Z7424 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4152,(R (R Z7702 u30 30) u116 116),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1297,Z5190,Z1297,Z1297⟩,⟨Z2250,(R (R Z6122 u74 74) u92 92),Z2250,Z2250⟩,⟨(R u63 (R u62 Z3126 62) 63),(R Z7033 u46 46),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4498,Z7817,(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5551,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2502 u104 104),(R (R Z6452 u30 30) u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3351,(R (R Z7159 u46 46) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R Z718 u74 74),Z4712,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1832,Z5705,Z1832,Z1832⟩,⟨(R u49 Z2707 49),Z6688,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R (R Z7262 u82 82) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z4884 u72 72) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2001 u40 40),(R Z5817 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6891 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3830,(R (R Z7469 u40 40) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,Z7596,(R u65 Z25 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z5104,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2108,(R Z5958 u74 74),Z2108,Z2108⟩,⟨(R u62 Z2984 62),(R Z6934 u92 92),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨Z244,Z4340,(R (R Z7741 u40 40) u104 104),Z244⟩,⟨Z1367,Z5462,Z1367,Z1367⟩,⟨Z2295,(R Z6194 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R (R Z7070 u74 74) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4546,(R Z7839 u46 46),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R Z4811 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,(R Z5736 u106 106),Z1892,Z1892⟩,⟨(R u62 (R u22 Z2768 22) 62),(R Z6755 u82 82),(R u62 (R u22 Z2768 22) 62),(R u62 (R u22 Z2768 22) 62)⟩,⟨Z3697,(R (R Z7289 u46 46) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3994 u72 72),(R (R Z7641 u30 30) u92 92),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5134,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2152,Z6022,Z2152,Z2152⟩,⟨(R u127 Z3050 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4385,(R (R Z7763 u46 46) u116 116),Z300⟩,⟨Z1447,Z5503,Z1447,Z1447⟩,⟨Z2376,(R Z6248 u92 92),Z2376,Z2376⟩,⟨(R u127 Z3263 127),(R (R (R (R Z7111 u40 40) u74 74) u92 92) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4608,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1760 u106 106),Z5613,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2551 49),Z6598,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,(R Z7226 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z788 79),(R Z4836 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1922,(R Z5761 u106 106),Z1922,Z1922⟩,⟨(R u63 Z2815 63),(R Z6830 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R (R Z7378 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4036 u72 72),(R (R Z7683 u46 46) u92 92),(R u65 Z126 65)⟩,⟨Z1274,Z5159,Z1274,Z1274⟩,⟨Z2235,(R (R Z6076 u40 40) u104 104),Z2235,Z2235⟩,⟨Z3094,(R Z7006 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4444 u106 106),(R Z7793 u46 46),(R (R Z376 u24 24) u40 40)⟩,⟨Z1499,Z5536,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7140 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z671,(R Z4662 u106 106),Z671,Z671⟩,⟨Z1812,Z5663,Z1812,Z1812⟩,⟨Z2652,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2652,Z2652⟩,⟨Z3596,(R Z7248 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R Z940 u20 20),(R Z4862 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1968,Z5786,Z1968,Z1968⟩,⟨Z2870,(R (R Z6867 u40 40) u104 104),Z2870,Z2870⟩,⟨Z3771,(R Z7434 u30 30),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4168,(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),(R u76 Z182 76)⟩,⟨Z1304,(R Z5424 u106 106),Z1304,Z1304⟩,⟨Z2259,(R Z6136 u74 74),Z2259,Z2259⟩,⟨(R u127 Z3162 127),(R (R (R Z7041 u74 74) u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4506,(R (R Z7822 u40 40) u104 104),(R Z455 u74 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5556,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6460 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R (R Z7163 u46 46) u74 74),Z3392,Z3392⟩⟩,⟨⟨(R Z723 u74 74),(R Z4753 u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1843 u40 40),Z5711,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2732 113),(R Z6713 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3645,(R (R Z7268 u46 46) u82 82),Z3645,Z3645⟩⟩,⟨⟨Z1063,(R Z4889 u72 72),Z1063,Z1063⟩,⟨Z2019,(R Z5821 u106 106),Z2019,Z2019⟩,⟨(R u113 Z2946 113),(R Z6899 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3848,(R (R Z7473 u40 40) u104 104),Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35259 ok35259)
