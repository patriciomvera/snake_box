import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s35509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 1062950674377408524) (lf 57349)) (node (lf 1368227) (lf 6862891436130552741904) (lf 7969903275824812474438) (lf 1368227)) (node (lf 1941707) (lf 864786794020339758) (lf 1941707) (lf 1941707)) (node (lf 16846250155) (lf 122606687322150) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174032212100) (lf 3391835) (lf 8560199058696801173524) (lf 79174032212100)) (node (lf 131403384938639) (lf 927827290380009496) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 131954281152576) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 972882535221231672) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 113260637044803) (lf 1044936275599491120) (lf 14161191059)) (node (lf 3825655833) (lf 1135024762163740696) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 1135023662652194900) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 1098989367538040895) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 8707836078174203740210) (lf 14698111115)) (node (lf 1564855) (lf 981870488727535644) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 122608700391436) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 9002812823478508863496) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335435) (lf 3506487) (lf 1099008059235991564) (lf 1335435)) (node (lf 6715398561535624495238) (lf 7084333429808762830864) (lf 972892974407680082) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 981880382721572910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 1044940128319766570) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 3195235) (lf 828753594659766310) (lf 13624369291)) (node (lf 7718002739) (lf 819750793317302296) (lf 7718002739) (lf 7718002739)) (node (lf 1098995421161226388) (lf 9298239982621621616704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 138554908754148) (lf 122608163717180) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 117108525670547) (lf 1134996725959720976) (lf 1098986069003108400) (lf 117108525670547)) (node (lf 1531963) (lf 1080956280015552540) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 138546787582048) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 1062972122102333528) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 107215269593152) (lf 882806688208945208) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 864791195288076342) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 129749620613132) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 7969939270536971042824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1062930883168043028) (lf 10000343173)) (node (lf 32438747488267) (lf 7822284257551779889168) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953392339) (lf 927841585239539766) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943791) (lf 127558314950704) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3375473) (lf 1098969576328888358) (lf 9731956875)) (node (lf 7852154901) (lf 864793387331960856) (lf 7852154901) (lf 7852154901)) (node (lf 135804250415303) (lf 131955757547606) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1044942878508122180) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 13087211544) (lf 1044953867785797680) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 8043600157037493141532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 882810539452432392) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 1099008066416705644) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 8707809059874974351416) (lf 86441664369572614215221262)) (node (lf 14295801989) (lf 14362673238) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 1004411578487455764) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 1044916484389896204) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 7231970434992514236436) (lf 11208351879)) (node (lf 15839232170) (lf 963849491537641488) (lf 15839232170) (lf 15839232170)) (node (lf 64327403610195) (lf 927843784262795322) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194349) (lf 97862910967858) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 846774590507466800) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 14227767320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 8855392031758801862734) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 1062958370959122502) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107210760) (lf 95668787241006) (lf 7231970451485188653106) (lf 84628054252200188107210760)) (node (lf 139101174472891) (lf 119857237147676) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 1099000913752653832) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 9002677715489687502856) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 1135039060579942512) (lf 1098981670956793916) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1135039058768003184) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 1062972117538930708) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522847) (lf 129749620228108) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 1098986069003108364) (lf 155659)) (node (lf 1368103) (lf 702640713149677584) (lf 972886377337913414) (lf 1368103)) (node (lf 1695823) (lf 11677728814) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 1004400584847409194) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 92368641532036) (lf 3277149) (lf 945837291782946836) (lf 92368641532036)) (node (lf 1071961176664227982) (lf 1080949679992307736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 8855392024062220468288) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 1062950674377728056) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 819744752043212816) (lf 972880879511109680) (lf 14161240211)) (node (lf 66524279136281) (lf 131948912312344) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 981902372954128470) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 115455097012306) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 1080966176089964602) (lf 9003056040948131495986) (lf 51129237069845)) (node (lf 96716463925156082222497824) (lf 1134992876326617116) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 122609103093772) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 828737104401334280) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 8707610881700160389140) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8043564121643404345360) (lf 1044953867785830488) (lf 8486322024707295297670)) (node (lf 1974417) (lf 1135002771931267118) (lf 1974417) (lf 1974417)) (node (lf 16980484325) (lf 105015306240048) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559941) (lf 3342691) (lf 1062940778772693030) (lf 15944059559941)) (node (lf 133602945163411) (lf 954858784151683096) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587159) (lf 119860592590926) (lf 48934106587159) (lf 48934106587159)) (node (lf 138554908639444) (lf 891820484734795844) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 116558232961156) (lf 102265520603160) (lf 1044943972181000240) (lf 116558232961156)) (node (lf 94905178124558541550665754) (lf 95667980976156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 122608700391487) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 127550328922204) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87971467575444) (lf 14631067738) (lf 7453376419664914595896) (lf 87971467575444)) (node (lf 680003) (lf 100066833399862) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 134155384815628) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 9002983960264349253640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3342661) (lf 7231925398996240449556) (lf 1105927)) (node (lf 1342130966965346314) (lf 9298023783451228373008) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 120410819158163) (lf 1080963973644025910) (lf 120410819158163) (lf 120410819158163)) (node (lf 8855513644349823500462) (lf 860288695843356722) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3539313) (lf 909820588183650346) (lf 11745222795)) (node (lf 7852204053) (lf 102261024309272) (lf 7852204053) (lf 7852204053)) (node (lf 135804116066455) (lf 131956025983066) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 1062957271447494724) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 48929945346069) (lf 878301993364799516) (lf 129749620588592) (lf 48929945346069)) (node (lf 4362575931) (lf 102265050841116) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 909801897895477256) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 828737101985054728) (lf 974943) (lf 974943))) (node (node (lf 1564833) (lf 1135024764781297750) (lf 8707836081472738623544) (lf 1564833)) (node (lf 47834057990151) (lf 1376376) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 945860935041040404) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 828753594659684364) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 7748515297854340235284) (lf 13356032135)) (node (lf 1433647) (lf 981863891657768976) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 963872582892437562) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 1062954527366152242) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 3416479) (lf 972875381952888880) (lf 10805715081)) (node (lf 135802102669491) (lf 16107044888) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769369) (lf 981897974907617358) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615731) (lf 1004418179181199434) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378251) (lf 1597608) (lf 9002857882564526833714) (lf 1946378251)) (node (lf 12953559197) (lf 138548935098396) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 122606686879756) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 891787497708060680) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 819734300642705424) (lf 9002920942854914785348) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 819750796135940142) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255283307) (lf 122606686961702) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 972875381952888844) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1098989367538040844) (lf 1204357)) (node (lf 1324114369164140550) (lf 819747500822282256) (lf 9002956974950468698186) (lf 1324114369164140550)) (node (lf 12322920488879339913230) (lf 927837187193028654) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1639371844329750628) (lf 891817740988891178) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885787659) (lf 3375457) (lf 8560262109091584475156) (lf 2885787659)) (node (lf 62125695688721) (lf 102265856147480) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771141) (lf 8855401031261475225664) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867093) (lf 882808887433527356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677893651) (lf 13087408144) (lf 1098981670956531760) (lf 1677893651)) (node (lf 66524816023577) (lf 1135039055815114776) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407790235) (lf 1135024762163822678) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 1062972121699680338) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 1135009371618508858) (lf 7969840217733447778360) (lf 33537050976269)) (node (lf 96718788228421268019740704) (lf 819750800967778350) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693637) (lf 118753631862796) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73733) (lf 3375425) (lf 846758097833033748) (lf 73733)) (node (lf 128105521160329) (lf 819734303461523472) (lf 9003074076237361938520) (lf 128105521160329)) (node (lf 63228026216531) (lf 8855274924974350483510) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211023) (lf 107758515421232) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094170578948) (lf 3342697) (lf 7453313359374526644262) (lf 1206980094170578948)) (node (lf 1089971177395601554) (lf 95665565057048) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 47834326425623) (lf 117661971955796) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 1004413780731969604) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 1335320) (lf 111056849027120) (lf 3691192343)) (node (lf 138001394393267) (lf 8855220867485170778140) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861204) (lf 122610042732607) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 129757338239068) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270363) (lf 16107462768) (lf 9002902921859335503928) (lf 270363)) (node (lf 1728707) (lf 102265856655418) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 860285395295158292) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 81367081844748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 9002812830075578630164) (lf 4764803079)) (node (lf 12550758539) (lf 119856431841296) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056162730178) (lf 9298239977124063477814) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 70926084186217) (lf 1004410480989077554) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3309941) (lf 9002812842170206535722) (lf 13892968591)) (node (lf 11363716799950966112276) (lf 954868679756480536) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798002144061472918) (lf 983136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 909835989198389318) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945329673) (lf 13087506460) (lf 1099008059235991600) (lf 48929945329673)) (node (lf 8389107771) (lf 7822284264148849655836) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695256) (lf 105012488011784) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 1062924286097981448) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 131952334995552) (lf 1098979471933538360) (lf 1564827)) (node (lf 12027736550504384708614) (lf 116559507816532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621357445551800420) (lf 972858889748545556) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391773) (lf 103358119936012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 8707745989688981749780) (lf 13745036271621)) (node (lf 91276186993368266130636814) (lf 1134986279256850448) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51133264076869) (lf 102262635233338) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679219) (lf 1098976173398679602) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3383707) (lf 1098976173398310960) (lf 5570207763)) (node (lf 135801968418983) (lf 113256140750872) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376788) (lf 963886874932985940) (lf 14564376788) (lf 14564376788)) (node (lf 8255332443) (lf 111057050501194) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 13087719478) (lf 8707746006181656166450) (lf 6107389979)) (node (lf 1135012671898730652) (lf 954848889352650780) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 105015306240012) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 1098953083654111240) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 963849490866044944) (lf 9002956971651933814852) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 837765194645454894) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 1004406082137194534) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 846777889042399244) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1062968266563715084) (lf 1204359)) (node (lf 100616656707719) (lf 1080956279210246160) (lf 9002983996548232970314) (lf 100616656707719)) (node (lf 16040714439) (lf 954858786567913518) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091627) (lf 972882534281707562) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3490145) (lf 1098959680724238356) (lf 5033517067)) (node (lf 1369155863667154960) (lf 11275075608) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1098997070630109380) (lf 1080969471202164800) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 112434676557187077582389332) (lf 1004418178241675324) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5704458261) (lf 981874338628845584) (lf 972885277557686320) (lf 5704458261)) (node (lf 12886417590) (lf 864783497901375516) (lf 12886417590) (lf 12886417590)) (node (lf 1126021967331803290) (lf 1135026961187078234) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658419772) (lf 122610042765400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 927847087293972544) (lf 9002857885863061717048) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 95668786692142) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 827461) (lf 127556167467020) (lf 827461) (lf 827461)) (node (lf 3285391) (lf 9002902895471056437256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 945837291111579668) (lf 4630618117)) (node (lf 1044936279962468488) (lf 837748701971038224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222141603906) (lf 12214599734) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 118760074313776) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3260781) (lf 9002839861568947552294) (lf 5301739535)) (node (lf 3825623061) (lf 12214255640) (lf 3825623061) (lf 3825623061)) (node (lf 103367511432038939215052822) (lf 14228062292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 1004421477313478724) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 119859854393368) (lf 115454895603760) (lf 5838921751)) (node (lf 102816351084699) (lf 100066027552796) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788973043740) (lf 666607518017028104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609204256956) (lf 1062977062656868447) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 221199) (lf 16913031292) (lf 8707773031077955321912) (lf 221199)) (node (lf 1459221259480481796) (lf 105564391538752) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 882810540257738772) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 909808493555515404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 7969822183543728963604) (lf 9597689991)) (node (lf 129204361715851) (lf 138548129792016) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 12483035194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242032) (lf 1004418177570586674) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 26939175854093) (lf 3424633) (lf 9002839863767970807850) (lf 26939175854093)) (node (lf 65424633258023) (lf 1080969471201902616) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882133) (lf 16912449656) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 1004421477447696454) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84626873552489231146975240) (lf 1080953531236483100) (lf 7453313365971596410930) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 864776898415689756) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 1044957718224109576) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 138551552344160) (lf 7969876248729490063420) (lf 1826967)) (node (lf 1035945575865442498) (lf 131952670539872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 1044916484390510612) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359007) (lf 115454224236556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188963496839159814) (lf 3424599) (lf 8707754996888236507156) (lf 1188963496839159814)) (node (lf 91277957943849737030778894) (lf 92369445945368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 116561118134336) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 891817741928415288) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 3506559) (lf 909828284765110320) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 116554675683352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777876) (lf 981901275053113428) (lf 1777876) (lf 1777876)) (node (lf 16980599003) (lf 1044957722653294666) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 1080971125167358006) (lf 9002920932959310135346) (lf 14698127515)) (node (lf 516151) (lf 8043744272225569259548) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 122607894986764) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 7748434226463977652232) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813393) (lf 1134986279256260624) (lf 1098986069003305028) (lf 10805813393)) (node (lf 14698504331) (lf 105564793733166) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 909818390569893926) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 945857082320945164) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 1098979471933243404) (lf 90117)) (node (lf 1400995) (lf 7084252365015470014480) (lf 909835982554611782) (lf 1400995)) (node (lf 15906463941) (lf 113261375242286) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 1044957720237375526) (lf 15772246187) (lf 15772246187))) (node (node (lf 756683911430455428) (lf 3490139) (lf 8707773011286746021908) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 954848888546885656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 12885884992) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1004421476508172344) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 89619861536784) (lf 1062950674377408560) (lf 12013723795)) (node (lf 8120639543) (lf 119853210615832) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 1080980466855444564) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 1098989367538212938) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 12483584058) (lf 9002983983354093436978) (lf 14698373275)) (node (lf 1564847) (lf 9298140883638609985564) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 108858027065356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 7231952413996934955016) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597579) (lf 3522871) (lf 747678905225494548) (lf 1597579)) (node (lf 8486322024707362447522) (lf 95667175669776) (lf 9002984000946279481426) (lf 8486322024707362447522)) (node (lf 1974479) (lf 981880384332185646) (lf 1974479) (lf 1974479)) (node (lf 16980517101) (lf 1044957720505810986) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624500363) (lf 3228003) (lf 882796790993518630) (lf 13624500363)) (node (lf 11289920815357227327506) (lf 837765192095219736) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1098997070629994644) (lf 1135012667536113728) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 138554908754132) (lf 1044957721713770556) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 117108525670533) (lf 11275624472) (lf 945864778902454320) (lf 117108525670533)) (node (lf 67623924949035) (lf 92369446699036) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 1135039055815180400) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245757) (lf 1098997069152944216) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 13825761358) (lf 8560172056890246201400) (lf 103914386186389)) (node (lf 565315) (lf 12215189558) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 129757338238988) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 9002956938666584981512) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 1098959680723877908) (lf 13221568645)) (node (lf 58827831894059) (lf 7896071233846752313360) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092925651) (lf 963870382258569270) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911055) (lf 129749620351024) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3457393) (lf 9003074048749571244070) (lf 9731956871)) (node (lf 499769) (lf 12482723864) (lf 499769) (lf 499769)) (node (lf 119311441649815) (lf 14362280022) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 1044942872669577284) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 138549404860440) (lf 1062968266563715120) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 819740900531290140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 882780300131205128) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 666607512983797768) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 116561319559252) (lf 9002956965054864048184) (lf 1319067)) (node (lf 1026937276495052932) (lf 14631108698) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 909808493555867668) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 1062930883167813644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 7969840197942238478356) (lf 13355835527)) (node (lf 1933482) (lf 8855401004873196158992) (lf 1933482) (lf 1933482)) (node (lf 48933972369429) (lf 954865382027067450) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194345) (lf 122607492628530) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035244966473436872716) (lf 3219847) (lf 882803388063301680) (lf 10035244966473436872716)) (node (lf 93696104730989123407757334) (lf 14362001432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769429) (lf 8043744299713359953998) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 1062972120894373958) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 105564391891008) (lf 7969840214434912895026) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 10469769244) (lf 12685107357) (lf 12685107357)) (node (lf 843843) (lf 81370235961356) (lf 843843) (lf 843843)) (node (lf 2023647) (lf 801715503818473480) (lf 2023647) (lf 2023647))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 7969885260326791331908) (lf 2214830105)) (node (lf 1663051) (lf 138549740404856) (lf 1663051) (lf 1663051)) (node (lf 131957033566376) (lf 1098983322371915796) (lf 131957033566376) (lf 131957033566376)) (node (lf 3277089) (lf 134148203610124) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522863) (lf 972886377069330444) (lf 9518817189505810874372)) (node (lf 56628003266567) (lf 702640714760290320) (lf 8707836089169320017990) (lf 56628003266567)) (node (lf 61028197556295) (lf 131953073193006) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 882810541734133802) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 3293533) (lf 8707809040083765051412) (lf 1138699)) (node (lf 8781505959233624260750) (lf 85769960259608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 954868682172563520) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 1098983324787834936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 103360267518000) (lf 14161436819)) (node (lf 4362543129) (lf 8053850136) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357895706) (lf 981902374564741206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 122609640112210) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237069837) (lf 1080971125435793466) (lf 9003074055346641010738) (lf 51129237069837)) (node (lf 96718788228421268288241712) (lf 1080949680529866780) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 115455096930316) (lf 7047258181) (lf 7047258181)) (node (lf 141304157569216) (lf 8707691939896383438856) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1089541) (lf 3506491) (lf 765693303735009300) (lf 1089541)) (node (lf 101716168335497) (lf 783705506442493968) (lf 1062968266563747928) (lf 101716168335497)) (node (lf 16107815056) (lf 1080959576134516782) (lf 16107815056) (lf 16107815056)) (node (lf 1941733) (lf 105015708942384) (lf 1941733) (lf 1941733))) (node (node (lf 9887580933094851559428) (lf 3178857) (lf 6789203551122010554406) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 981880382318559256) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254343) (lf 13825212494) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 107214866432024) (lf 1062958370958917680) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 7600842270470639566876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 107764958093380) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 127558314950748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103364831715482) (lf 14631329882) (lf 7969885253729721565240) (lf 103364831715482)) (node (lf 1614019) (lf 864793394311331898) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1004393986301149204) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 1062924286098636808) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 7969795161945964691476) (lf 1006706695)) (node (lf 12550791339) (lf 113259361976336) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 100063611977782) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 1004403883919212594) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3178869) (lf 972870983906361386) (lf 13892706443)) (node (lf 499733) (lf 1080966172666970136) (lf 499733) (lf 499733)) (node (lf 9076798002144061571270) (lf 14630715482) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 1098986074036666436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 18143619751945) (lf 878304192388087836) (lf 134148203970608) (lf 18143619751945)) (node (lf 35738222026781) (lf 8855274910680699322396) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 1004418174752014344) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 882780298318807048) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 119859854442586) (lf 9002983986652628320312) (lf 1826977)) (node (lf 12027736550504854511682) (lf 16912810108) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 945837291984273428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 972868784883023884) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7969876226739257507860) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 9298140877041540218896) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 981886979791339578) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 1062972119552196658) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87970662170760) (lf 3506557) (lf 97862709297200) (lf 87970662170760)) (node (lf 101717107859607) (lf 983064) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498068) (lf 113257751511118) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8389615723) (lf 972888583004946506) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959660571) (lf 131952670957680) (lf 7305793456577180106802) (lf 3959660571)) (node (lf 16980123837) (lf 7896134290838605381660) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 12818186252) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 972852292208689160) (lf 1827007) (lf 1827007))) (node (node (lf 2214797329) (lf 837748699420622864) (lf 7969939303522319876164) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 8855256906177794457646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 1004400584578973734) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 97862709297164) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1098993765584617484) (lf 1335429)) (node (lf 100617059377319) (lf 864783497096069136) (lf 972888576361168970) (lf 100617059377319)) (node (lf 13893198023) (lf 927837188803641390) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441600868458) (lf 1004411579963850794) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033271307) (lf 3408225) (lf 8707836061681529323540) (lf 5033271307)) (node (lf 62126769446929) (lf 105564391079960) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 963875881427320896) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389599349) (lf 1004410481660166204) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946329107) (lf 927831143100301328) (lf 891820483057057840) (lf 1946329107)) (node (lf 106115288719529) (lf 138546787581976) (lf 106115288719529) (lf 106115288719529)) (node (lf 1126021967331868874) (lf 1135024762164019286) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 1098993770618060882) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 1135014320964337722) (lf 846777891189915704) (lf 51129237020685)) (node (lf 106115557171361) (lf 837765199477293102) (lf 106115557171361) (lf 106115557171361)) (node (lf 893029) (lf 122610042732556) (lf 893029) (lf 893029)) (node (lf 3227907) (lf 882780299929878536) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 882786895388868628) (lf 4630585349)) (node (lf 101166412513416) (lf 819734305072136208) (lf 1099008059235991644) (lf 101166412513416)) (node (lf 50033618214931) (lf 105565330604086) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584210991) (lf 108864469516336) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094371930116) (lf 3178861) (lf 7969822193439333613606) (lf 1206980094371930116)) (node (lf 1089973376418857106) (lf 1135002771930857496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003799) (lf 119860995244116) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147447) (lf 945863680263340100) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 1597464) (lf 1062960569982206000) (lf 5838675991)) (node (lf 103916399583387) (lf 783712105122873372) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839366271999406669852) (lf 127558314950719) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975676) (lf 134148203995228) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270359) (lf 1335416) (lf 7748542339243313807416) (lf 270359)) (node (lf 1613893) (lf 12886278208) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1004400583371014164) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 801722100888010764) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 6936804515414115024916) (lf 4764852231)) (node (lf 15772115115) (lf 9664462864) (lf 15772115115) (lf 15772115115)) (node (lf 8043744303020015894674) (lf 105565599039546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695729) (lf 1004411580500721714) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7231952432688632627242) (lf 7600842263877932630150)) (node (lf 1499191) (lf 963875879145439256) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 16912449632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 909835982755938374) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846101) (lf 927831143905607708) (lf 6936804531906789441586) (lf 48932092846101)) (node (lf 68723570860061) (lf 8043645193033766928412) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 74773166784520) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 1098953083653816328) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 10939727968) (lf 8707908139066776682552) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 1135023665605214292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311524) (lf 1004421474092253204) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440925) (lf 107756703318028) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9739988966106397196292) (lf 3293523) (lf 9002893894868871446548) (lf 9739988966106397196292)) (node (lf 91277957943850287122169894) (lf 1080943083460100112) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672078421) (lf 1135009369001033786) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986896979) (lf 1099000916571226162) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570224147) (lf 3408255) (lf 846777889042399280) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 113257751363608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564376788) (lf 963886876543598676) (lf 14564376788) (lf 14564376788)) (node (lf 8255135803) (lf 122609103241290) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 963870386754863158) (lf 9002893911361545863218) (lf 10537361555)) (node (lf 1564735) (lf 8855392004271011168284) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 97862910623756) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 6789203534629336137736) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 79171279847440) (lf 972885277826285636) (lf 6509830161)) (node (lf 14698537163) (lf 8855274920576303972398) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 882796792805621798) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 882806686598234124) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1098997064119549964) (lf 1335431)) (node (lf 127005875314855) (lf 92368641392656) (lf 1062960569982353482) (lf 127005875314855)) (node (lf 16040714383) (lf 963865984212058158) (lf 16040714383) (lf 16040714383)) (node (lf 16175177963) (lf 1004421475568648234) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 3514795) (lf 8707908119275567382548) (lf 11476787339)) (node (lf 1466419) (lf 131952670539800) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 105561170116672) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139104664576213) (lf 972882535489667132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946329093) (lf 1080953530431176720) (lf 107758314094640) (lf 1946329093)) (node (lf 12416630952) (lf 11275567132) (lf 12416630952) (lf 12416630952)) (node (lf 9224371956382669815962) (lf 9298239996915272777818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 1044957723592818776) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 981890282822516800) (lf 7305793459875714990136) (lf 85837127537679366701088780)) (node (lf 1153027620231151800) (lf 1080959579355742254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 127550328922124) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 7969903241739952013320) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3522881) (lf 972858889278455828) (lf 172037)) (node (lf 1044936279962468488) (lf 837748703581650960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 131953610063926) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 122610042732592) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239499) (lf 3309933) (lf 9002893904764476096550) (lf 3154239499)) (node (lf 499763) (lf 100062001020952) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 138552693194836) (lf 119311441748167) (lf 119311441748167)) (node (lf 113038991888536552793096246) (lf 107764958068804) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12282159251) (lf 13087014936) (lf 1062964968028782640) (lf 12282159251)) (node (lf 138001260109995) (lf 7600878299267658596380) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441811996) (lf 1004393985495842824) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056891) (lf 1062977070374420584) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 113262784675918) (lf 9002920936257845018680) (lf 778267)) (node (lf 11953940565910645915652) (lf 1135012670488936512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 882786897200971796) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 945837291111350284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 828743701471100948) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 954842292282884112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 131953878499386) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323209264) (lf 972882534818578482) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26939175854089) (lf 3449251) (lf 882798991627550762) (lf 26939175854089)) (node (lf 65424633159703) (lf 105561169854488) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 7896161339924160348238) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445950943320) (lf 108858027245638) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054144109948558278664) (lf 107212853674012) (lf 7969822200036403380274) (lf 84628054144109948558278664)) (node (lf 8389107741) (lf 113260167282716) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 1062954524547579912) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 7969660047360073564168) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 131952335061104) (lf 882808887232200764) (lf 1564815)) (node (lf 963883583311200390) (lf 11275272288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 1044957719029415956) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440927) (lf 118753161773068) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188963496839159812) (lf 3539287) (lf 7748542319452104507412) (lf 1188963496839159812)) (node (lf 96218744414351) (lf 783712100156669976) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 117660629778496) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846332147) (lf 1004411580903374904) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 3539327) (lf 945857082320945200) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 116556286296088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 9298140914424935563348) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 1062960575552520266) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 107214598504502) (lf 9002956961756329164850) (lf 12550627475)) (node (lf 516143) (lf 963856088607408156) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 122608163454988) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 7969795155348894924808) (lf 8658034785) (lf 8658034785))) (node (node (lf 12953329821) (lf 756690508969115664) (lf 8707908145663846449220) (lf 12953329821)) (node (lf 129207314800843) (lf 7822284274044454305838) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1004413778718703654) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 972878680487821324) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 972885277557686284) (lf 155653)) (node (lf 1466531) (lf 85771570872336) (lf 9002920943954426413126) (lf 1466531)) (node (lf 1941701) (lf 116559910174766) (lf 1941701) (lf 1941701)) (node (lf 9224444023324234301610) (lf 1062972118746890278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92368171745412) (lf 3178845) (lf 9002920916466635718676) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 981870486713761816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 138551351017536) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315731) (lf 1044940129259290680) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 734172510832263184) (lf 1098979471933243440) (lf 14161207443)) (node (lf 35737953558553) (lf 119854821228568) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 9298239993616737894484) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 981891933633462330) (lf 1098976173398655026) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1080949679992864796) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 122608834625548) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 7453313342881852227592) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7453232284685629177876) (lf 1335443)) (node (lf 8486285992611741450374) (lf 7822203192758487072784) (lf 1098993765584699474) (lf 8486285992611741450374)) (node (lf 1695889) (lf 1080959575597514798) (lf 1695889) (lf 1695889)) (node (lf 16980517101) (lf 1062972119015325738) (lf 16980517101) (lf 16980517101))) (node (node (lf 909820593553129611) (lf 3260771) (lf 891803990382477350) (lf 909820593553129611)) (node (lf 102816619585683) (lf 864786790262095896) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 116562057658446) (lf 1761367) (lf 1761367)) (node (lf 134706416615636) (lf 1099000917242314812) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 85771907383428) (lf 107214061027352) (lf 972886377069330480) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 1134999475544096796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 122606687084582) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180221) (lf 1099000919121363032) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638229) (lf 14228676692) (lf 8707746009480191049784) (lf 103914654638229)) (node (lf 581699) (lf 100066833203254) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 134153237331980) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 972852292477452296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 6789203541226405904404) (lf 13221666949)) (node (lf 1342130966965370923) (lf 864770299735310352) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 118211795902611) (lf 981884780768084022) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911023) (lf 129755190755376) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3482023) (lf 801734195516145706) (lf 11745239183)) (node (lf 466965) (lf 927843783054671896) (lf 466965) (lf 466965)) (node (lf 135804116164807) (lf 138552827412566) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 1044957722250641476) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 138546787147800) (lf 1098997064119550000) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 8855256896282189807644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1004410478170505224) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 74770012012552) (lf 1007711) (lf 1007711))) (node (node (lf 1319063) (lf 116561319755860) (lf 972878680756518968) (lf 1319063)) (node (lf 1630279) (lf 1376352) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 909808494965243924) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1098959680723648524) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 8560136008302017871892) (lf 11208417415)) (node (lf 15839232170) (lf 963849493148254224) (lf 15839232170) (lf 15839232170)) (node (lf 51132995625029) (lf 954865383637680186) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177961) (lf 1044940128856637490) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035244966473436872712) (lf 3375485) (lf 909824986230177840) (lf 10035244966473436872712)) (node (lf 101717107957927) (lf 14630469656) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 963883576398102606) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955257345633878072) (lf 1099000917913403462) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 1376419) (lf 846774592655032370) (lf 1269787)) (node (lf 16980091067) (lf 131951865233436) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 122605478772748) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 828737101985349640) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 92368640606224) (lf 9002902928456405270596) (lf 2214830097)) (node (lf 58829979639883) (lf 7084369475098456277038) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1099000914557960212) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 828760191729549324) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1098987168514752524) (lf 1106053)) (node (lf 1324087980348203014) (lf 9297861653864642740240) (lf 1098987168514932806) (lf 1324087980348203014)) (node (lf 43435743043599) (lf 11677925422) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 882798991828877354) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1006739467) (lf 3342685) (lf 9002956945263654748180) (lf 1006739467)) (node (lf 35737416622097) (lf 1134992876326060056) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 9298113881832055013440) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 1099000916973879352) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 1044938474622779440) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 138546787385368) (lf 8120705081) (lf 8120705081)) (node (lf 138003407855819) (lf 9298140915524447191126) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 1044957723190165586) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129505521685) (lf 102265521111098) (lf 7231970454783723536440) (lf 51129505521685)) (node (lf 96718788228421268288241696) (lf 9298239962830412316700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 860261) (lf 122609640030220) (lf 860261) (lf 860261)) (node (lf 3162371) (lf 9002839845076273135624) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3522875) (lf 801722100888240148) (lf 872488965)) (node (lf 128105521160359) (lf 783705508053106704) (lf 1098997064119582808) (lf 128105521160359)) (node (lf 1728595) (lf 1135002771931463726) (lf 1728595) (lf 1728595)) (node (lf 2072813) (lf 101161445556272) (lf 2072813) (lf 2072813))) (node (node (lf 1206973497100812292) (lf 3211625) (lf 9002812839971183280166) (lf 1206973497100812292)) (node (lf 837769598262853778) (lf 95663954444312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 131955220676686) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147507) (lf 909834889686761540) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558702747780) (lf 105564055535640) (lf 1098987168514752560) (lf 116558702747780)) (node (lf 103916399648939) (lf 8043564128240474112028) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 122608834625599) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 129755190755420) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103364630364308) (lf 1335392) (lf 891813887463702584) (lf 103364630364308)) (node (lf 1630403) (lf 12483625018) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1004396185324437524) (lf 7986815079) (lf 7986815079)) (node (lf 3178765) (lf 8707908112678497615880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 8560090972305744085012) (lf 1543577607)) (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 1135007169977778230) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946281) (lf 1004406082942500914) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3228021) (lf 1098971775351783466) (lf 11745222791)) (node (lf 958525) (lf 102262634922008) (lf 958525) (lf 958525)) (node (lf 8191327264458147414166) (lf 138553095848026) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 1098986069003329604) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 48930482233365) (lf 864780749122306076) (lf 1062977062656868400) (lf 48930482233365)) (node (lf 68723839311931) (lf 9297996768450533867548) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313305) (lf 972882532000006152) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138689183988937637950) (lf 972852292208394248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 119857707155546) (lf 1044936275599786040) (lf 1269911)) (node (lf 12027664488512300269574) (lf 963886879764824148) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1004418175557320724) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 97859890708492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3162451) (lf 882786896999645204) (lf 1122313)) (node (lf 26941189316623) (lf 1080943082923098128) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 981886981401952314) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 1098976173398417458) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3539325) (lf 1044932977064558640) (lf 1204243)) (node (lf 135802102669479) (lf 16912449560) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565912) (lf 1135020364117311566) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8389615707) (lf 972888576562495562) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 11678277678) (lf 7969876243231931924530) (lf 6107144219)) (node (lf 139101174472861) (lf 9298086840443081441308) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 6375735308) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 74772965097480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346521) (lf 864770297587499024) (lf 945863680062013508) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 819750797746552878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 860288695038050342) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 1044932977064558604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 118753430536204) (lf 1597573)) (node (lf 96218610196615) (lf 11275468816) (lf 8560262138778398425162) (lf 96218610196615)) (node (lf 16040714443) (lf 954858784957300782) (lf 16040714443) (lf 16040714443)) (node (lf 1639378441399517284) (lf 1004413778987139114) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885804043) (lf 3440993) (lf 9002983966861419020308) (lf 2885804043)) (node (lf 1369129474381430800) (lf 1376280) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 134704738771093) (lf 981890279936835648) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131093) (lf 1004411581171810364) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946361877) (lf 954852740864573456) (lf 909834881834975280) (lf 1946361877)) (node (lf 105565532897448) (lf 783718704608559132) (lf 105565532897448) (lf 105565532897448)) (node (lf 999919527894007962) (lf 1080983764853325914) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68726792364093) (lf 1099000918718709842) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 12886237248) (lf 8560136028093227171896) (lf 51131384569877)) (node (lf 141300197728441) (lf 864786797241565230) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 6376095756) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 8707745983091911983112) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 891794094777827348) (lf 1409392645)) (node (lf 127555698237606) (lf 9297978747454954586128) (lf 9003074085033454960744) (lf 127555698237606)) (node (lf 63227757748243) (lf 864791192066850870) (lf 63227757748243) (lf 63227757748243)) (node (lf 7449731119) (lf 122608834625584) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3195245) (lf 828753597075750950) (lf 1171471)) (node (lf 8929061901273685835922) (lf 837769590141796376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103366625961301253300994070) (lf 14227865684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896951) (lf 1004418178778546244) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 113262784528408) (lf 1098989367538040880) (lf 3691175955)) (node (lf 138001394393259) (lf 9297942725255005323292) (lf 138001394393259) (lf 138001394393259)) (node (lf 105181121531399715726983196) (lf 74773166129160) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153060609606910140) (lf 134155384815708) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 270351) (lf 1597560) (lf 7969903268128231079992) (lf 270351)) (node (lf 1459221260487139394) (lf 105564391342144) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986798631) (lf 860288693830090772) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 828743699054886924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 7231952420594004721684) (lf 2617434119)) (node (lf 15771984011) (lf 131951059927056) (lf 15771984011) (lf 15771984011)) (node (lf 8929188018558074372242) (lf 864793391090106426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186161) (lf 909832140035276850) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1187857) (lf 3309943) (lf 7453313361573549899818) (lf 1187857)) (node (lf 31339772698647) (lf 981890277923356696) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 16107110512) (lf 1777753) (lf 1777753)) (node (lf 70926621024345) (lf 1004413780866187334) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 48932092911641) (lf 981891931620196380) (lf 7231952437086679138354) (lf 48932092911641)) (node (lf 4362575901) (lf 864776896805077020) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450695200) (lf 122604674056200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 666607514862911496) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 13087211616) (lf 9003056044246666379320) (lf 1237135)) (node (lf 127008023109831) (lf 981902377785966678) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 81370236551188) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490077) (lf 108856349163532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188959098322862084) (lf 3342675) (lf 7453376399873705295892) (lf 1188959098322862084)) (node (lf 91277957943850287122169870) (lf 9298239956233342550032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133264076821) (lf 1080966173204283450) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896947) (lf 882810542673657912) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422773267) (lf 3441023) (lf 882806686598234160) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 1135020364117164056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376788) (lf 9298122900026426048596) (lf 14564376788) (lf 14564376788)) (node (lf 16980599027) (lf 1044946177043005514) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 100066497658934) (lf 9002902918560800620594) (lf 10537361547)) (node (lf 532543) (lf 954848890963263516) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 122607492284428) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 7231925392399170682888) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 1080943082922508304) (lf 8707836088069808390212) (lf 6510092321)) (node (lf 13893197963) (lf 837765196256067630) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1004410480183771174) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 891813885987192844) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 134148203970572) (lf 1597575)) (node (lf 100617059360903) (lf 1134999474738790416) (lf 1098989367538188362) (lf 100617059360903)) (node (lf 131405532717255) (lf 8855401021365870575662) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484331) (lf 93464864456746) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3539297) (lf 9003056024455457079316) (lf 13624270987)) (node (lf 3959873587) (lf 11275272216) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109332) (lf 1135012667535917120) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664461525) (lf 1004421476776607804) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491029) (lf 89619862323216) (lf 1044942872669356080) (lf 5704491029)) (node (lf 105565532897448) (lf 954855490448949276) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 131949449314400) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 1062968272133914712) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1080969474624847936) (lf 7748515317645549535288) (lf 85837127663781805736280084)) (node (lf 9445602264933595545760) (lf 95668786888750) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443580645) (lf 127558314950668) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 909801897694150664) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 81370034864148) (lf 4630683653)) (node (lf 127555698237576) (lf 9297996761853464100880) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438002440724053245970) (lf 12214796342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 12818546736) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 3342701) (lf 7969885243834116915238) (lf 5301723147)) (node (lf 417813) (lf 1080963973643681816) (lf 417813) (lf 417813)) (node (lf 135804250415315) (lf 119861129461846) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 107758515617860) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 131952334995480) (lf 1098993765584617520) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 7822239228152575868956) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 1004400582565707784) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 1099005867393450088) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 113262784872526) (lf 7969939296925250109496) (lf 188431)) (node (lf 11953940565910645915652) (lf 13825802318) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1004410478975811604) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 972858889278226444) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 8707691946493453205524) (lf 11208302727)) (node (lf 15906349227) (lf 8855391997673941401616) (lf 15906349227) (lf 15906349227)) (node (lf 51133264076883) (lf 12483231802) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132188991536) (lf 1004421476105519154) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 26939175837705) (lf 3506553) (lf 9002893906963499352106) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 1135012667535654936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 8043735292514105196622) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 122608834805830) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210772) (lf 1134996726765027356) (lf 828760194145517618) (lf 84628054252200188107210772)) (node (lf 12953559227) (lf 116558702215196) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 1062924286098661384) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 8559955857719852957704) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 131954482544752) (lf 9002893916859104002108) (lf 1826959)) (node (lf 1035941177349128326) (lf 138549740404832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 1062954525352886292) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473695) (lf 6174408716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92918464454791) (lf 3277145) (lf 7969903248337021779988) (lf 92918464454791)) (node (lf 131403384971431) (lf 864776894657298456) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 119859653066816) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 945860937456959544) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 105564055560256) (lf 972878680487821360) (lf 10403094675)) (node (lf 1515577) (lf 1135023662652096536) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 1080980466318442580) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 1135007172595253302) (lf 972875382221635634) (lf 14698111123)) (node (lf 1581247) (lf 981870487116922908) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 107764957872140) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 8560090965708674318344) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329809) (lf 6420169578360718196752) (lf 9003056050843736145988) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 7896071250339426730030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1004418176765280294) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 101161244229644) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 1062957271447273484) (lf 90119)) (node (lf 19596607492) (lf 8043483056850111528976) (lf 9002956972751445442630) (lf 19596607492)) (node (lf 15839346884) (lf 117659421818926) (lf 15839346884) (lf 15839346884)) (node (lf 1941613) (lf 1099000915765919782) (lf 1941613) (lf 1941613))) (node (node (lf 92368641532038) (lf 3244381) (lf 7969939277134040809492) (lf 92368641532038)) (node (lf 1071961176664260750) (lf 85768349646872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 927847084408291392) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315699) (lf 1044957721445335096) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 92369916657680) (lf 882808885621522480) (lf 12013756563)) (node (lf 66524816023607) (lf 1135026961187029016) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694811) (lf 1135023662652391508) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 1004421478253002834) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 107214866743354) (lf 8707908135768241799218) (lf 1286173)) (node (lf 35737953509409) (lf 85769960816668) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315726437) (lf 111057050353676) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 7969822176946659196936) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3391803) (lf 747678908178284564) (lf 1597587)) (node (lf 8486322021408760414342) (lf 7895990169053459496976) (lf 9003074072938827055186) (lf 8486322021408760414342)) (node (lf 16174932113) (lf 95665565466670) (lf 16174932113) (lf 16174932113)) (node (lf 1974509) (lf 1099000916034355242) (lf 1974509) (lf 1974509))) (node (node (lf 15944059559947) (lf 3309923) (lf 972868784883105830) (lf 15944059559947)) (node (lf 133603213631667) (lf 11677319192) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 117661569302606) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980628) (lf 891820491177246788) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558702747794) (lf 107214597963800) (lf 108857825738800) (lf 116558702747794)) (node (lf 94905178124558541550665770) (lf 6715398554930970476572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 122607492390962) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 127556167467100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846764701413228692) (lf 14362894422) (lf 9002893914660080746552) (lf 846764701413228692)) (node (lf 614467) (lf 1080963977402253366) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 134148203995148) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227913) (lf 8707836055084459556872) (lf 3227913) (lf 3227913)))) (node (node (node (lf 107762072748165) (lf 3293509) (lf 6936777493816350752788) (lf 107762072748165)) (node (lf 1342130966160039946) (lf 864770301345923088) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 133605361361107) (lf 981884782378696758) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 134153237332016) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3506545) (lf 882798990016774186) (lf 13892722831)) (node (lf 958521) (lf 981886979388424216) (lf 958521) (lf 958521)) (node (lf 118211661586583) (lf 14630518874) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 1062957277017636932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13745439023113) (lf 138551552344088) (lf 127550328897584) (lf 13745439023113)) (node (lf 1548349) (lf 9297978754052024352796) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1004411577682149384) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 801715503818178568) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 117660831187030) (lf 8560262128882793775160) (lf 1319055)) (node (lf 56630687948871) (lf 16107503728) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1004413777510744084) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 91262686642188) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 9002857866071852417044) (lf 13355901063)) (node (lf 1933500) (lf 981863890047156240) (lf 1933500) (lf 1933500)) (node (lf 64327672045651) (lf 963872581281824826) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952557) (lf 1044957721042681906) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956873) (lf 3391869) (lf 945853783786012720) (lf 9731956873)) (node (lf 101717107957911) (lf 786456) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 963883578008715342) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056315) (lf 945866978798223434) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 1376323) (lf 8560136024794692288562) (lf 1946378259)) (node (lf 139100906021021) (lf 10469965852) (lf 139100906021021) (lf 139100906021021)) (node (lf 13060808272824844976194) (lf 91265840758796) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1958111) (lf 882780298319101960) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 783705503086870544) (lf 7969903274725300846660) (lf 4362346525)) (node (lf 50033081278475) (lf 100067235512366) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 1004396186532397094) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 882803388063301644) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 111056849027084) (lf 1138821)) (node (lf 1324114368627269638) (lf 783718703803252752) (lf 9003074066341757288518) (lf 1324114368627269638)) (node (lf 12322920488879339945998) (lf 138550143057966) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408036) (lf 1004410480452206634) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812045835) (lf 3318163) (lf 972858889547218964) (lf 1812045835)) (node (lf 62126769446959) (lf 95668786282520) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319253) (lf 963875879816708160) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389566579) (lf 882810542942093372) (lf 8389566579) (lf 8389566579))) (node (node (lf 1220629) (lf 10939924496) (lf 1062952873400696880) (lf 1220629)) (node (lf 8120639513) (lf 131949449314328) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855771) (lf 1080981565830070358) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 1062964968028889170) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 107214866939962) (lf 7453331383668640809016) (lf 51129505521677)) (node (lf 96718788228421268288176160) (lf 1134992876326813724) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852630117) (lf 118760074313740) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 7748515291257270468616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 828743699055116308) (lf 1409359877)) (node (lf 128104447402121) (lf 100065222246416) (lf 8707908156658962727000) (lf 128104447402121)) (node (lf 50033618231379) (lf 102266795671606) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 107764957872176) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930122) (lf 3309929) (lf 7231952430489609371686) (lf 1206980094371930122)) (node (lf 1089973376620322978) (lf 1080959575597105176) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426781003847) (lf 13825409102) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 909834883244310596) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 107215269134360) (lf 972888576092618800) (lf 1237015)) (node (lf 103916399648923) (lf 783712103512260636) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 122609640030271) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 129749620613212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 103364831715476) (lf 1597536) (lf 8707755016679445807160) (lf 103364831715476)) (node (lf 1663171) (lf 102265856458810) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 122605479002132) (lf 7047274567) (lf 7047274567)) (node (lf 3195149) (lf 9003074032256896827400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 8707664924895688933396) (lf 2617319431)) (node (lf 15772016811) (lf 117657408552976) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 1080963974181027894) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946225) (lf 882810542271004722) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892706439) (lf 3277173) (lf 6789203553321033809962) (lf 13892706439)) (node (lf 958485) (lf 12885426200) (lf 958485) (lf 958485)) (node (lf 9076798002144061571222) (lf 16107044960) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 1099000917779185732) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759285257) (lf 10940022812) (lf 1099005860212703280) (lf 31337759285257)) (node (lf 4094124061) (lf 105563585773596) (lf 4094124061) (lf 4094124061)) (node (lf 53332555800609) (lf 1004421473286946824) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105595) (lf 74772964802568) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 119859854639194) (lf 1062950674377703480) (lf 1269903)) (node (lf 12027736546106338197510) (lf 116559507619924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 972882532805312532) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 101158828245004) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3227987) (lf 8560172037099036901396) (lf 13745036271623)) (node (lf 61026184060967) (lf 79172891050000) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158293) (lf 1080966172667281466) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3359103) (lf 1062947375842476080) (lf 3422724115)) (node (lf 100617327796375) (lf 981897974504865816) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564376788) (lf 8043744303011894837332) (lf 14564376788) (lf 14564376788)) (node (lf 8389615675) (lf 1004421477716131914) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 107214061633582) (lf 8560172053591711318066) (lf 3959644179)) (node (lf 16980091037) (lf 8043735265026314502172) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 14965669900) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 1062924286098276360) (lf 2105473) (lf 2105473))) (node (node (lf 6509830169) (lf 9663873040) (lf 8707809066472044118084) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 9297978763947629002798) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266891) (lf 1004403883113906214) (lf 8255266891) (lf 8255266891)) (node (lf 3326245) (lf 1098976173398310924) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1044953867785797644) (lf 1138823)) (node (lf 127005338443943) (lf 954855489643642896) (lf 8707836091368343273546) (lf 127005338443943)) (node (lf 13893197967) (lf 8855392014166615818286) (lf 13893197967) (lf 13893197967)) (node (lf 1639378441600868452) (lf 1004418177033715754) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 2885902347) (lf 3473761) (lf 1062930883168403476) (lf 2885902347)) (node (lf 1369155862660497424) (lf 116559507521560) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 134704470204565) (lf 9298140903429819285568) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 1004413780195098684) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190542357) (lf 963859940119330832) (lf 945863679390810160) (lf 46731190542357)) (node (lf 105565532897448) (lf 819747501627588636) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126021967331868826) (lf 119854821277786) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658419804) (lf 118753631895640) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 13087801408) (lf 8707709980683172020280) (lf 51131384569869)) (node (lf 141300197728417) (lf 11678318638) (lf 141300197728417) (lf 141300197728417)) (node (lf 958565) (lf 14966030348) (lf 958565) (lf 958565)) (node (lf 3260675) (lf 9002893888271801679880) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3473729) (lf 909808493555744788) (lf 106501)) (node (lf 127554691580040) (lf 102264245534736) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026183699) (lf 113261912113206) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194347) (lf 111063492804656) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3244397) (lf 8707691956389057855526) (lf 3154255887)) (node (lf 466995) (lf 864791188308672536) (lf 466995) (lf 466995)) (node (lf 103367511432038939215151126) (lf 131955623329876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 972885278027612228) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175943) (lf 116561319460888) (lf 972892974139195440) (lf 3691175943)) (node (lf 138001394393243) (lf 6863008536317934354460) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 860268901815189512) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703804) (lf 1062977068226936936) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 221207) (lf 16912769148) (lf 909828285973217336) (lf 221207)) (node (lf 1459212463387459588) (lf 1080969474960392256) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6912794663) (lf 1004406080929234964) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 891794094777597964) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 7453313349478921994260) (lf 4765048839)) (node (lf 102816082649227) (lf 9664659472) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 119859250413626) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577312605488510992432) (lf 1004413779524010034) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9346855575561) (lf 3375481) (lf 7969822195638356869162) (lf 9346855575561)) (node (lf 30239992635415) (lf 105559559241752) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 138554572243056) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621024313) (lf 1004418178912763974) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 48932092846089) (lf 107212853477404) (lf 7305739413381651562546) (lf 48932092846089)) (node (lf 8389140541) (lf 8855301932278463594524) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450662432) (lf 1044940126038065160) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 6567707497755597504520) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 138549404860512) (lf 9003074058645175894072) (lf 1564823)) (node (lf 127008023044231) (lf 119858042699866) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388457) (lf 122605479362580) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 111055640854540) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188963496369373188) (lf 3359063) (lf 891794096254402580) (lf 1188963496369373188)) (node (lf 91277957943850287122137102) (lf 1134986279257047056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610181) (lf 113262583201856) (lf 64327403610181) (lf 64327403610181)) (node (lf 7718199347) (lf 1004410481391730744) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 3473791) (lf 891813885987192880) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 981901273039798296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777878) (lf 981901273442500692) (lf 1777878) (lf 1777878)) (node (lf 16980599019) (lf 1044946171204460618) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 107214598307894) (lf 8560199075189475590194) (lf 12550643867)) (node (lf 516155) (lf 9298113862040845713436) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 105015708942348) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 7305712368694143107080) (lf 8658067521) (lf 8658067521))) (node (node (lf 87046201075363972785569808) (lf 79172890460176) (lf 9002983993249698086980) (lf 87046201075363972785569808)) (node (lf 15772377291) (lf 9297996778346138517550) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 1004411579695415334) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 909828284765110284) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1062977062656868364) (lf 1204363)) (node (lf 127005875364007) (lf 6715398548333900709904) (lf 9003074068540780544074) (lf 127005875364007)) (node (lf 113813078204559) (lf 963865985822670894) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941739) (lf 122606955757610) (lf 1941739) (lf 1941739))) (node (node (lf 11476885643) (lf 3162467) (lf 9003074038853966594068) (lf 11476885643)) (node (lf 3959840787) (lf 138549740404760) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 1080969471739166784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 103360469106748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980732527781374738436) (lf 107212048367632) (lf 1062957271447273520) (lf 83418980732527781374738436)) (node (lf 12886417576) (lf 92369446502428) (lf 12886417576) (lf 12886417576)) (node (lf 68725987057755) (lf 1135039055815114848) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 1062968266563772504) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 105561169879104) (lf 7969876246530466807864) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 1135002774884286510) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638241477) (lf 129755190755340) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 9002920909869565952008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3178821) (lf 1044916484390125588) (lf 565253)) (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 138550679928886) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 6376095792) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3285391) (lf 9002920926362240368678) (lf 5301985295)) (node (lf 958515) (lf 100063611633688) (lf 958515) (lf 958515)) (node (lf 119311441748119) (lf 14362083414) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 122608700588100) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 10939727896) (lf 118753430536240) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 7896026204447548293148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 860288693024784392) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 1099008059235991647) (lf 1056879) (lf 1056879))) (node (node (lf 778263) (lf 1135020366734786638) (lf 945857082992246840) (lf 778263)) (node (lf 15369674949) (lf 14228455508) (lf 15369674949) (lf 15369674949)) (node (lf 15638257831) (lf 891794096455729172) (lf 15638257831) (lf 15638257831)) (node (lf 3195157) (lf 81370034634764) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 9002839851673342902292) (lf 13355786375)) (node (lf 1540266) (lf 954842293893496848) (lf 1540266) (lf 1540266)) (node (lf 48933972369477) (lf 138550948364346) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107241) (lf 105015306584114) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26940249612301) (lf 3539321) (lf 828760191729549360) (lf 26940249612301)) (node (lf 93696104730989123407855654) (lf 13825064984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 954876377143345230) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950812216) (lf 1044957722384859206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252196339615170568) (lf 1135014318951071772) (lf 9002839868166017318962) (lf 84628054252196339615170568)) (node (lf 106115557187741) (lf 117658213859356) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 1098983321566609416) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 8707529810309797806088) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 1135039058432458864) (lf 9002983988851651575868) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 131952670605424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 1062930883168428052) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490079) (lf 127550328537100) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454789) (lf 3359067) (lf 909808494763917332) (lf 92918464454789)) (node (lf 131403384971407) (lf 10469212184) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 12885688384) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 1004418177973239864) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 1335363) (lf 101161244229680) (lf 12013707411)) (node (lf 4362543159) (lf 117654187327512) (lf 4362543159) (lf 4362543159)) (node (lf 67626206978131) (lf 116556286394452) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 1062972121162809418) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 8560262125584258891826) (lf 12550627467)) (node (lf 1564859) (lf 8855419025868775440412) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 107758515421196) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 8707664918298619166728) (lf 8657969249) (lf 8657969249))) (node (node (lf 105563922071696) (lf 6715317483540607893520) (lf 9003074065242245660740) (lf 105563922071696)) (node (lf 1663173) (lf 864786792409727022) (lf 1663173) (lf 1663173)) (node (lf 16846250187) (lf 1004421475300212774) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 1044936275599491084) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p35509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec1a052bf8f0a4afa1cec78707394c9e1d88454a64b16bc02885d300ee4c8e45787a9911e1ea2990c2f9027e021298fc3ad0b7a0f7298ec2010b7e088a943c65b100b4a1c40247a1816e09da33ac5b50cea0b642b382110f4222a21a1c37f06854c6e1bf86fb06854c660bb81aaa62f1dc4349871a85130e0c144531586fa07ec1cc53138b16174a988c285261f19143208582876f0e8c1db530d81220922985c4e109be3342984c41507f94c1e6068c83051a295a982d02f1eca054487e53038ee61c6a980c37f0cf619fc1a252ff80720ef297ec09904914bee351867d09350ef62c883bc908f223c42347c3911e1f0a97cc5a10e5a1a823e2c82f0f894bde2b985750e0d49762b5856d0e0d1ffe2e4925c8feb138c2a947b98f0e1cd235ac1f30efe14fc319837b016e0c84448889711e223143ec880511de1ee446192f504ee038c07286590cb608fc2d8804f012200b42f68587049220043ff888f11a61e6c45187f50016159c10881350d6a07043a681650dce0d0a97ac63306f60a4405b8274a5e70db4978c787073d4bbe3bb838ca5db14fc3bf8554a5d707f41cf52e9875a152c2a483e0a5cf0264123481191c22042972c5970b2647fa971c10b08b10b861bc82e0a5c31e5442052c986ea4b2296fc03307714b76014926105520bda96dc83125b323c4402419b8a7e15540cd92d791264b5647487d08deb1bdc37a8582a5a717ec32442258402089292ec20124b90e861be83a0a5a306e4071450b82da142a967c6fd088e145a966c53f03ea4b242aa92cb9072226644d8898a59307d41c852c78de605c419452c586fe1c0c95fc6370ed94ace2a3837f0e0a1db2958c68902160ac2954c0c5035f07f407541ad835a070c0d7478f8ace1e3c30a52a18b6e015c1e85191813e15e42bb857304b605ec01448b7840e1e9603a879d8fce1e5647187a4804300848e3859f233e16742cd91c923223fea010c0211f0e00c43ce91b50b0a4a842d191c90bd6081c3f48795116e4ac4954860ea5634a842d191c925624afc8e552a1a33e4a840108f87233e00c43ce91b5074e161495952af8df61db23cec79d07464aba961c7850e5d1e763ce92af87fe467a86bd2b50fd11e7686b88470f3a1fb4950d2a11ff54a9e37c872ea1af16141dc48ad8e1e18523fdc795116e18423c8c84b107d008645686070f224ac42e685a7254e00823c7c8b311c2227a010cffb006e00843fd878f0fca4aba010c791236a028c86b85ed0b9a181c95885a7011609241908020a583194c30852bf8e1e471295ec5eb0c211e4695891cb0f22010495dc2cf20b11e463c892b1239615c42b78029059e0afc82c80ff22b54ae638886128f231e4401b8ffa8f231e4495752b78772185442192b591a622da3c8c791115b18ac8e447918b0a1f9c3c888ad00be46ac2d792a90ba14ac62c285a5233e0e8c01f92b125671fb43ce884707714ac62d2919f007e4abe2c28206a323181c01b91cb0b0a15c42b683a30766169c95782cf22b6416416680ff05664644190832d21ae02442f682490ff61e3c41f88b3077a1a5c30a52af8b3a4ab615f91caa5571b140a182f690af215c470883e804315b4010801f0b4a472c15f82b322b54a9e2d191c90bd60e9c2d291cb0b0a15b40458023003e4a9c82c92ab238a1c3c94788b30f1e215c1f784fb09fa115c8de52ab8b4647242f583a70b4a472c2c2848d238a46f438784fd251e217c1f752a98ca643f2953c5a5059e472a952c017001e0202951c85711c21f92950c039253f1664103529d8d8a050c267529b90ae23843d65299832602ca94bc7cd1136237294ac49501114a4e0e381c505121d8417c412d8c7a0a22093c6f90a2d02260968011024d021e044800d010d185e2df822d05d6019411346138c2e156c3095291a5160492947c5eb0c294a362c186490cf61db2945c0fd01f6077a92ac383050d1ce62a5864708411cde39b874f0e711fe610292548f431e843fc4853911e214a944c74d0cb623bc943c8f111814a16470885690971e3c425528390962384455528191c21fea93fc84d10b149de2f6927690e317b412347998f3221c293ec5af079d49ee3c888ac909b1e44426527990b6234c43752779166185293ac7fd100149ce30a885f90ae238445947f38fe6083a141c38305051ff63ce885e8fe71fcc47187fca4e31de436f526f892649b23f8c8e10fe149b61d583c2a4d716c42e95269820212240955267912e499646287b8a4c704f40a08028a4c304fc09d8028873f0df41cf525f816e0a34072525d80d2089a92dc35f03f60e7a92cc82511e223921c7c375071d495e07f82b08d5301f403f80288d471aa42b686a2957f2afc18682ff17512afe5dc830317412ade55f9257061e0c0c55b5257957e30d41808ada957f0c3417f830b157d467692b845d08e2467292bd19f08ca46f292ac0ff0cfe0ac2929c1c5039a06aa928c201003a15dc114524f838e073c0d5524d859a4742924c2e50631454e9249153058e0adc8b4524985864922923c2c3248d492e3ab874f02ee0d028a9d15324930b3415d915ea48f0b348825153a2a60afc8cc524586160c344a0524380c201940ef5241851e0a4c516523f8eaa1d3c0c18516a47b48f427184d91a1148f668b84d71a1548ee1d18479076d48e6018803b006e3d0a91bc1f50719) (ReplayFast.packedGroup 6 0xa4c9c653898c624e229ddc38f272a038a9d8c633051e4ec29dcc0c5276f092c92a53b5a5620d129d9d2b10a2d4ec69cc88ed919219623ebc7d711d94ebe0b886f306554eb612d8262a7574cbc2aa52d1a5a2067a9d4c5bf04494e9e0bc8518a74b18c420753a387e614629d0d0d70c294e7e1fa80a4a73b4b6413a539b87e61cfe0c187050a3119763b084d08caf197439f8656a733079c9cbc781071d4e563dd8838a727031492a53918f060e3a9c7c6290d3a1cba9c6c783071e4e2e9658554a71302e420753878b3a177a9c2c8c30cb54e0e37c8518919320ec4645381a6f6155a9bfc7cd10714df62aa937b9132231a9bcc63d24a94dde3239254a6eb18d413b53738b3e16f42ef53718c0e098a9a1c79910894cde3768508a65f1c74990c8bf11254c469b79309a4ce0392977c011264d4b9e40187e0a5bf1e7c44852dd80b2016c0ef52cd8382229a95fc0e30cb21ef446452b78c7a0a1294cc82d11394a4e4128328a4fb042c34482b2a4bf1c6c2c7871c8d6b0dfc35a523b875e4c2291bc38125b923ee1d192b6850f080414348f987024c8247bc383262123d61009336833707a40cd48b7806222da479d35726851fd63bd87f491e300d494c48ad8b1e22b2477c375259923a637b92be8f430dec3d048e787064cba471c37525dd0ef61d183bc91c30e8c96f48db8be24b9a285c5410a15234e0e49292918b0e9493e489b8b1a081a1c8c375072109d61bd827487e30e9c1f8488f83e2497a2aac53f0aa90f2e1d283ca87a30e941e842e386f20b8a13bc37b04ed09c61bd827087db0e9c1f642df86f20b7a16ec37905b90c9e1bb832684f30dec13c427386f609ca441c375246d0e361ba838c87170dd41c5438986ea0e221dcc3a3077120f601e923a876b0e8c1da443d875210f21e6c3a507990f3e1d283ce87a70e941e94439875210e221dc3a90875103e2a2840e8fb720f43ed483b907a20ea416c83d1059208e41e8822901720f440547bd907a1ef20e0c89b03811f5644d87d490d3226c434482f9136220a3ddc89b0f751f3644d87cc801720bc00547ef905e1fba3dac82f0f691eae41787aa8f37223c3cd488b911e222a3d9c88f0f6521ce4478872918723144614867918a219a403c8c5100d205e46d881690f3236c43c48bf91d2239a440c8e91101209e4748826902b23a440a48a391e2228a3cfc8f10f3d21fe478887e90ef23c443b486391e2218a412c8f11049206e478881a83ef22fc0fb48cf917e233a444c8bf111121f645f887c910f234c443485b91a6216a407c8d3101d1ec646987b0901b238c40647e391c21f8a3c6c8e10f1921b6470886c8e9b23dc3a648d591f61d32454c8f30e99229e47c874c914b23d43a648a391de1d3235dc8d50d75159e45285669143228c2b3489f9142159a3f1c89f0acd1f8645485668fbf229c2b341f78fc607da0e0c7df03811f763ee81c08fb71f840e047d98fb607023cfc7d90381002e3cf800a8f371e6c00547978f2e002a3c9c79300151e363c6800a8fa307a429f8555112623a43e8816b033a239c377871b112223c441282c106510c961bb832486530ddc194432b86ee0caa284c5410a1112de2a184b6896b150c25a44b98a8612e2208c54508210fae1d383ea87df0e9c1f743e9874e0fa221fc3a9087d154e29f85528aa314fc2a8535983ea4d6219fc37f067d0f0e1d583c2824f151c093439d86fa0e72999c20126654ce61019338a6530dfc994536f83e64bb2964c78325914bf62f892fca5c71a2497152c786ee4b1a950c3a525414b3e2a392ce825b0e0c096536d8b3e49ba142c38305090a2e1c1828a8843152c21045138a8e144a1fec3af07f9495e102925685eb0e0417a42f987020be217dc38105f50d161bf8344867b0dfc19e42278402089a111c201044508a61008228855b081415642b1840a0ac222cc3b108b1114e1d884528443080411043df875a0f7a269c54909a513462a484d0899f152426742f387020bca17bc38105ed496e1bf925a856b081415a42af840a0aba159c2050565096e101825a87bb0eb41ee43d9875a0f621edc3ad07b5115e1d884568997152426544cd8a9213321cdc37d07350e661be83988a37151c28d45178a8e145a28ac5470a2914662a3851887c30eb41f0445187621142979c1fb25e54a762a4929ca563081495852ab87024aaa30bc2010c2d4dae2ce86a0a6d305749b3c8950f97236c3e542878442089c2e18286a6cb04040955363807a0eea9b0c5750d41207e46d881ea6bf18f4335535d82ee069a1f0c0690b920f829adc0cd019200a21ddc3a307754d6629f87830aa54d5e9ab846108f611dc8345357a6ae11bc235906aa6af421c24191ea88ab0ec422a535588de47b29a9c0c103bd4d463bd84e30a564d1c9a7c1e9113a06743ebc83d0fad4cee0fa933a867f1bec19f45578a7e155a1e1c04307854d362df85dea69718e431b8582a693225446cc8db11b14d1e29f81e90a56154a9a2c5bf0bb54d0e83991f708c647c29a0d09923f211b4912533f8ea21d6439744558d12115299ec7850c4a1cc222ac10b08a94cee29f87830aa64b2c1c75339875e180c2c1434186fe0d02401c82f10054cde9989332a66b1524279533380ba089a228c5470a921142998c5c70b861db2997c24b067d4cb61488c00a6570ec40808454a653)) (q (ReplayFast.packedGroup 6 0x1a82a2dc04f042145963239164a8b3075417d544da56251341575457833a06dc0ac5455822a078c0ce545385221962a28c2911665513e3e688208f93209c3e4468f8d1e067235bc2bf1ee1038607086b7190551363438516a8970104040544982760bcaa21c40f265f219c44b4a5f86c64c6244fc173024206a235bc7090d6e1a8c44f8a7314be1a5c997835f14de14a48f0532f94764cbc4fb5441853a4b1a9d5c29d06514cbe37786970ee629bc5ebc52903de510244fcbd7113d267e09c93aa913f1adc99794430e121a8c1b4899f113e1c243518cff18e22c2c625869702320a748339169288f03fc156489fa88e14a444f5447913e147c0d5817919f1267e189899f22221a5c5e85445828613424cfc99f17a22ec434b85290dde511498154439a3a1dd4a215445a6424dbaa21cd1d18ea2c3c68181f30dde14a434b944189ca50fe2a9941da6421c6a9d5c54306ee1ae414e8c1385c2208c46a49d3817202dc60946b78d6e295a4e6c77527551ade66a86b7265e27345eb89d2a1c34d6c14449d3a65e27544e98369073e493c0d581ad0ea605cc0ba812300525074870831317b5438663890e1189550761488bdb283a309a4e6c51f139948fe91f84410eb2145a623c3b1075e14524e6c9cd17af0d7c98c49cd86d20e7c92781ad03561d4c090812302f205d44e789cd005250fc623831317ad311e6368c4721c30ab414e90e0a87f0a445eb8c23283b0854144532f86d20e628b2c0d105111ade997836922161adc4cf8c7118960a740d6916502420ab2997c369113f4c640d58179113e4cbc3038266a7671ae4170523f8882145426783f924c503860708cd0992b01040408c558032049261ac697023a4262534c7db10d5267e1488bdb1056309a44fc6ef0dda31b2415c31307421f463a88753287d1ade14892d1184d1a3e3ea882a8c9f14b43e84169849a49520b2c377104a1e7c194812f05360bda070cb670eea07a429693e70fa2224c96a80e1148e059451d4167a4f6227a0b2c1e906ba0e7c1cc874f14360c4c4fb8115033a05940b6834114d24ac491f40e183d24f9c44992d5112a1f2c3ba852d0fa2059c0708c9f18ea0d741cc82fd17be0c4c5879447189d03860b381e90a5a4f9c44992d5288622fc44a87cb0eea1f44148864f283a31545dc8c01049605a464580e1186a046c17e8adb022a06740d081b7288905a634b93710e3d046e109828505061d840b440e1933e1dd429687d118aa07a49f38893117e1a3c96a8113112e499444a881f112214fc1698379192a4cbc981925f1146510430486b70342067c070811b0fc1325637386ed192a060c9d98344a88302a40538379133e14b40f487750a7e4cbc92f88a30c121adc35c87e11926002c09b879f02ca05b464a87052891507629681e927ce224c96a88950f965104148835d0732507417e8b9d06262ac4a238bec8c9f1d0c327932ea893110428b5447822a04c40d0944581ba0562a21c1b901b2067aa1bc7530e9e03441f982890842144c10b8215286d510629687750fa23172a1fc213051205a60ea82f88237046c16482c1036e05a4005804f05b9059e0b38b66a87b110494e543b8b9201a41ef543788820f7a968c35d2839059e3ba852d0fa2059c9688bb9286e0e7aa1cc24b26ef03449bb468f8d1e1ba498153bf86ba442a992c7b510914b46296910b0a5a1c243c587750fa250da0b3c1e90a5a4f9c44992d502261dd43e8852d2216059c523835d1475059e3ba81e90a5a4f9c44992d5112e4994461889125b24b4405380a9286e327c62a899f02ce300405b863325ea03943d086590bda0924027879b1001044e08993be82cf327c0b386470855059e125899f03d24f9c44b88c324ca2244431889d0eea14fc9db8285016a034410980e5190e30d4318841106f2196432d81670c1604c4992543786ba31720b3c0b90c62103c20880e50fb619642f5805102da059c1f7885b0f2550d62e99433a4f62102a18c06d0412173411d542f80824b740145063a3be418c24191d8a85b4c842a953678b8a0f7a9a3c1e909ca045c9b39346a857125c936538d83ea4e32a14c0ff0251509e2b5857b0d4950661289418a84b189c13344b589be04cc2ab84b510f22252a11c7d51071508605c80e2a83f4f2c1dd541da7c6092c1cf81c3038e4f7aa0dc75b276d50661528028a82f05cc0ba86a8a7bb05ac9ee541582e605d401453dd86a64f72978c1fd25e1504e0bc81aa8fbb49943ee541191022192a07c8c10cb150362ab9367a6ce058aa05c7510eb21cd2a04c615280f1ed445e54058d7a1db2a01c635081d5006341876ca7ff07ec9fec789073d4fee31a8274a7f307ec98c53f78ba64fd693d87e6a7e720e49f0c8990aad1ff60bb93e08fbf1ff43ef53f1807202c29f7c05f01014fb6300825aa7d7110428b8759099d4afe05b8633257d4fa612593b7039e4c6a9f3c52d27cb1dd42aa53e384961d3c3a98343039e4eda35ac2910d694f8612593dfa76e1d6c1a153dd8dde0caa9edc5a524d94f661c793d78e3a4f5645f8832a7a702c42e9927b0f5d4f4637c93a382f24e8a9c0d3810cb14f3e303840682c3155c9b38160a79b048c0d4532f8efe4cbc9b753cb8fde21229e4d2d90f6d4f1e1278604a78b0e349bf8160a787498417c53c1817e10429dfc16703394ed69da84d2a77b) (q (ReplayFast.packedGroup 6 0x2b405880d51d76064ca258db89a6f00c401f802b056e0afc6ab8d371a82536c6af4d579bda0e041c1805d2a8a08a473a8d771d1615a42ba94608ebf1d7c6f68d572a8a3a1415b8e649aaf1d7c6cc8f371dea355a793d507040d3bd63af84052aa5355e3af8d991e6e355c01882070ebe1fb442388e1080a3b02710c09307d936663af8d991aae00c42c995551c423bd404995630fca1fb43f492850f664ad41f780b10c2a149c79355638b264a1e01882069c431d7caaa8d990b26355c01895371c42081c04887e50fda1fa494087b3256a091c05686110c2a18cc06e8773250e1e82aaac5ed0bd63884a9b8ef4aa7316bc2e8542b8162501c947536d80ba512a765cd4100a23a9a73cc8010f665402724c2911c8f0a4c5fc4da585220a4c552475f8ebe37b41c08383263a08b46bbd5431aee36d415e8e489aef0b14ab14d37807600c469b4d3f8b3a1244936475f870237b41c1931d045a08bc6d2875f058e34fa6a8c5eb2aa91d7e6d282c700621d7c6d28597070237b41c1931d045a54e473a475f9b4a37b41c083830b7e08a4006936d1aee0e046f68383263a08bc6a6822d1a7e1b4c3ab868d0ebe10146a8872f1ab61c3c66c4d778eca0e046f68383263a08b46d285bf045200349b681d7039208bca8f84d10b3e076c93680eb091a391c1638e2b1aee39e406e8a4e9c8f0b1c7404da5870237b41c185bf04520034765859f1b4a50ac7234da5870237b41c1931d045e076c0e480eb045a16fc114800d1d964db400c95692ace357c7918da502ae03744f7556780320034ab355699d16559e24b8128aacb0dfc1c1955a9d9755646f6838107064c741168e751d961fe415b8e4eaac70adcaa18db0aac30e041be8ab6aabf02440498e0b2a6e3ab2aaec03307764b8403a555b84ce097c2fc825aaab300fc2cc94f5a9ea081aaabc6650bb14bf62f892e725f93996aa18e64aaab192c30855538b1a16647605551903e1f622e7d27b0b9d553e0999483252f4a5c0ae48058522514c40287a097f70a4c1488bfaaa9b014403b554b8af61a82aa4c67d0202123c9935547801a006409455458456533aa9cd539040d550e1bf83810706550615782ad0aea0064114553f86fe0e0476595031c9d54f604880acaa7715cc11455398fda211c470553786fe0e0ca9ac6030146096aa99c6530ba154c60b385d2aa5f4fd42e8552d8be20fb29f0d3e1104134262748d08aa570f4421e95298f32214273ec4df1a2d39e673c84a71cf9549e27084e914c1299653289f709be29ba3cec79d040d54962a280bf0381548e3678aeaaa4321cc3f6551f87020e0ca8ec5c900d208a2a8dc09328e602c2a8cc0932a210f2e2d783caaa2f12ec02f83deaa2b02642f883eeaa27024c05855118fda1ecc0584be597ca0c24552550f8cfa1a7aa86c37f0702542e085868905695426022936c8c1f4ad43075507a9f602b2a82c5872581540e33f82aeaa03024405854ff803e04a2a7ec5ed261953ee3d887e8a9f30114a6d54f78b3a1a92a7ac7ed108e0ee2a79c04129bd53c61c094ef86fa0c62a76c7e724f61fa495a858d0ca618442af85cea9d716bc02883d0a9d316bc98954e789764caaa72c67701f210f2a71c04129c3123ca6fc101025153762d284910785536e2d2942a9bdb0e041be8319156e37b2a6cc49729af011493654d58b4a0f0aa69c59f078553461c0837d0629533e1c08383299b017411054538c66514a25bc4e1096d532e1ab88e2a9930ddc37788a2a98f071c0e781a6a98b0d441ab8c52a987206c41853bb8f0207c414993baa98300fca5fc3b5297b4f2c103444f8aea0f7422754bb84060804142444f889e134aa00c687280152e6359829d06060b7a38ec6ef0e3905a6014935b02d152de34d869d261d52d692a8289049e085c2c15403817e500aa59c7510ec219aaa0ec51f0dda1dd40f493e706b65072a21c1f30172510c2ab54b183f206aaa57c1830e0a145aa1fc775287d52b606080c300514e569ca8390a95705aca54c6ef0651529e1b2931aa94b0d9439a54a38d860beaa50c7750a3e1552a4fc369073d50860f99420896f04cc35884b6a93b207c414549b8a5a2f4aa4cd3210e3d344e27484df1a25525e24384d2a92b149c2928d00a927135427484dd09962b8aa40c30929015246184813105c71acc171548fa91e474c3699234a91f1b3c36c91d6a91b2b9c985d30b197d51e6a3c8aeaa917050c269416183de0582546c51f1519522637689cca90f521466184e915c5521626e84df15d5520e35886dea90304c4a3a417382e6069a084c109020a077aa3fc043010951f622084caa8f7139465c547989c62b82a3bc00f002e0212a3ac77b03de13a40b054738a4e0fbaa38c1ed06ae1ddc185838ca8df0dfc0bb81dea8db05dc1a153b3a79a227c014539f81964e7a09cc139276551ae0d2928aa8d3511c8a95467904e20caa1ad435077109d696d8274a72307d49c8546586de518e3168266a65305dc9945461892e1a92a2fc67f0d49503e0f892f50f024b7e96c88310721178e451940e8bc317842b485e2a4cf499c07146b982721ae40e0882105c10876066821d05111f763ee80e28fa7110426740db8a7e137c09992df0aad03660b5837703ca036c0cc80d901ba1f643e5815881b71f4c3e787cb0f3e036c0ac544da89a05f4156545d8b42) (ReplayFast.packedGroup 6 0xd8c1a3828b0d1a3a1c17e8ae70eee147c4418ac710661bbc45f87188f83151c56b851f15a91e4e7958547017a2a14258c1cb03a606aa1e3d3d50e310a2e79580bd1e7a0f1c2588ddb0f261c3c79d82bf1cce151c5428e8706c60974a2382e51c461d9c0ee8e030516251428f87c1155925162a38aab0f8309ac72047938962376c7958547017a2a146ce8f3d030e55dc2a58b07128a2bd4586851d15fa048415f80371cce5654786843309fa3be43e082b30aea15ec1fe808b002e028c9748e231dbe54041e487928f833cac05e8547150a0d8c1e3cf3d059a3a8a05ed58b1bb64a543848f2b2aee00ec05e818706ce2a0415e8e670cfe56541598f0d01da11a408f87c1110e0f1c541853a878f3cacac58ddb15020af473395951e1a11a433f9295017a0d9c15980ed0e5a3cec2c9803b2aee151c2a5959915e62c1476f84fd08620f1c77c4a838a925612540d58b0962376a05ed58b1bb602f4258c2cf1e7902f6ac58ddb00764a5474382fd1e5655dc699853d0a8e152c346872d1e760af42c98e672b2a3c341d480f108d22a0cacc8edf094e12c478d84911d8a0eec41f88490f8a047c0c6818915022c0c5778b0507921dec372878d11ba02f40e04a81ab16376c15e8e672b2a3c347958a812b1d2a0e2a38a82ab333cacac58ddb057a399caca8f0d0a8e564477c959789fa2b92acac5490a8e559a540cf2b1502562c6ed82bd1cce4a543968f3b0b2600ecabb85490a8e0ebc9718f0d01e210bc21883c72b273b7cac8c5490a8e152c1ec83db0ae6005c1fe43c7875215242a3854b094e0f241e38f1b09e6124476283bb107e1f8c3c685e501160ff2540c54b15021484578558f89fa3be2ac5d2952b1602243ae87552b1e18b4397558f88b61cb424b8f3b1d8a164ca60558d85f60c62ac5c36f25295626022849302514a560e581d3035656243ae87550e663a1cabb81d90a92072c3b1854b252a022478d848f1e1a129c76f83e12b1603fc17d839f0631562e2a58549024a00341ed55899d460b2c6ed5581801e0ff2743d5811e7a0b1c7435587961a1a4c5854a85950a561c581852d160d561e290852716192a0e57b8af90a422a0aac2c4dd2b0713dc78d55819d0e560416182c5056e3a8c6ed8e670cfe03fc1b182b2ab0355dc74381d90a921d8c2a582c5056e376c733929501121fe478d848f05f20f8478684a71dbd4fee05f93fa991f0e846474275817e18d413a557fa70a0e42abec77f26de55ee9bd865a8f271ec43c955798f020e2aabbc54915c54e169c28836aaeb07d43c186ed0a3e0d5ca6593d50e3555be01680dd0f3a01ea985c54909d24c2a6bdcd9d0b16558c6c98d7b2ade5302ab9c2d3063555c602e8084aadf116c22f95691b1955b608084589af735946bd82cf1b5135ee6b2956d1af64be433f82bd1ae955b61658d64aad315242a39568aad719f422855698202114aab3c3b125c5558e2a484f69b0b36141f08d68aaaf017c1ed55558b16530238fc7750e3d554e5bb95458a3e2dba9ecc7770dda4f62a9fc20104691fd629f85290d221fd4546d3490dbd2a165428a8d150d549e24583c2a55f1e14957551f8b1610ac32583b52a3750cc2e8550daa4e2992a30c057041d304e3598c12a4e722a47abc82706513d2e15f82cf1ead3cde2b2843e9e5b11bc33780f1032622b445988bb117221b43e1888b119e10f408f81330b1e11bc33780f103261c3c08f853b0d320b24a3a4f13865a0b941564efb8be202441f78d5710c13bd637c85129da31f941034ecb8aea089a75dc0930159023e1d480f7011e1e32745c32d05650fb604983ec9d0b16bc02883ce87db17ac1f64e6985ca089a732c5b128b5397e2d785d29cab0b941584e458d8a522a71ec0930bd649cc1f64e37806e00c47a54e33a6860eea6dcc03f076d36d63be838d11be1b7a6d8cd5b1b62393c15e8db89b63356c6f68db51b6138a633e86a49b6b0af4a7882b71b69378e07c8de29c23166401f82069bdb1664a604de38cee10fa453d525114d37762d086a69b93356c15d8e4e9b6336c423f8e5e9b3f17b430a48df9076237a6ccc77d072135de2de95169abf1fc41074d5b8536356c2cc85972a7d356e6af8d5b1aee5434a60846d090635ac7894d77aa1a37246b58de308d653026b8c59b2aad35ae1bf83812a05357e6ad8db9059e0a6ca9f4d5b86fe0e04a234d37860e0c445504d2ba56a34aa3fdc5ed115903d66f6954301e91d7e04984fd07dd03d607a875f0b1a34dc3fd94f51c9d355e3f782068ff734dc07a8e290ebe163420283ff040e39a472a87e90ca617ac3fd4d3781ea00dc6b84373a1ae184207acd370ebe16346f6951f06e6081c07a87e91c664ad4a8285ed0bd63844a9b8ed081eb1d7c2d783731a6e163410387e50fda1fa43f392850f664ad493d953306e603d469b875f0b1a35ac1ff8e37096e38f2695c3ef0162149c94744b7a51e17aca8d437386e6367c6f680f51a6e1d7c2c68e45040e1fb43d983ff1df63cb404980ad0162035406e81931ab64db46ee4373880a03d669b875f0b1a37b4a8f83731aae01b410387e50fda1f9c42587a9108e49ec4708d2b1d4e35f476583a50b5e5534aaf83d100ea174c0f581330f1a035c07a80f90fb621ec25b4d579a6e1d7c2c682071a6e1d7c2c687ed108e0ee43f687b31bda35f46a0955f00ba)))) (q (q (ReplayFast.packedGroup 6 0x17bc005480390063afc02285a324d9200eab48f0b0cde12dc2c48ef301260e9c23583bb107e21243da87e30be2200c70f85470c5a09740588cfb06b63a82401d5691e160e9c2a4854b19ba0f9466d44b78a92152c2d885af1c020f8476e40f380a612dcab588031b5e03cc7858ebf16ee2bde22f8af68bdf17bc76e4b77896e014c4018daf01e62ddc75f4cdd88661e342f78edd094e2bde99a8f188bdf01242a4854b07b503ce07985ef08ca117499a8eb88bdf55ac2a48eb508e20f262788f0681e7101c6db80932ad603cc27e8eb50b1600e41dd88490f6a02c40c381970a4e3a643968ad481e736dc049956b01e63ad42c58039077621243da8af7016103ce2038db70396074c2a380f3079206ac749819716dd0f262a3854919de152c66e85a101260e9c39686a7006e15d433f8e511a1203e443a800b00920f249748eaa81e7152c2a38cdd19ee101c2d086071b6e024c34681cb03a614f42c58039077620fc4248845250a21b43da88890ebe34242b285ef087e03cc07b8af716de14e405581ab0e121dd405c81f3068e1c6435388eb0cfe349c0e04af795ee101a6edd37b0cb136de9e78eff0c5a1a8a6d7c5a529ad2bde2a38af719ee14b43168cfa95ef151c295852f0c5a3462401d56b0396074c6eb8dc70352373427e8af71bc2161c2f5875f250a22cc4014af795ee065c6db858d1bb52bde2a38b6f16fa14a43168b82896f014c22d84b71bae371c57b8de11b5e122c5bb8dbc9b5f375c2d0845b1b9a36bc6d9867f0c5a1a826edc03704ba3bec6d64daf9a1221d443787ef10b61d7c2ad8d2b806e081a684c4fd1bc52bde049845b00a6161c2f58af71b9a122c6de8039077620fc4248843250a1ed46954af78bd6014c3af9285116617ac2c38803a58236ba25bc497080e014c22d8497091e125457b84b70122200c78c8f0b1de63afc1d485f10b1600e41dd883f10924a044368ddb1ab2398c07c8677087a002c3f184a7009216a49748edc9007014c22d8497091e125457b84b70122074c3ae88031dd23bbc758858b00720eec41f884910da383c2b28e151a12395a70ac48f1dd20ea424a8eef08b615242a580f9087a002c253804907b63b52707c86d25020ea40488ddb1ab2395c07c8677087a002c3f184a7009216a49748ed4900717c45bb8eb509fa1d7c430885d10061e646f18e511ab2376e190930c9b3b1fbc44d4d598cfe34ce07f82b2896f1d740e98e0f1c2a385c70f858b007213f41dd883f1092210c942886d0f6a4ad46f184b71c123894684c67f01fe0acc97c834295ef125c57b84069703065c0584af780a6097422d8497091e12542a481cb03a6151c0d58b771d723ad47588ebf1d2613f40cb8af716f12dde01b858d077600dc2c694bc8f8f0b943fc405380a63b143e3845b1bd921e633f8e8a817b1b6c46c88a480a71f1c029848b1e1a124478d80bd092e376c0a88d591c063b7c2538f2b0a92072c0e98d9d035221de0c98b5e8f8f014c3e38ec50b4a2e0402987c71d8a169405e93351e3605441e18d588f8f014cab58f0d0f8e119479543cf80ae16dc1e747c7817a15242788cb1196a137c78d479f89fa1c3c66640539e7a014c762879f0f8e342443b83ff1df121de79583ab0a92151c27e8f0d25c62bd443c8e668f8f36742a481cb03a6151c278848509263cac7868ddb0352064c3e38ef9107b13f45b047c78a9213c42498ddb090a3c34795806d006a2a0c2018e231e7617b4796479f8f3e3be402983ff1d891e7e6ce8d5900a63b140e581d30a8e3cac3cf9335090a124c7868ddb035213f40c98b608f2f1e643cb479f817a3c6c684815109fa376c57a8f0c80a73cf4029845b1079014e01f8f3d059e014a29dd3490dc5014eac98ddb1e7a563c337842d16ee16541dd8845111220fc43683b3074602f4699875d0eaa152429e85470a960c3c3498f2b09fa140477c8a831c46560c29d818703c6022424c84d500a610f468880ed0e5e1874ac0812480a704cc358843302ba1f1c43b879f09720254029878cab0702f42a484e92b05564e79e958f0cde2ddc2ca83bb108a233c42487b50d323cac2a3854b09fa149c3878ef91e7617dc1fe8d9d011602c2ac7cf3d0a92151c78683b125c60afc7334b779e7a15242a38b771e1a0ec49718e671a12562c43cc2c11bb51f6643c87d8ab171224ab44d09817a15242a38f1b1a1239f46854d098a92151c2708d0896ef3cf42ca83bb107e21b433784392b164cd45bb558b885a0eccac2d56309314a5642b83bc9d47017c974483d890611ac41e8dda9d0f1f1408f44538bd613f41f4445188a61144008856d24d93906245956a9c67169424894d69c0715242a595569703535c6ed4b778a8e33dc78d84dd19f12bde2a38b7d09ba2e0257ac48d2ad12bce24283c295df1c243504ad58a8e2ddc67d85211a012a0e2a3854b1503028c30183fc928b19fc159483daad23c323e0c84510790a2e2a5828a8f27233c34c428b95e2137457940bd851602f4576428b9e56151c05e8a850396074c0d489451e56151c05e8a850f260da43e087771d0e0a2c1a3868d05fa043c6ce8a810a3e14a44418af7106a123c24b88171e1a3b141688de30b2200e47194a819e56151c4a28607051655dc581852315f2125424784971e363c3420384a72b2525167958547017a2a143c983690f82) (ReplayFast.packedGroup 6 0x34243f687b31a5223c476e40f38a9610ac701858d0ece1d542e6866b080a10046c28edd1d5603cc01a8d0908fe507a04ac2af009b0cb4143404b8b5216c42d7804b1a763a8c78685b10b5e012c69d85a91bee0af4162804d1df235ea025c5b10b5e012c02685cd057a3bea025c04b0b5e16c404a8d7b02ae399a04ac04b0b5e16c404a8151028e548c5bb4147812a19fc16585b10b5e16a46f7876703ba37dc74a82e505620abc00c832d24aa08a204ac5af0b6216a42e68d6519ba02545bb87f905ca3b7a04ac03108a2012c76285590ac21b3c10387eb119e36dc25b404b8b5e16c42e68efb0b5e16c402582cf16ed01362a4854b1cf5012e2d785b10fc21f7c20580331a5a16b42ac85610ac6152429e854b1d1615343ec845b090e0eec25b8d47107e03c4436843d087e13f42808797150601340a58147097221ec3ed804b0f1a02546f3404d8b6216bc3f087d9090e351c25b856108b63a2c2a680f10fbe102c0198559077620fc436843f0a0210f442487ab0f8a34b42d6853d009a047a3ecc5af0b624cd43f0404d80f601dc0f2804d00961f6425c4f0d8b5e16c477fc5cd1df734a46c247df8b9a1f7c2d48def0b5e16c41678b7709221694352867f057a394a3efc7df1ac933e60218cf89a5b15242a58d2d07c2349277cc22b00ba39a276fcdef1bed1efe3ca87be9d8b16bc2d88edf1d8a2dda76fc473096d3b1622d85af0b6255ac6a3845d096d39ee72983e11bd5399e36c8aea9a8f15242a58dfd07c23b5a69dc5490a96351c1f08d3a9bdf15242a583d89af715242a58e7b07c237ba66ecd7b1cce014c2d885af16ee336c02985af0a92152c66e4d858a92152c6c24d7b9cce34a46bd8da89d6308ac9994d7b9aca03fc6b28d2900a635ec6c080450252124c6c986cf14d1399e6948e671aca1684a6c4e8b892a4cd273ec48f2ad1399e6bd8d809c9b0174a3f4e2585ca0aba711c03f077135966948d649c3f00fca7a4e17861638560ae8e0fa6fe0e3268dcd1b17193816a1993129bcf384c1f08de69b6f1c3c34c4d058d2a3412228c5490a9616c42d784509b67013c45b4d6185a2205c4144d1b9a36148468f4d2981e610040798a8304c5345e0c380b09a1703fc0924d09806e226a679d3f7040d114677183e11c0910de0fa878307224b2c9ac428b8f1a10dc3f140f38396074c079828b1bae371c0d484511bca375c6848cf31bca375c6de847d0a8e10b42508cb299e715242a38cf29a1315242a384fd19e737341d892e319cf0afc6d9454d8a92152c2d885af1b560f846e044519bca014c2288dd30d9e1534582cb670a423342206c40d1a1511462c484331b9a19bc5828dc10b5e1142582c5490a960f642d484518bde10142f58de0886715242a3848508a10a2e079843305162c1467387df15ea29a42a38f0709fa332a673c43301e60a2c5828af500a61f7c67385890d9e3c1c33780531a121f842d88cf29a1316bc679c5ef0bd610147904ce78a8e3c9478a84fd198e15242a384dd19792c160298f0519ce1b3c5824ce794d22c163ef8eee94d31524668948519851f7e24993348f2f15242a585b10b5e37ec1f08ed48f2729a4207428baac60a2a2f7c3a70fbe1d7a205c5490a9616c42d78df507c23aaa1e7c3a71a1203e43cb428b886603cc02983cf1d623b3c75c86cf081637d41458eb90a9b15242a38d0b1a2e103626f8b04851716c43678589074e13f475a8803051619b4a98440b9d9e3ae43678d290a92152c1f08eab0a9214f42a3854b195e33446658cc3081a102c2a7854d0a0a140c25684ab25990f3e079843300a6152c2c58ce7079e17bc36886cf1d0633cc2d88d611a9e013c3c94d6180820afc72e959501fe12640944cf380a61f846ff8d2719d7353c02885af0b16152c3c9d51f01aa55722f7c7930bdd1f862a4854b1bfe0f8476c43cf80a60f3c2d885af16ed0f3e0298f250072162c67383bb107e4a1478287e110921eac42583a30bde1b647468ceb100615d467987e3079e381c9858d272a9a3582693c04119f308acab843cf8a8e4a841e784dd07ca331a679c5490a960f647724ceb9e4a15242a384991e2a13f467b84dd19dd339e23e84711e491e4e01c858b0a8e15842d885af16ee339c23e8499077633e467f88450a3e1e4a673c5490a8e152c1d892e319b633761f082bf1ca5336e15f8dea96ef15242a58e0707c23b922f7c0390b160e8c2a385ef1e0a3c9423883bb107e4a143f087e319960a2e2a4854b07ca33ac67384df0515200e2a485472ad91f862a485470aca19b43af956d1e2917be01c858b0eba1d542a3847d077620fc42288cf0bde126467c8cff0a3e148434c8d0716ea19b4338866f0e660d9c6998e588bdf11f42c583a30a92151c1d892e30202116433686990e1e1c4c15f87e31cd6395c72685f104ba3822219c0f30a92151c79a84331e160ec497182bf1cc510ce07985ef1de6024c0298f350fc210cc21695848867014c79a858915ea124c7858f190d9e12dc1d385490a8e152c40184a71dba0f847018e011aaa013c2e988ab115e1e343d484331cfa01da401c54919851f8622d84b70002001401c802d1d7e355457a84931c063c2c78c8edd0cde129ca9545ef806e3cd4ab48f0b0cde014c25b85891de6024c1d385490a8e200c79885eb266a3c6423086cf19e633e421984a70fc2)) (q (ReplayFast.packedGroup 6 0x155a974c0c505054b8e971830d06162c3a971cc9f061e2b62960c693061a466295fc27d0c914abe04983cea4cf070c0e780eaa47707e40d3523780be0f728f2c6471ad145aea8d83b8a13b10646b44f3d801202c279dc1f901d53cde3ad87530e6939a62b6856905ca39a400c82b49e5b162ca1a4f2b874e4bf278dc4e12a9d05a6a5d81689e1b4c3ca5a46b98a861ae2782c1ef2819036e0f780da9dff0a4495f4efb8bf648ea77cc57f246d23ee2c888fa8f4307c43d04db78b1e36da76fc03907711fd63b887f49dbb161ca994ec58a3e5222402c63310092f5e3ba8bd69d4b1e049d84c358a5e30d2327c3510c9d23d6a6788f49d4711dc7134d758b7235d241ec1f310793a862c593629d3b0dfc9574e9980720eea74bc37b2a493a5629094949d2713a4a3d4e8d8526503a3fec3630ff93a2e0f993bc9c4716647114d4b8f120e8209fc13f1a9533be3628cee9cff00c444d4e7d8b4a549a71bc03f1c6d39ee1a994aa9ccf1224a734e6383d24f9a725c3a325fd220e3c188829c6b162c4704871812221c2713c595077504ae945812a9c0301040944dfd8082536a6fdc6c5288937de2ce934c9beb16e42dd876c9be307eca4f47f589c61fd26f7c6b305c137ae2aa932f082137a62208de782f2145a6cec0430101362603383da9b0b07340e281a8889f006409e844e9af717ec1fe4d758be6166c2c14d698b820f726aac06303bd352e10c82f88f430a341c492db0f41351e0fc80c303bd35166a29189059e41326a2c2bf057a427269ed1e5057e45aa69dd401056534b62a580c703bd34960f6815c99df522c0a1848709a133ae0f381f103da278a0a6c4dd02993376443886e994f2a2c08c8b7496a31394295908e95c72b8c08e811515a12b8e53e811916a129a614e82d091df0dac97848418c7e160a41ec291016e499c9b747e18f0623ba3efc0b90c6210423ecc7530eb61cba26dc6312af912de0f4819c860f0c1c1828b0a829b1deca414149913a20ec96441479e0a2a0c71340958a8e331c5b0852d199901360e581d30b9a558c0268e41012a364c7838d29021e06a42e68d291e32064c2a383ff107a3bba04ac04d1c82051c785804d0b4a536407984a70b9a35940268147076602542a48d5502a22b8a0a3c0f3009a17340a484a70a92072c0e9814d16be06a408784971a52051c27e83ff1b11053625385490a8e32f42908cbe8293013472081490396074c2e68d8d1a52064c08781a9029a017402184b702a61f8473f44b78396074c2e6804d1c823634694810f0352064c53f414d9a96054453f41478a92151c253845d19dd0136ab185cd009a34a46c984b70b9a01346b28e7d2ac605342e68d291aca136c0798149028e349c2c5803f077220fc424886d0f561f64aa68d4b1a7a129ca7244db8b1603cc2a4930b29d222bc423803f0776139426d8cbe8fb3117c2388f0a896f17340268d652ac634a40a487f905ca051e6c98a690db235e2026c1472ac621ec0a487d92ac60b140268e82828f1f7c0a684b701e6162c01e83bb108249ec1e28763057a051caca94e929262b9a0a3c1471ae903be07880ef1cb12f5633e84588fbf053425b956301e6162c01e83bb108249ec3ef930b29d12dde02e80808fbf162c01e83bb10921fbc3ef48779c362a0c77747df9a12364a3ecc14d096e558c08785490fb221dc3ef849b1962137c65a48778a92151c1d892e310ee21ee15e8e5c90ef151c2a483b125c615860a885608fbf12dcab18ceb01e51f66ab1814d096e162c01e83bb10921f142a38ae115ca2b9c3ec8ae70a922b8ca428f188fb3043c2a485470a42126c08f867d01da11620a6d5630a923ae43ec87df029a35123f0c22b01091f7e04a87d98b9a34a46c047978cfe1a822b1d55316e1158615e8d3c862f13f479b875e82930524ab18dfe829b0544573948515c505262e681491a5235a20a4ce01021e15240e581d30a8e052465e8cbf0a4206a45af414981e615242a384a71bfa0ec497182bd1bd501363aa81cb00ba08ac1728e69062e15d4157839f05ca1dac0ee804c812b1dac0ee82cf05960b1415e81491c0e3a947468e7300ba08ac1728e690aea02520a4c2bd058a0524a6e8df51cee394411582e50635052615e82c50596158c0a48df51d2639dc728822b0cfe05320a4c0f3057a0b142a481491c96565473f84a715c64c2c66141498b4a010c0a4926c8a03092ca53414981e60af416585490a8e152c24587970cfe05246f88ea11d32017411582e51cd2129c1588573003e0ff474b84fd17a9052633f848b01e605246fe822b029905262a48547094e05240a68e0107fe32f427e8dfa829b1d9c0ee805d0ac105263b381dd04560a246928e010a9214f42a3854b15c6301c6538cbd0292053405f863509fa14043c94797821e15240e581d31cc6396425381a910ee35d22d6c4a709fa32f22b1c2bd058a0b2c3b381dd1d0637fc74e8e5d0456017433f856185ca0884157832d24a912de22d9335096d153674284b990a61fb225bc45b096e55ac25c8f3508f63c6225cc48108ea3c9225bc4b708ea11a478344b79e16118c78c44519b3a22c2079ceff2ac603cc69d858d0a92152c3f08151096e0f842288de8896f03cc69d858d1c6a1146ab78d84881703fc0954147807e16342e68d291a1211e4a0f40f39c06173407980d51b0a) (q (ReplayFast.packedGroup 6 0xf72b2bc29d027159569988228aca73284b068b56aca316e42e1823aac9f33f4a46564dac1a29fab25c4e92c19592624d84a30cfa1a82b23c49902020492a4bd49709ed5916a18849e9d273a4c6685643828650c417d563989d258e2b20c1150fad26061018205133652d44c0563f8622139cb0e563d945e2814b1dc11503c61dc43499296ac7318e431d876109aa139ca4695ed135e32d44d6844326955276a4e8324ac6f49f417b56358c7618bc3b88c128faf1bb4293816d0fad578e349877b2bc5496692c94408d2b04cc35884e7061e1a52b19c7712c65304e62c8cd3187232ac1bb8c12ac67078c27381170d224a5aaf3d5e709a558c60998c7aac5f19f434d84f92bd958b6a428b4481670c24059547b82621acca3d562b8ec204fc95581431ad250c426956298e5a1a9ab13c01b07b958960f3835507191a2e10082328897112c345562383e6155ab10c13114d20a7416e8812ac3f15d42bd8648a5af04541aa81e325ae0e32b0ec11703da0d6429788e325af20d441c87cb0faa4b5a3ebc19d0fae4c5a94bc1310d664a5ab0dc3590dde05ac9ee87190332164ca9e561986ae5742b0bc775022a14b4b0055e7abce1342059c1ef2b7a4d2405956158c465822b09c34f01b102ce274877b0165584622184ceac1f188c397560d8ee207a4aff457d8afa1922b05c3dd1c8958263ad87530d361cbaa27c115053a0574a278deeac0f111c1f98512ac0b080410282f4ac074d2437055ff86b657fab00c1e30aa6225444987cb25aa4b5e96b815cabff14b434995e3abc6154aafec5b90bb51a3e73d835302d61a3aafdcd691c8957e62dc85d8abef0c4c9d848418c86210240bc835102e0b42af9c1432be63912afad0930ca6424270ac1ed1c291a5608c8695252d57ce34482faabe31eb40584e15822a0d5470a55ef842608daaf6c4cf099605041ee55eb87620eb42655431840a0ec4344858290570c4c41593e18426234a059d3e1290250c405955e98b26081aaf3c44309f15796101820125d11b9693184d08dc31b9439e86e08aa31a4c3bd855097a71a543498bd28aa31544af1c8951126236445f86df0e824c5aad3c4d12b4e132aaf0ccd90d2a32ea5a3cb8f290a2d1aaefc51b2bbb073426955db82322c72aecd485187d575e6148c2d290a2fbaaeac6ed02da1c6c3eb819ca78b04cc9e255d3841208d2193c6ef064d50b6a16871caba30c449f355cf87c6146aad7c6932b5d573640f82e0ab8f13dcae384f8ab971dd40b055c9890a134aae3c4411c89571634e87d897af07bc3fa86910e822f5a94bd2970dbd570e67785a6ab830c3ca428a2eab7f2fa414e8bf0834304540d055bd89d24d1e3bd855685bb206c16e4c138a8a1bbc14e813118250b7641282dd04d60c9a0cdc52b03d60c3c3bd819b01ba4d1a0cdc115061e13a43bd819b26d156e60a182fa896f04541ad8e630a5a225444987cb25aa056c0db84b683430d6c0d0471fa85a1c7aa4cc77b0d2614b4731835b29312dce08a811916e530c6274877b03de52142ab8c3118a256e444955bb80da08daadcc8bf0d261bbc38c55b783de155c44992d5022a4da478281b701ba06629a7d34f0aa956d61098234ab671dec5ef55b196e2521459e55af8e321d0436f4ca7822a329aad6c7750a52154aad5ccd509ce32daad4c52d06b24d62ad3c13d08ad56960988160833706dc0cd55a3826237ba9c5c7832716220a9f0c1ef27c156863bf8556ab3f1dfc2a8559d8efe193aacdc2370426524618c823ca7c3524427493e0ab330504114559389d2320a707c1ed022a0d54707815eab1f041c0ef540fa81e08da385c70b1145560e27c844109ed56062db83d28f4b00c473f80510f4955f60a182f896ef010c5bb4d5f9abe1f92ab7c019010155b616983188c1f183c3f454618b6e5182a3cc10728f155760f3835911c5554e4408832aa7b00dc8c3953caa9f00dc0579187a9f6081a7b0cf5f057a3dfa7aed187057a426a7a5cf4b1ec20af47c0416382c63d72a99d2a307dd54c601d8206aa571a4c73193490db93df622094ae82c70af47be415f82c606cc0af5351823a4d42a2bc1e50a5a398c0d08895112603743e592d528ad4b5e0db819c834314b473192d70341549e3ba864eaa4b0f740668282a3cb52ac03491e4aa4716dc02b87f7041d547e64094f598760c14574417b82f61aa2a74d4e9061e0c0c4f454e994660c044fb54e780ca089a9e2c1ed2789536e02d84d2a9b32a5408a8b1aa913522466754bd98123034553948517cd52d60c18344a95701a411254a795d2527e66a84e9199d525640a881ca9271dec3598a8d8d262a342ab4d058d263412070c0e11a45522e03384c307bd51e619782b299fb3a4ca3c4c35970a33f461a8d1ea91330eca42c1ef09d21acc098877b0aae2254a3dc7cb103e2364a3d499f8dde267aa3dcdef02ba0b0436f54458ee21a4c36f543580ba016c17d54338ef607bc274855690a721a446e47f78fee214c950541f83ea4ef2a07c2130631503642583d0a7cf07b49f35369a6d2155a9fbc1b703314f9e27493bca79f07540755359a6b24b2c44153bd8f064fcc44153b183fa0e829bfc6d124614d8e08484588a7714ec2ab533384260be2997c7b31d7502ce35986e2815f02cc00180aea5ff00cc97f531380be4c7a97fc07525c34b8447052fda692) (ReplayFast.packedGroup 6 0x30c4b3e81590ea62d5c6f892e3293e01b494996c50afa4d4e9ac96868afb08ac0fc807f00fa1d849a982fb04be08141b184252c3e15f4699941703514a4e11587531be2527c03f807d00da347464f878326b24d4c12f83472cc530c6b3e875316ae37c40ad967700fa0c64b654b5782b2527c0ad86070ea64a4c5ab92eb276257dc477835d068e0bf46188c12a8330abc156961f018e1f225abc15b0c5a59f40ac92e325265b14a4f806d16ae59bcb29529382b2527c3a9929325d64ec4477834705fa5b0a949c1592cfa2e2c68e949f00da327c3c192e31c1d31c6296942c82b3056c316875318e24ec40ac94192d125b44b4387790ea64ec4b3e806d0ec252049ac969f25260bdaac7cd2d2ce505660ac9419861e1d4c63893b12d1131c6b3e807f00fa01b43a982fd045605646f8831918e25b44ac7836f04be494c9a9c20303f21da43b082fb26a605dca0c8d2d0af9563e3a98df12d0e1de43a98df10ec24d6417d92938536563c1a3836303de0584ae895bd036e321462988910dde4a4aac7c1f904be4c649a95359825e0582638c2fd02b21d4c6f8968882b3056cb3e806d0ea6056463892eb2bee23bc1ae834726b22d8c6048cd32c9a30e462c9475822a1bbcb1042dd8dde0b7446b535989d2520461f960d167131c6b68862d0ef25a6c707966c82b34d6497595f706ba23bca3a8b63189631c469081e3022a04c414e81591cf551d60f78c3d19b231745b3829d0a5a5a4a9acd6612cea5b3cb6a47c98ed21d9c081958e82b759f403f875302b64bac6f881fd276257dc1ae823104c64d4cb5981d5003e5ac415687c90ea64bac1ae88ef1be24d645448b0f16222b2c58487710c9d4d663a992eb06ba23bc6f88b13248a3514212961f2ce21a82922c65315ce2bb4a4c8a7e96272c2c5458b132b3a2b323e4c1fd0ea64bac1ae826326a604bc9d882fd068e23bc6f8806d0f92527cb61947518272e1468f963b18911f263a992eb06ba098c0fe9353025e08fc9d882fd11de37c4036862f0f921de4a3a84251825465e0f196408f93465c5c38c711a42078c08a93dd02b31f240ac51978efe336462e864f16cd056e0ad8ae92cfa4d640fc9197084a5b8a8cbd67d02b64b8c036812f2d4633520add35903f25a2cb3e9197248a505cb6b9699156e050c036948d061e056ab6bc7691a5a5b8a0add6610efe07bc2ab88950f9604bc0ad810f1b09465eb4c84252cfa4d640fc96e32cfa465c03696d6a32f10949ac81f92cfa01fc03696612d9e1dfc0b0812f232d5b8e03f919784c6099c8cb9352adc3094405253538ed21d9cb5996d926a505ee0bf817aadbf098c2fe9672a32f15f4b45876104c617f4128832d2ce608ac18c926105f546568cb865323295a763c0838ca6b359f4036969d26b24b8cb6d94a715d23204b62966faba259bab6dc34704cd4d66b4c9359061e5a729acd6992cfa5a749ac826706ca5b6ab37ce0f2cdd5b7617b822b05f55b6e03687690ece039c07496d703be098cb6cc09f2d654d66b4e96d12d0e099c1a3966d051e4d64607852d16515b5e09796a3a8ea5a1ab4ed67d00da5984b4e96752d464b8c64f949f0f06383ab51d67d2d3a598403696cf2daa5a8c64156d58efe383c64156d389f20082b68d68709d25a62b39d6730c92170c11a56cfad3a5984b3c9592ad9b13a44d656cbacaa08d2b4bc77d071959f6b4b86610be659f2b18c77f2b425a6444e811510764da4b129630ad930b9411b56c7851e30a2b32c67f05612d5eb328b56ad8b1dec3be8c98ad8734745878b8b2c2e348ab60c2bf209d5afe061806aa2ff57d415e917ead470c34b5156bd80a222dab5dc0652ca942f6028804f21795ae60fa81e903de29f2b5bc4252ce545b68fb82bf22d95ad655b8020ad631da43b39290a5af5a3ca4692d72d365ac4296941f19092d5e650835b16ad4b5eb4d96b125ad45fe8bf865323015ace2fe825aad635a6cb32835b19095936668869319a54b5ea46968f25ae593408a96a4ad5f492411b56ad9bf65232b55c59d2bf15aa62cf95f8ad4f003c9d6568fa91a5a3c63f56a58efe58029e7c1c5279d5a8e185969dad3a2c3ab38c5692ce15a86a0f965ea5af335c64092d715d15a7e619828f17cd59d6b3a8b58ad3b2b6c1478ab0ad375a0c5a75699959e0a3c55356978852098c2fe967d884a59f2a46d48729191b96af586e4a48b49144d0830f125d4b5e3bb92d6ad2b0d241aa83571699579e3b084d32bce0ec49a55693822a1a3ab26caeb2c9a2bb2b48c26304ce0d8c12d4b5595ae078c5aa568f95ce33445b18cbf0efa5a360998e14ac8b19fcb22549789f213dc3b095e7292e134c24285a726955a2e1018262acfb1924b39967cad1359e46415687acbe31fab29d6531931597eb2f8ccead0b1df43c08cd4ad072d941478b28ad031374603567f8682096ab3ec5c3046d59ee606828f19a959e61478c0cacef166cafc567596660a3c5c5566facde2e12b39c7690eb61d9c3a98df52bf259c62b58648acdf0a3c597566d969e3214b068c7e98db05b40b58c6cacd70d545b452c186ae4b02b34c1e706aa5894a1181988afb15dc2be5665acca0a3cb33c35506ae2cd2b32c35506ae2e32b2ac7690eb61d9c3a99654acc73474a0f8c9eacc3347464d828f184d597e1478c08acbb3bec203565b820e0cbc156565980c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d26b0b852114d51a3eb008a710d1e28e231fca3b14ee18fcb4942dd89c25a320bac0c70c5e05d41a3819b06ba0dac16e874914662af41bc86b306062ccc5448acb16220a74377877114012cce3bc95812b3928ce5198b33168a314451e8c4896670a445938bef17d228f618784e92c2d28ce317837906121acc5198a3d171a2d2c3b8829d0dde568c40e881f104e22940dd8328947b0c243a2948518dd1d1608a813106121d12519c309052228cca428b2e94670a441848a33290a0454349830917e256fc53494952b4528ce098830917ee04543a2c29d02d6584cad1874514573d5c40e474995b21d24a448c4e8e9307ac3a48291171631d46918115053a27d661a868e8e9304c41808bf5166630b414e81151cf6584c41487492b990b7631794e914660b744fa89e913c627ac4fc877906f21acc14e86ef140339ec4148827103e22a40df8dee85bb28cca7482dd13fe58f451842dd946653a416e84e914e228e45048bfd14550b760988a330d6653a451e89fd141a2804a22829d05b928f6b1d81e30262513c51e4a3395b228cc5058a3b14ee078c08a829d0c7e1a3a52ec0c713dd05d606382672cc658c417e95e9184a05d4ace8a5d18270a446044a5da93e18b46094175984a598c52e95e90ea60e7c0f0825f047e099c30394752b762a24a4c8174ab77181c1488a7b293218b455954758ef658c417e875b0c5e13a4ade889125b2575c14880b72c5a09e408a82092b763c12612c0c714a6099cb31963105fa57a4063862d28ea3092b33cc9114ad297652e9663acee099a56ecab3051a2b7260dc28d1852306c9ac8bfa91631f144584b578efa2d5ab30c0b9016e3042b2acda514dd594e372948cac9b0d6c3eb5645838a0e7ab04c23d05d608da644d5c52c124d2a60bd61f2ce21a925fdc6930ee207c418694cb11be520a52ec3192c6129065fd8c89051a305a512ca4114ba0a3c5125641861a59025a9c51f16a54ef60f9828d277a532c1a48bf6ac8307cc1469667277957fe0fa8556a7e707d49f981f5277a532c1a48a3cabaf521427481f30ef62c9caff95df2bad58f60f784e90ef657fca428a34ac6308f411a805d2ca958ae45f8716ac4318b439a49a1851a507c1a48bf4923f268448f55e999222ffa5accb59051a2ccaaefc36b0c5a1ee2651cc2d051a328a724ce492b2556061488a7b1546193c559548985222fb2521c4d5253a290aa3ac4e913dd14ee3bd86b109ba14ea64cc30f159d27b664c8a47061e27b264cc30b061a27da587cc99161d50661468aa6a65b015cac052d78b72175c31b863b2c5549461ab83551419391e14681f12d2e29ec1ac8ab293432684146896e925f24bc14689249237246c147890c9827304c1488b2f17d258ec6144d1d984e0a4468e4c9199aa0a446064c25a5ae563a60ecaa718170a345674bff818e295a5fec69328e9066e5fe8bff0522066a5ffcbfd1c8e302a5fec0c7161f28fc5878a5494cb197cb3b4a43aa1a2994ace84dd13e1289e5fe8a43144d298e5ff8a6297fb2ff4148828d19212ffe612829317fd2ff65fe82931839298ea448a6c9487290c1478a62a4832b5c1468aac9c930a346064da5984e0a3464d4c9f95b60a345584c999c924942612cc99051a3092587c28f144529ce5398b0f193e0a346154b0fa4824cb2539d41914e52af655e829115412b665878ab1052227da3cec79d00ed279e56c8da513da0a3c4f34bff85222ffa56ccad913ea0a34557559d955a2c2414889f2ab1f27bc5748291154d52f6a5e828d2ccd52f61aa8a08a91328ac1478a44a83349045234e9399fa3a4c2738cb4983f137c60f535989d2138460d529382021262070c0e10c4e506411e8267068e506406382fd26b20d7413196b301364a4a9acd48d26b25a3c0f593bd19062d3ca16c77b2b6d506633180e0a6b3523452b8a05149e294c51f81330ef60c3c70a535398120a3452952d7a6a62962928cc0b03370a3464040e1818e10ac20d819b068e038420296a925265234b4d96872832078ca0f9631190131163b4876704c608f411b831905d631140ef40e183360d1c063948d24a259dc316823d05fa4b5c1c280e0a5270d743b4876704c608f411b96d907260c4cb5d81dea4a3031c2158415080d066e0cd840504cd30d668e8d230a5a2e2a31fca6f14ee14b4505419ba6b21d4c1cd831305fa0e7c0e1948d09ee031c215863f0c861d6c133825f2cee18b43158203046e4944b2a94bd1082003400b801925265acc09283410f2e59149a98291196e30d466a819b16c94d669ac9419a5c60c3cb44535984ce18b496b40e187260c4ca5e929301c20a449a9d63d14ad0386a4480e0a52729641488cd6a48b299c68a82911841465e3ad87612bbd3be6a0f8ace988b0cccb6c4b43968631348cb8c44986300dc7de4b578ee232720adc0372bd1031e214815b018e1d4c6f88b1282b7031c3a9815b2bee2c4eb4c8ae882b7031c0ad8ae88afb0bf49d88ab682b759f406384252c3e056cb3b807f0ea65a6497581fd11de0d7497c94191626039c92296b11a8905d63168b1082b30d3c62940c7acfa056cb3b85f300da1d4c0ac949f16ae37c49718c310afa54fc94996c526a607e403f807d0ed21d9c3b082f72ce6031c696946f0f9205d477c82b2a52707e4a4f806d0ed234744ee8c9f282e1e0c9ac958e8afb) (ReplayFast.packedGroup 6 0x1f36374815d02ea1894b45863b0c6e031c3b0891f2caa193cb5387cd05fa2adc09f8d690102038496b87d78286525c6fd47cd9c92268464146e9818e27bc0638a05018e05d40ae862513da193c52b81ff0dd21bac51f874582ea58e40ae86252d1618ec31c875b0ea61d843be8e151c1e04bc03680e10e5e58bcaf383ad26951bae0ba80c70bae098cb59809b254a3112374c1750c4a3cda327c17502ba18943a9875b2949146e3108266896f237c370440f91be5112168ca7d051a29ea0d0cac1051a2a8a0cec081046d066e5a7828d1651059e101825e82cb328c53b415d82ea18ec06387530336059c0ae8b0b13e62a1c5788b0d2b0e2ab4b3081e50a8a0dec0b2835d07360bf40ce4165961a2a1c1ad875b0ea618bc3b08ac902d61bbc0d08abb06260e840b281c3038a239417b931724fa145c54241a18dde1dc4359829d1152209c73d419d86f615141ad87710eb61d4c317839b073e0c4c0e181c515761acc0ce8aff03424ac41a08ac902d61bbc14e9272834318bc3b084cf09a613541e286df10a64f020cecabb0eb618bc0ce8341133e2b220cecabb0eb618bc14d92b102721ae4410816d10d22c0cae7840e82bb059c5b1816719a20c3c0ba819b02ce06740ae863b2cc233443b881eb0ea618bc3b081a1022a1a4c1ad8f1b096e0c4c1cd83a106ba071417b829b24fa0b4440c881310d220942088e7b078a391463344b782ea066c0b3819d02ba334425b835d2c6912de0ba819b02ce06740ae863b2cc233443b881eb034204543498f1b06b61d4c3ad8761073e070c0e284b70682193c5a18c430dd2110428d953504bd1ba604486a320cd193e0f5811506b61f5c3b886931e3658ecb19874509aa318c63387d318d512de317876105364ac41688819102621a440d84112b460f142698c4283431dc40f587530eb60454349835b1e361f5c6728ce903423104189839b07424aac1ae81c324fa145a0d0c1eb022a0d6c3eb8ce90ee21a4c78d8ce50ea61d84b1d96330e8a135466f8c610fa60d74b22415d8c7634845c48ced061e15140d08115061e07ac3ad87530ec23134098961318e60d741cf81c3038a0d0414d92b11bde20843e6815d09aa13842678d10834333b42a28b890ea604543b08313027e0e6c1d0835d038a31cc17b961324fa04ccafd8d10833b059c0638a5282cf066c0ba819d14ba2bb40d0863b0c9629fc3ba81f30ea61d6c31787610a5a398c44888630d265264327941d0c0e12dc05c8deb081e0f8c0b382fd06060e6c1d0835d038607145638ab505ee49f428d4167874a14b41ad8e63112622fc98b86eb0dd21d04a4c87752a5616bc2c381672a7112de562835d04cd06863ba81751516193c566835d284906760cd89f5033a0684274877b03de1d4c0ba863b0eb618bc3b095bd112a224444988d925b2218c45f89d3061e1a4ca429483096e02e4a21841107c60f144f1831307360e841a3835d03860714af182f70a3e49f428c8e4516f1278e31781ef2b7a22444318411078a13a43bd889511b20c3c3499483167e280c1a395e317ae147c59e89e31681280e3ad87530ec20e7c0e181c509a64ac41a08b3706a2578c28f8519168112de34994830ea618bc3b08b2b16762dac05b83132afa0e6c104834704f256bc11f937083430674274877b13ea07bc3a9819b02ea18ec3ad862f0ec256f40d0889116da2094a21830f07c62d1c189839b07420d1c1ae81c3038a2d3417b829b24fa4b1c28d8b8283430674274877b13ea1d4c0cd830f2b6e0d1c1cd83132bb106764fa819b19b22d9c08a835b0a5a1dd40f787530ec206843278e6328ae037444982fd096e4b541cd83a109aa137c272819d06ba07146348c650fa631b24fac0c717fe296450289d3861e592a3a4d27d1c89066e063874913a6490406381750c761d244e98da5033631fc0f59661051a52f460d9471165e304441c963f022a21a460a87d71842278e220862f0822103c1e283e3232d274e06381750c761d2431789d313c62b744fa8ace9403015c10849f5861a0a347238a7b1072226473149e38c5e031c0ba863b0e92274c2749641061e59b24e9d6b9193e2d6465189d3022a0d6c3ba852d13c6321c0d08deb28ae03741e28ab7096e135426f8dfb1925278e1ad81150616515a3a4c9ed0e92291453789f316ae29c45048ceb24a25a5c34982dd022a58fc41c8831106629843eb8a5b0faa209445f8a670882586ca578a388e9327b4b5c89ef0e92280c524964b148d1d269288783071a20e444c95d11416398c53b419b993a0a3461441758ea605d46f8819a8d1f5abc11e463f86de1d6c3a9962082eb031c3ad87530ec205d40cd831307360e841a3835d06d607840e181c505ee0a6c93e863f0d1e2b64ace877b2b022a24565864f16211a3e347874913c60a445c68b4b170a1a4c37784e9287e147c28b8b7e93c72cbc59a830f09d2578c28f851716591d26a288b8a8d1f1a3c4f181150e92347c3eb851724891d26187877b0e91278e148830f022a278c6148bf10d26358473d49e3861e1de43a4c4e92b6d1a3e68e81150d1e31d44fa8d228d1f0a443bf8bf50c9e30b231fca430c7e2b644f189eb13f2567434986ef0a5a50fa31fc7490c7e1a3c53a8a3d14d91d265058a0d14120c3caf1851f0a2e281a347c63f0ef20c3c08a868f0a2e1d2453887d714cd)) (q (ReplayFast.packedGroup 6 0x1a5c71e5283909e212c42d883f07d6000c1dc51978a8a15048cb52739b16358c6c18e671b21491623b847d1e2d48fe2a0853f247d490e23583bb268649062a085430cde10e266ec5410a8619bc233924119ba10e2920c5410a7e1c3c2338530a3f715042a1846b0cde47ec1de523f8e1e14c28fdd343087147962a285410bd60fa21e5c5450a860f2a8cbc09307d542260c98feb19ba14ca824c1930a653fae2a0854301e210ea7bcc3eb1eaf4a144424edf820200a2751c84b29d509262a2853f195505be02883cc812f4a0404b824902de1e32741c78707350fbe2f583ee9d0300b403a4e498a5a0d647454e4783ea4e2a6edc0691bb5385692182289c1f0b3c15f90489bd70afc7f54ddb8b920f726d2c6c109a135862b9856b0bbd3476a0082ae9a2b578434b8693197133f600b80c9044e04b2676c6850d021db2674c6bd0eda1a142694ca3a50654e2088c11100e5328698f85bd2cb201a40964c9f8b7e089a649c67b0cf21db2643c22d269931d637e960698e70484091935a98df02fc9ba4c6d9d063a040ef4c6b8b361762634c6310cb1318e0f88c6298cb3aec94d83ec98c74e540724c6185262682628c77f2c451b6e3bc9623112a225c46c88c30db61d1c32d4c4f86224b22626c1f903512ede956915a80f7131c03383de80f301ec000807897370c2c7074a4180320f72507ca0f173628641468bb6944b29045124c4b8b8a1db2622cdf50bb1309660e85e097a72f4c6224b95a98a3092509c6310c66300a507ca1305260a3c5074a13972a0a445094c49a97600a49ad805d051131165e8869717c5310e0f88a8c98830ebc1d58406986b15a49364bd589462f5424d4c2d83e20e3a614d4fb2a013096642834918bd30862ce85d90aea53da60ec233183716fc2ec4c158aea1762608c5792c4d2ffe2ba965895b32b6488d914b090640f25fec47f222d2fde88d913908da40f20d9c36f0c5a1cda0d8c36925d5066e0d981b10335057641a8831103e20940ae82e097e31d6c3a7866a97d317542eb86f497af013402948ed8f0223b41c54b99845a1782590c5eb2a092c5658a8b21051e2c6259bc3ad166d2e365d68b1b06962eca5c5cb1917760d4c5d54b858efe1dd46504b799a2a347c2938b8496db334c63f835916c52dae2c88ede957717f455d4a038c0e280a5acc6bd2c212d5e18495a296ab1b14af94b518c6a4f02227c6bd089d2d360198ea296971be49d34b478d8a55f25a2c5c929550d9e1b3932885170ea414547938a8a1e4a5a1cc47247d2d0602f94da945728acad045c38b86479259fcccf199214845b24b3d80be016c59dc4d309ed2cde2e0858296671dec2a94b2f8da21b4c36c914e965b004400c80849657590c94e4b118026006c0424b0d91e64d5c23c845f21192c0e3ad876109a62bc60e6851695bb0eec2988843910e210a56ccad9208611f48194ad9890211fc8904ad1948e43f2566c7791e352b2e3bf8ddb2b3d2b2606280ea958f170c1114ac58be24b9c46d4ac18efe4df432c4abd97662f241888a9494d729ac5da4a9395362a4c1478a8e95172a2c4d04abb8b864afa55ac5c108321922546d397151723244544099813254b2231c46308ea4892543c47b08e611848444a858b2e454253ec58d246929d62c685930b3247ea536c66f0ce23de2535cbd9051e2e62533ce4509ed29765cb8bb3051e2f1a52dcacf09ca31e2524cbc9178a13745e04a4797922f142748a94948b2f245df84e31789107620e92d29487117c23b8fa2947b00ec7ac4a338bda0244a0480ac9407164497247458e8a280a515c77f2af528363c093852731282627c95c909ed281e184929694075ae45aa463783ea07b45734307860e18dc1888aba93eb4224235906c93c733f47498ae693431e041c8499faab24462497c4d12919247e35982de91531e0432c4853a6f6195a368d0fd22821b448a2482d840208e2413c77f2701208e08b8b50903313a463f47d783ea1e0c2ab92cb27211f3612682628e8b5ae40f681e7150d1bae27c844509ed1ba6085849e8687092c0bb83630685193e125836504c118fe731929927b918de1838c4a8a371354b2944118b421e5a0dbcf8d01ba400a0d0c77b151905363bd84dd25fa05320cdca2b1bdd05d61bb86b306060a7446a8823105a05966f7815d836e0ca2063c69109c614a4a1f402382ea189c011863f00461d4c6f8819b183a008c3a98df102ba31fc06384e902ba066c0f581752d161d4c0118df10c7618bcade889511222364431830f290a3214349814d0dc2173463b80b908220f144cb8c330fae31ea0aec19b051a3024063819b02ba0682063c19b03d6008c3a98df1018e59540b28e490eea155c44e883b28e2320a0cdc0c713de031c3a980231be228fc0638a570336294a25bc693096e51c20cdc0c70ea6008c6f889ed02ba066a168d321262d06860f595bd113a20ec27483112779066e3be84e927e50576011836304cd008e0ba815d0c4a008c070c36b04cd008e374815d02ea1894b4586390c6e031c0ff8023193e0b44497864f0342146c0b58583069e506456b93512c2a2b42011c7cd061e1ba40cd817502ba189437487cd018e07fc327851b00460d1cb1c8745285a31fa011c17502ba1894b45863b0c7218dc063875b0ec24cf413296b300464a942c1962f01c1146e0ba86eb0a35) (q (ReplayFast.packedGroup 6 0x50b62d0950ea097425415f904aa83318ac30f8582837f14a40df4a8996e6047454454098be617e49c954058ad6552a12cc2590c824e4a9bfc3692629418e9bf922e973b418c5ce906108ee419a5cec47908f6477250dcb9d0522286a9fec6c5063541b6839847320d94fd69fa909308ee427a9fac479090648c29f9c3b50b62546a9e0d2b50c253a6e2bd8e9aa73b071c1445347807a0ee28eac5950b1647529a1c58b0b6245aa997c63d00454c765a287ff26ee4aac1f052fba4fa4aaa94fc0c5051146f60f485210aa9468e0f99346a08f188c79ac78526bd3cc636295b89e4743c415e90429e3b381471a4e799cf253f2775c2530e060d1274dc24f11ed10d602883a910961e3421a94ea9cb7104c6ed4e398aea15b42ec4e19844e4c7403092549b1f010402e822f010921d620983dc80170ea402884a7001621d421e4d6b857e0b3416790469a9b353415e82cb22d1353683382bb20a12e06109828896af04c4aa88b568e931d2495543a3a452194c915429fa5f61a82105cd8f1c72082c78e8037170203d41bf838302b61f943f692810f6621c470c95352a263baa105c20b02ea35ac74d80f506fe07240e8837d07461cb41b88d8f006e0a7c0278d4d1bfa06a25c0cd6b1d360dfc1be818706e22e043168f1c9703363c2c9837d06fe35ac74d818706e22e043848dcf8c2a367e9a188bc90e309ac4384b8186fe0e0c2f685eb1c3254d477545ab81262e0214fc0f504ba38642d58e388417363c1058f1d053e097470c83a30e5a00fc1bf837d06e2061c614929e853f0a7c8d18e5a9ad70a7c15d8e5a87473cc479142a188fa3a6214fc37f070235ac79182cf288e373a105c37f07023cc4791820b2a06396a105cf351c3217b42c883a301ea363c01c8091053e061ca80820b0f590a7e79a8e191b1e0aec74d8091007217b42c883a301ea367c105d28129fa21c4150829f0fc6082c3c64d9f86fe0df44598d9f0e120dc28d1c2bb1d353cd61c1837f2a6a181c1d984069e630dfc1c082cf057e373ca238e5a9e332f5c6494f0b8a925012779c5750ada177a76fd40105692b6622d808915b11aee3cd86ba9d8f05ac1924ec183f64f0275fc1430d8a4aac17d8ead84260c7a0bec17d08921452753d28b02513a3e1178a65051139d60208ede9c9f0de409887da9c9b0c7c17c4e2f8e820ca2707c7890735382e37d87b89baf0dac7414dc99bb637ea429c85326dd04d61a88134836b06d49ce88c09afb0a443198d5b8efe55ec62840aba64a02aa6a0c5790ae217625f9ce0f22e60af48394beb8b3216348d14b93a33e46f4236905895ef15e42b885da8ed315cc2b585d8848b37ec5a28b46841b4d2c33541759c5e03d43b48b931a82013c6ad8e4f02ea3b1c6be8e0b0bda2bdc2c98031040e1f9494087f1048a0a7410647699ab6393c7178d7d15ee05d4763837f0ed21d5c1c083831d8219ac3298bf3053a2faa5c9ce2f1afa2bdc1bf83831bae08c46e48b929baf356c72782b71ce937266be8d5b1c9e38bc57b838107060a745c84d9781ba02b26bece2f1afa365c06e8d411b920e0c1bf95351d5a05d476385eb01ea056c1b987e50ca61fc49428ec128c20fb47538409262537261c1837f2a6a3ab40ba8ec71afa17ac7178d9705220dce2c9837302b5365e6be838306fe54d475681751d8e357e0ad80371aaf4cbc3f64d17803e003c09241759b9238bc7478d1704ba03d46be955f006e05d402b8ea71aa316f46b84d179d1e3b046be80371a121fb43d9862d1afa557c1bf837d1a2e0dc20bace0b01ea2bdc0ba4b0988264c4a57bc0f504d6382a472d28b1c0122c625392a0902715242a593d68fe718446ab88bc8c5f18bc75f87f307fe3bca3f9c62f1d7e1fcc2c984051e611fce6cb862f1d7e00dc10387ed0fd21ecc95a80930a9602b406a840508563544798471f845e3932317cd97006e166410387ed108e0eec22d862f1e6a55ac57b8f0a8c5f11dc241846b1e32375cac58f0a8b5709ac0cd42478ece1d54202866a837f1dd438f41bb8cde10fa0cdc09102eb05d42ad85590fe6091a0bac20702ba1f942af9281048d05962c68e7f27ea397a0aecd5f040d04d6181829d0d661bbc3b8869302ca204c46b88e514d21b7438c8587026a20a419481bb02ea19342d5803b2a5e081a09ac6930dde1dc414e830302ca239438c86070e361acc46b86dd0b0e17344098a69288a00ec0ae819b11c6207c16f8b571bde16c40df813502ea18bc32688b115ae206c58448b188ea14b408f88b10ba1206e3c4866a83370c0c14e819a82cb206c412816498c331449658c60a7df3d1c15f8f52a7af16f41ec537b83024dea9e0c36927f917de9b885f70a314ef60fe8398a73316742ec5397892213e29cacb63022a2b9a1fdd3710b060fec28c538b8cf619f46f3538583061c141a053818b3a1a7a9bed279232d17de1d785a10bed4dee0be802887ef0fdc2895375a7ae0e329b8c6fd0e02160a9a8c7852c1d490e2ca9242a6871fbc0ad533d8a8214fc66353298c7657e2990c5bb0d7a160a97ecedd1c614b9e02193eea5af0114246926ca5a711f479752838a8a150494152bf80824fba2fbc5f70b054a6e01c919710ae0ee2939cd8b24e6360c69a857525354ab643087ef1a114a6ea8b8d908c1b17ac8f2885f0c193d5e8f28f57247d107e20f9658a533) (ReplayFast.packedGroup 6 0x184a4eec27d04c527662b288ac92ff07444bf499d83d2267249cc359127124962398924935718cc4d549d586ca4fa24e7c039076d272e07a8f18938f07d463042dd8efa0b7235cc4430d7127163c195fe938718f45c042a18b2a0a824e0c783170926ee00a826912be4d6a4dac23b15a126be18795b0934f1dc4ad749a583d24d3a4cec77518e1265e29395d4931f0c0ca3d498b85fa2cba16ec31105b9261e181963a930b0d6cb0b46b98aea582a1bcc3790d71118e23d846293030c3ca42497b857a43aa48dc95f12360a34148899c9237246c4af419d80360804009819c8ceb0454481432ba7224b6c13b43298a4e5152191c6e70dda1bbc4c042438652090c19542d983f6504a121c2430ce90b5e19182d705b24b324bbc4e32b5925c605c8c6292df3cc427a496d8b0215c4350495f92da2556af294bb0402080c95b801b0ae2080400995f90102254611b8964928308c42ee493b8c0e5a2a19fc20504060d9419f49398a4e2612170ce2f05c122960c188a4926f1df4631493589d2578a499c497091a489a1d7c4df075d24ae3308667192523ce6698b630a4e331a15ac5b10b1a174a0d8d35711e606c415a492794da3e0433b8fa2924b11dc23091ec914f11cc238845d23e11496292852f0a563462452c20504061c141a2482383ce07944864821829e054c7b5456f8f0255fa2a9c0c50ff905263c1814889df108421543b181724c24b1143ad851a31ba1d5c7750aa50d9e0198822804f39142774015802a13e40134015936a26bc1b389332866225446c83ad076239143bd8015075625c40988309103a043c359856e82930524aff481d83de4da21b3c01506cd20560fa830d02991bce27b84988dbf1e1c9d8457f83f22b222b7c6df0d1a1282273c357061a220a1d7c1331a490db60628b8086cf13dc4af41718c6a229a013c01512bd0076b158892802b009c1d58015076213542738171126e126c0878125076213541d584e702e224dc24d801d12a105c64d284e6803b13544aa83ad076239142bf80270756005409482b109320d9c346801d05fa0db455b401d89ce13541d683b112aa1334af58761075e075421089350eb2144c09786ab1c8a15bc4a0897b139e263c0f78171053a0b84410881d1d2e20544b78a69069200722b7c4e709aa0eb41d88955099a57ac3b083af03aa108449a85450eb2144c09786ab1c8a13a43bd8927127224ac1bc86f3053a37bc40e881f102a2294534863506922492273c4d5075a0ec44aa84cd025e391401383ab002a24ec4ea897709ce0c244d3849909361a3408787f90ade27640928367130e0a746f7881d102a29a41a492f3132d15be1d883ab09aa24ec4ea84e7134e12642bf856f15dd20a6ae6882892ab262c4e3893b09c2275249ac9bb12aa24d24ded55921e9269627289a49373099c131835d04b526ae3c0828f0cb5249600e8924934f27144e149a589c625024c9c35928aa508ca384937938a24da4c5c9a709be24ca4c2c6ed0eee1c6a4bfc1d30ed925e6aac91f2833700dc0cd47f38062164c3f9495f87620eacaac91eb075e479c4bc952b12be26aa4bcc9b52ab215fc2b783ab13721a8434991f692d316dc0ae495f89fa47ca4adcea3107d208e97080768aef16dc50042b5a12a11b491141b189aa2c3200ec1b1003a208a0d8c2b511de265a00ec2b5132e031400e8577002a3cec0d8882b010906c606281b11e764dfc3a98eb10511255e6b58d4c92ab13a44de491186d6518a15ac911132e0ad4760951b085525462bf856f07560ec4350849886db07ec1b6839c92970dac39b42b5932e0ad44b449499bd640724a3d0eb057e452a411c57f004e15bc1d580150762049435084a109f226944a889af104624ca15ac2b510564b444a38c410c4e25e44c589e1026a27724a3c62d18810ad6415951b07560ebc4a492d1080e009c2bf82b50c5a27044c9897f0a8a0a744af8027002a251c0928131022a0c04b09902c92930eac1d783b1080e181c4a4894b188e144c0e181cf0e9e1d6c1cf825d24a9252e96887731056252c0f289551396261c4bb835324b254b24aac555112622fca96898506b63b124a5c957129625540f9944e92934b4441594111296252409a895aa82314b44c38977026a2752285d3a52822142aa96c3530e3954ae1d783b11de9546e32383ad075e034421053c9a44247cc235922ca52f50849e493fa938b13a44e2473981a21ce2348c69109ce4a5aa8bd593159d53ee2118ddaa9d3519caae4d69a2ca35a414454db8eda1434a554427884e376c2128086a97b10946ed4427884e017c8b28d69051203140434427884e021aa55cced08ad52965d9828d172d4d76a9a8406939b0d8c9ae4427884a109c5e2805f010a51dc1e283dd0ae6529430388ef2956556c1a38369139952ae52381fd06ba0e7c3b78a9503de155c4488863172e2d445de54a584ce0d74b534427884e189c52e4427a94a109c52e54a580be0214131947704ce520c70183dd1ad215cc2e296a706fe0d943b684290f15525e0bf96e0a92b2c6ca938baca91307a4290934e939b2f2c5d689cd1635520e300833504b551d602f947ea8af159421c54518a1a12824b0c96b12c20a3c4b145f38be617d43b649cd8dde14b40f489cc951f2a3c14889e4a73b4e741cf4b2b8d8a2caa0dfc69709ca06faa27c3511d89)))) (q (q (ReplayFast.packedGroup 6 0xf941f383a7016e0a44000936f23ce20f426d8891005a01442c385af10fe18543c788b30de2025c21a85088003257c28581f3052214842818505000250840cc9265112e5682000c3a703e6257c05b82910efe14fc3198167068e0dec0008d7d2b420ec42c38891005a014496c8825114639e4121827680030f143bf853f12be18cc1bd820504021354000865b2512231c46086ab09563a5c96c812f05b609da000c5870b5e4a3c45988bb116a212c3d9927b2a02174c00084dd07a1142e1f381f3016e0a443bf863325ea4a5c40492d911321eec46091bd01ca514c32d802d0b0e50aa259c4d5078a257c148863306f6081410088050cb2178c46386ab09563a5c09782db85b60bec2688972833307cc4af80b705221dfc29f863306f650843ee87b7095a4b64451827705b61fda0c5c19f18de029c164938900aa257c148877f0c66062c40488c725ea514c32d858703310b2616481668317257c0b3818b059326fc1b58998831707cc05b82910f76038c072802d0efe22642aa8c510a7e0dec9c487df01260b2425684d70382062c29c884d11190b2605b82910c660b2446092d925ea09dca8a927f25410b26148863328a6196c1f7927f29d5067e05381671242067c1b5890c84831104266419f814e2484489805512be31bc3198167068e0a3c9c6939103ea2a3441c8831106e21a496c88c328064fec4d5858710b224142908199aa2a4a1493b40a798de01543bf853f12be18cc0b3834706f6029c4898199051e4e343eb939103ea2a34294851f0e1a135441c8831122a246445188690d562d441e284ab28fa245a0ccc90d2642241416495271215029e02a8c6f014e07cc3bf895f12763bfc05b82910c66196446387bb01ca00b446092d910d22b042968167068e3b1441387ab02ce254c1b48998814f257c63782910c66015405b877f0a7e059c1a3837b1c92310c9dd938d0fae4e44195860b0e1a20e4418883711461eec96c88c30b6a223c97a89ab005a024436593d280ab12cc4af819918de0a4402a863302ce0d1c0cf80a71299067e0cf816706c612cc0cc8c6f00aa257c05b82910c66059c1a389b7132a268c4c1893111fe1dcc62193bb185a1514377830b0c1618244188e8d0f42318c41294c9048200b402780b10486025c3d644b380aa4c844a7438f8ae208042bc85d9046d067e02a8859129d066602a8c6f02ce24140cc836f124106663259321123624344af8633033220dc461893b11510666a38890280ab31bc02a819f1226242c2a2819912421dcc4af8633071e235c2598909026a2472259c20504023cc448b8903123a1384358830f28890e3e1028201104a532473d829d12123cc448b86b1123906660b5895f0c66192c0b383470e120dac48d8823121a28343c08ea5071e19d42c3883910621f5496c819927f600dc519419f82ce067c1b58c6f132a0cfe4af82910c66059c1a380a6833f31bc02a89a312be0a440c380250026067c4b68125067e250a0cfc54503ca257c148863306f608141008773033e05ac377968b0c0e201463485e3118e1aac74b812f05b60bec4ba433f840a0454191d043057e40b20cfc1870b0200942b88013024a24a4350898d022a1a4c82141138d2602a60928f22814f24ec621405580aa0cfc4db405598de1dcc452832112be18cc3258167068e0dec1ae891b104601544898919121a151405f816d0dda149c9ec838f0a16182c41c8831105e21a496c88a3266e2d449fd85b30151015645280550a4e26a202ac95f016e1dcc45283210c66059c1a380a711fa26644cd83230a8a05b428583e700aa1f7c08994551259044e3b9895f0c66059c1a3837b0f9e1f5496c887f114623ac97a93370b66497c054c6731e5501560b6895f016e059c1a3837b10ca21ac43392d5110222fc40587db0e9a044c0cf9337262e09dc02a85b505b602a433984b30d75029e4af80b70ee618cc0b3834718864eec6168609014e02a441c88310faa1eec43492d90226223c97a8277009e4c34400879b074a1f7c48042c9914a2464290816d02ce0d1c1ae833f121a24843c18e47283a0b24a444c6fa69626c242cc36f02cd21363da80b08f57500c5a893fb18de545443088590f562134aa684df25414d2e313968a902b1a4c40a532186d2059a988c5a12c5135560338d54a61f1dcc349830d0e324f54abc4447888e1262984cb8103514b860fc92db9aea06a2966c209266216fc5eb528d819e00a2931c1f3018d498628f8bc2a4b305b499b95532ab9479e0f993109aaf03740188d5702b543862658dfb0d7a0ac284ac5790b7e16f40358028866f0cdc1b84f198e92376c5a34f0d808a040424681288fef1fdc2bb4c4b8b82312a207c30d081e532a00ac01528313ac600a90e09d37005474d4e75802a39d22fbc0150bed0fee00a83fa9c5f00549b84def802a4c82106c015041937ae00a937a989300546244c73802a31ca6bac01528292fa600a8be89ad700549e14c89802a32220bdc01502f5353600a9416908300544204d25802a35d2638c015296d05a600a816898c30054a564c47802a3c32620c01527652e1600a930e97030054a174b2f802a4d2a47bc01511ed1bd600a86f4961b00549464a6d802a4982534c01524c51aa600a86a8805300540144583802a160a500c35128810b8641a8831103e209417049e18e1e) (q (ReplayFast.packedGroup 6 0x21ea076c04d10f64c2c15a88ab057a212c72c88b11ca502fe1e4810f028e013417e83af0a92151c2a59563067e126c5ea959501da00641ed83b1007616341d7845b076a20fc42482bd10f6212c3f887c51ca64c2c08f80570aee518446292a10312063405f83788793051c1d785cd1aca125c24a8549085d0cfe15a88af108e388c1d7810f09360af419f43b1857a39420a3c247028e0ec41e4859b075e558c1c785750a1502562a388f3012a148428f8b688a1707740e58429128203aa284d5591d9d136eaac8e5087930f242a5842a885f523421743c9828e199412343b1880a051e12385490a96051c1d893d71dc90ec60a383b10eaa1d743978247075e116c2cb84db0a12204c6e08ee315ea124c3878ed71db219bc1e4869911962334942886d256a142c76a84fd03770fbc00481ba8a172a0c3fd8e128a1315242a593d71d55136e1d783b3028e091c15f95850a92152caca93d71ca5051e1d884db028e558c1d283af09320e3c21695950cda14242db8cda8a13165c1d7845b0a120ed415f8e508a13165c41f87e3057e12c42f585ed096e2a0c70441478762136c1d283af08b6381c7a08ecf0b6e280c1da883f2ac60e3c33687e30bd617b40a344db8eaa1d7439783af0a92136c6f08af509263c4479084a70a16135a26dc3af074a1d543ae872f0a8e164c2848493090a37946d58dcd0e1e16dc3378ccd1b9a13f46e38a8309b636b2284c7550eba1cbc2a485091bca3c9457a84d71e2a129c285c50b0a73147c65f450b8a92151c65e4509874a151c38784d71bfe374c2db8af51e0e19bc66683e71506386c26dc5ed0f1d135e2a484d71a22344c58044d799a6137c57643c98a92334c26e8cc48763043c1e4959507610f2608783c8896f15242a38e572ace3ba2258c5490a8e39acab38f1087930ebc2a484f70939091e029858d096e091c25884d71b01091e12384d71add091e123805309ae1d743aa84050e5e0f246d144d7859e34a225bc0530b1a152c2588ecf048e36a469481932a9e035421544b1875e116ca6043c98e1e194c66b43afa66a0ebc1e4842faab23ae21d7d335085e0ebc2d283c91ba6517c43d442f9b5e0ebe3aa875d075e10bc39743af875e12dc2588ad4896f151c29284b70a3a148c5c444b78a8e14945c1852916f910be25b850909ae55a426d8481085d136e6f2847f09b51426233846509b7101476744d79e2a11f42028eb4896f0ebc258862d15a912c61d78547096255145b844b18a8e14b42938cf688671c24351442f885e3794233847d1b9a10cc6de442f88e6374a1e4c5492c9d0ebe1d781cb03a606a21d7c4b106de55a41d784d70a4612dc2a4842f0792152468884d91a41135e25b83af09620dbc2a38d190d2e135a06dc1ed01b5135e2a48547247a1a8c2798f24896f0ebc25885470a52147426b84b706de0da464b44d78a92151c1b78d0c896f12c41b783af09ae147429484b1068e151ca0f830b160d0ebe1d7854719650ebe25883470396074c25b84db0a120da40d48c8d075e0c2c57e43af991a152467a810f110620d43e583af15f914261b784b089b70dbc68044b78a3e32d2259ce59094e394a217c5490a8e344468c842f1a0110d678a82bf1cb10f961f28f2487cf3bbc27e8f0687cb0afc72e4133826620721e7c1ef061e05321d8c3b119ce37921d8c2cf057a39ca1c7c4a31006126219fd5951ca10cae18784b686532e1475842db859e5b0216bc2cf1f850b261648aa909d23062164c4e309ca2ac2135cb451bf5090e01e83b6833f08d40434199a1c204f4266400b8b3a1e5a000c0010846002a053c95f040a08040cc80a704d642e415f90aa833b400c089c2bf1fc9038e167904481b704cc70b40a7840a080c86782bf21b101c60b683288017243c038893f033e038c000801b0026002c040819c80e3029c03840a989c24f12038c071033e038c18f8923061e0662038c19f00e2257c05b80e306f6059c102820106d60da41ae81130ef202a4349897d13222574798816b13ae272406d89428153081401280130151044e0b3836906d6081401280130226277a0cfc16712be246c14889db06d60da449e89df12b2274c4e8407182ce257c038819f0522276c1b5835d13be04d44c4419f833e0c0c180893e833f0b4c071801b0026066418d8081071d01c616980e312362adc18c819880df3f3415f8fe2801708140128203002601c4037819f21e24334791812908b63f8c8a580911bda4484249848d228a44f407c83cf0cee002c89a84132259067e03882bf059e165c862902d024a061c7e68c29040d06761028054833308140c5d105057e437a071c0010846029c071896b120e0cfc4b140e392da0dac0b340a78ae215e42ec819c812f149c92c40558d6e3d8a000c167068e257c1bd8c6f0c66015429f877f014e067c14880b703e6025c0008c4327764e441958839106220dc3dd92d91186223c97a89ab005a013c2f685870b62185445988bb116a4a043f887a90f6649eca7e8e6500ee54042e9816b05ae2d5a04bc1f3016e0a443bf853f0c6621ac431880b0f7a230497a827701ca038ca29865b009e00b42f685870c2a22cc45d92810fe21ea43d994fd1cca01dca80816b1c9d000663780a7033e0b2402a81f312be0a443bf853f0c664e243ef818b00022b0441385030a0a12ca000c95f0a16) (ReplayFast.packedGroup 6 0x34fc24590932116129c2ae475f812600dc10387e50fda1fa43f892850f664ad43ea80b10ebe17ac95e83ef0c2a0a4429388228ebf21b4942845b213e425c83c8d3f0916424c84584a709fa1d7a411d07728c2409a409c2c72109202686b89e0900b164c2cb909e900715942f2843f09f60ff2400c55d040e1f94942886d0ebf515c3af455d89fa156c2ae875f24f210e23fbc4fd0fbe1f941038003000a0fbc93c843a8fbf4a1443683ef001210ea3eeca4f051a31ea3edc037230e1f523ebca6909991f5601b8eba8f3721f427545678f561f5406a822f04624c4ca69840507fe10a42b384971f6241046af90368acf1e6c1d4845b0b3e124c24685670bb252342dd84ca8fab534c98987ab04620ffc202822f0856192c3eb84970fa91f5e7d890410f9e40da3eac79b058e1f523cdc45b205e12343cd47d5a26a3f8c8a887cf8bd60dca1d4c2c720850e961d283a922451e6e87b90a1220616dc882879b21fd1f162f59532860f0c1c63f4567a24a429c2db856685af0b5c81047bf886a0ac23dec5ff07f9143e287897e8f6f38bc28c47ab8f1e021a3d4c73f06e11e8681d82bd21d11e6e87c81bb21f51e3e21485e08acf450c89b912f227e45140ddc58f0bd60e9c27e866f1142159c42d879903751db66f583f901491dae16582cd20851d9e82582cf057a460a3b1c3f90a291d7615e82c522b51d56296851f16c1020e2cf875500860ffc2128421019e020a3aac63b2bf91bc60168d96899313249b346bb8276043235bd4332596313a1fbc0cb018210aa0b6c1e909d22ccc0b6889325aa515212bc44107ed05fe12b817f27bd1a7e196927c87c3104c1f0467780ca01840ef410b82161a2472a46758b1249aa339c33903bd19660b38d4d035518be02083788c17182c317908d08fa41a2317c46508ce41ca305c9f52131182637d83610e6517ce53481231b09178e04f81de8bbb07ec0bb835f034d176e13e96b28ba7077c6ba83788b6b123ca1645b38d3e158433c867b0cc619a418b4561982a1a7a025c04b1895152e02593088a93012c49545478096347229ec04b0be514e602594da8a17012ca55450980963a9a282c04b1dbd140e02588e489ff012c67444db809634ea26bc04b188912de0258cec8967012c64944b180963852095c04b025512be0258d46895b012c6fa44ab80963a7221ac04b280110c6025946a885f012ca374109809604221f3c04b17010f9602592dc8793012c47443b580964cc21d8c04b11e90ebe02592c4871f012c586437980964a4219fc04b25150c5e025876c83bf012c0ef42e5809633b49b14247809635541ee41dd8012001405641d98096080439087270c3a4cc42c141d3911214c2025c04b0c5d072e1ac8e46831315d40c4418d8fce49eca9c41898ada176a0b8cc7b09be2b3a077c369063d02fe0ad84b9116102f622f8dec80a727cc4f884dd13ed01360068c54809701341d781dd03b215240e581d302e2012c029849101dd014e026804b075e116c05e8053017e163401d94bf1ced02fe025804d017a34a46bc404b809a1d8c0ec80bd02e22f5c10482f900a6012c1d782c51aca125c24a87f9017e1b6415b8e51007e3cb20b8c0bd048d052e942886d062d02f6ab180bc81e7129c458952929c902f602681d903961d541d08763017a0be4079414784ce098c129837081e707740ec85490396074ca468ab718d903bea468c6c817f0adc72e40bd817a16fc05f822f0bb215243258665291a3c846a787f30bd617b443b40bfa69a02f62ce80ee809b013405e820901e6052c029409580820492026c549009a0254a46810f1a52558c6c9409582e202f4172804d0b7e08b4a2380bf2ac603bc2ee81470eaa025492d831482e301340b88af5017a02fc2df822d2ac603bc2ee81470a92151c1f2843509ae129c29c8cbc82e302f405f9563075e1264aca8509057e136a077c3af0ada03ba0a5c0bd045a02fcab183af269a3bcc077c59f071d0136ab180bd075e013402980ef017a0ebc1df8c86828f1d743aa960e809b558c05e8209075e1524026849d291a56541f240ef8946167464340bf84121dac3ae8755259a2f5c116938680ef01dc3df811e817b558c05e80ef02e202fc0a382fd075e15242a38eb91a9e125c7208dd307fe0f9c5728ccb029632f429d8cc6817b03bc0b880bf00a6204c0a3868d0ece07742a4853d0a8e08c4ab18dff1d7234c476c8e411e0e0a2471d8bc117922f0c5cb84af09fe09bc05e877b178905c62a4948d0766558c1d7845b1bda3ae2077c549291903b60ad92a30ebd02fe0a380bf0792043c0e581d30a8e03b4077811503522d82077ce41075e12442a4948d031103b60a380bf1c820ebc248854901de03b4ac8948d07cd03be2a38ae481db051c1e480bf01da19fc1d783bf040a1d9c2e687630b96160c2f2829b1c82124401d810f0b1a013402581cb03a614f42a581892aee03bc6978ed700ae12ac25683ff096e140c2828405096236340d481932a9e0dcc0ae8b6316b607cc328817083130ffc1f340ef8752051c1e480bf01da19fc1d783bf040a1d9c2e687630b96160c2f2803b0b1a012cabb84310fc63b42076ce41075e124401d804d08b615242a380ef01da0af472e8e59031212cc7298cbd197e4a842908e8710a906262a395912b2e395a076ce41075e12440768e030ac2))) (q (ReplayFast.packedGroup 6 0x2a16a46891b1bb63cc2339c3810ce52a0e54f830f17c519ce0a1867325551b1e2dd86c68e631e143984a0da0620b3c8884a0396722d9c4c08a7e93eb369411449f398c23cea40ccad71032326a4f8c5931509277e35f82f693b7075430b828893af028c20348eb91d6294a4e8d4590259273635f82fa93974ce420348e9896623a24e4c1fb1a9526fe362948c9353260c11949a3888a13324cdcaad26b2309a371c7790dc526663bd87711a3d1c0e2ce872309ad1bfe1a286ff0e05265e2ce84b30d41264624f81b115c126364f18766931322bc84c49838b7e12c24bec04718c125d625984b7093d25ce13e823292db0304620496b9a3614b428f8b7e921716f46d243af86fe0c5c1d7890a8c0b18146f749638dfe0d124aec6eb021925663b281d7125e082a4a9c52d16a51c1638294b4929f1e14335494d896651720a2c0170289250e28a8706928312dc993493583de24d249fcc85127b1a4c64148f598b223d461c41db95862ae409a8aea839307240ed80ea92774bec94e4933862608f2496c6bf062d24ae3ac833105ed24661c1828524aa018448c492980c2089a491cbb3283e2f12490c04524dd247627b876692371354b564919876a089a48bc317076a1afc113491585da0c5a489d2b10331243e23f860a921b182c24193408beb17d4485c6ff0b052426669890192023362483cf0b0d82160a482caed060230fa481cae71872261c5b1490195da260461f43038d660c0c0d048ffa2e20af483848fda5f2128a0dfc1ef037d1fd60f992630e821fd247ac13519a123ae5028a5913de274c52b44c7898e077a474c4b7094123965ba8cff2b52341a46bd3930ea64ec2381c7030b05233606e80789197523c831444b9c5e112a462c109264d230667f8d070a5a2dd245acb8f0a522e1a458c483090247ca457c47908f611d48fc48ad80960f7235fc6c30d7e160a029d50d00a522a66f585188bff17fc18b48a5878200a2450d3f523e922367859338910713e427b84bd09412206a0f8c32828b007c0a2487f93964be20b8c17118fd1cae5b98a8915c11c96392872b062d21ee95584f689932fa439a406780ce132243bc09b01a521ae5a384f690cf0f6c91b84c32322077a432c6a918c20292182cbed060a2ac2431ca691b1121663758b3a909b499c91d483d8e9e0d02417c20901ea10d4178853d0b05208e10480f503be29b4258481394da077a400c05f1bb635a23fbd199059e414a3c9c72709651c7e2d7871e8ebf116ca7b471f8b1645aa32ac4950d451856b0f8d248b6f2fe455383111819159e64c8c828abb0ed4114454f81fe00a21c3c58d0b26407a199c1f913990b5637a872e851738bc3de426f89ee09b65a38ab6842315ec15741f79bd6145a047ce2f0a25001604782c5000907760c281de831f098c1998266811f023c0aac2310f5503b61678f2281bf46fc0c98ff8811f023c1678004811f1c7c1ff808e817f2a0499c94af259e54d42ec81cf0259023e00294d308b64c4c02180bf1a7e122c20280df21f246a4858808f236a46cc7fb91b90076015c2db8193094e03c42c9815b02ba553c3f2829110da0dcc2b2843c81bf00ec07690011ff63fd47fc8ffd0b26129c27e80df040d03b6049803b01da47048e780f10326052caf840ed812600ec2c985eb02b61f943f692850f660fbc0588193235a42d48df80570b6e0a2a05fd1bb23a200ec202900323ae024c0ad81932a21001698994d300861eac118822f0ace001405f840507fe03b482b855d1f6903b622d8493092e12348e591b123ae400c8e191bb23a2129c0ad84fd01bf1f7c3f240bf800a159c3d5822f0462534c98983ff017e10140768fb501be4172076c59708b6124c24680ed2382472480091cf235e19bc27e84a7006e10e4a90820681db037c7e48ff51ff207dc7fe40df8bd600dc0ad83730fca1fb43f487f10f664ad475d88ad052246b4a3090b4817f116c04791a92162415c202859700ae16dc249848d1fee46e48da91b3006e056c253866f02ba1f943f687e910da1ecc95a81dc811f0ffc8db4003a50a1fbc1f78003040d0016202808f29a6063c24b84930ace116c98982c7000a483c91889332466129c27e80bf2041001624684970bd60014903920d01da4032002c48d092e124c22d82c301be000c0028037203a055427e83ef10ba1e6421d84a72035055624684972025037e2f58593040e1f943f687e9250a05543d992b501260dcc75d861507de02c432a80df132d055622d901d2036404c25384fd0fbd02fe01b8800811f0b1ca69818f091a125c24987ab045e4c4c0aa808f243a48b486092250806407405f923282ab0ffc902408fa9a6063c2468497011e0ffc908408fa9a6063c24b8493011e0ffc90c408fa9a6063c24b85670f5608bc25384050422164c1ff90bf1e02015c2db9011006e056c0ae87e50fd609bc136884b0fe2023c1e9857705aa0552108c3ff243d077621e81dd13c107de2db81ba831f159c3d5822f29a64c4c021840507fe063a0eec29103b9063e3af9075204a41fc8418fb900ae16dc2c9815b006e1f943f5815d0fe209bc136821105aa204c4258dc31a7e122c83e907b094e023c1e981558f26055406f818f0a9e0e1c0fb475f88b60b1c2ae8fc51f6e3efc7e18d3f0916164c7de8fbb094e1fda2aec45b0ebe164c402909720f2) (q (ReplayFast.packedGroup 6 0x52346aa87a081632cb436c845b010e039c392831b2cca197424380b11b5a10942038abd09ee4ec436f87510e9e50141fe8517039a26e440084d281632cb4b32831b1a321a3468385e100da10046238cdb1b5a162c1dd8abd107e21249de86df250a1ed412e937f06ba262c0588b39283a2a0a32ecb2d0db21c94b328d070bc21972392cb2d0db2021c5d484870e4a109420384f702861b146778b410d7236aa392c6d91752121c1c08087084a13dc3628cef168242746ed86b910d61c94a2e4ba98db2021c5d4842519ce33d648d899e99cf021c07388011a7648dc6c6831e97531684b24872d25e20c7c55e8ce695ab599433f8a9d820e040c56a82ae8db31b6418d83a88db31b6458894751a8e246c66246d98db22a721d4c3a919e92a7625092b106451b662518087070203a407384a109ee12fc22181df064649f4a3c833904bd197618d865d1b5a311c36c8a9d06022ea24bdd02f220a0b0486f40b19b9202c44bd4dc9a06e545481540b1857a3f340c980b092f725ec81e4dc786fa07ec2a541dd86fa0e4c1ae81dc9b87379c1b84dc19bda441a54dca8f153536f63968e829b2f0df404a81fb1b2e4c526d7c62d04c6099c1b2953496bb2b8408a8b5c9b5b40bc15e90de9b570f746ed857329460ff47be82b29b530d74a9a45ffac3e12ca2fdc5fb0bfd368e1b482d89b2f068c2a54d93990a2b3c4c28b4e82bf04540af4d199a3200f401c8fb09b1b15cc4dc42b5a4f60ad21d4c2c5075136066768e4488a3114415a4d7986c62e826b7c24b06e135ae87282bf2269359608080948e4b1c9497846e981fe1ba26afcc8b0565355664589448cbb1d7481d432381da0c8a27fc65d09fd353e0e38420925b0e0449645118a22101a6a3c04314da2d6a69fd1c72392194c5e34d3b80be200412283da9a6314ac2948b68989351dc5968c4914b934be6408149199d34a60bb809e9a3b017c84e4be38c06101a5efc78b25652eee232922296472eec1478b9e8b47168c1e14b178b1a553a4b0c95512c1111e223801493172c7c58b8b228da3262c36891010d9e44125c8c29117212ec65918bdb17c618fc5d84a1b94362f7a58bcb17290229e268dcb85051134667e980352065344e10e816892a72eec4a98bb481531df40544287a99e0174a6680c5050d23e6ab888f89a1b1d8417d4d078852021a592c45b1649340668082cb05764132680d167057a4192623d03f057a43b246dd177057a420226fc8db24ea5452058d5010162024c86441d98c520762099c4df026502a618880a88d231dc434848b188f622c2431cc1110c5185632f8614848711fc1214999a9763ac247bc56b1d351d8e4aa8c468e03255447b42578ef226620c0c70104ad020e041800482ff06043b140c9819205fa304c7870c110ed610483b48a3724c428d469186121a42621c29318852b161d38ac499eb40bc167910499db4aac10f943099d30b2c166905e99cf43cc165902e931311c44c448af99ce22bc8364ce7a3e647dc240906a99b740cc15e90e2931311dc4c44cc5a0760b3c8a24cb3a2420b3c8194c9997462f245e58b1b130e2a5264bd4351619277eb4a94c519090bce4ef820105e5324e5678115169d32361318c8b04b5243e234890f23e1322e131832d04cd31b689291410f4a3daa634c0371e4d318e27b84f916b6570a35cc4f70d7213e262ad6051ad526ce8d58f8700a226ca628c36524fa126a627c30f19152bee186830b15f531161858aea936747246228f86926326ccb668930989737b48cf492f89aa24ba622c593116d30fe1b2825a985b09541314bb9820e077a5d7cb53178a391c5d94bab9d76501c95e4ba596360d665e5835917652e86060825a96db2afc59c941f17722e845d5813517752ab6042805f15592ce65d28bdd17b604d45d7463798fe2db431b477796722d9a31bccd30eaa1dda227c2ad089e0aba1e3ccd3196a31fc62c86370dde1a5c1e34c2999a62b9c65a8c7f2c3a2d8a3bbc77726e923d66698b6318fe53a447a48e382f6027a1e3c777078e238a47acb6327ba31621a0c8f519a50aae0b3825106820aac3544c27aa3a08da60cca69099d305691492090f4a3e925ebc07f0d5229a408484d296732d245b4813516712f5666c8b672a4e317204fc09f04b524369a0890d26aa182a5c5d69517152e3e53484bb00d52e1e084850a8aab520c131401d8eea00742aa4b8397d20c5a5c0d559233d05b6290816c920f03a407381de8e63241c18b46e182ce17343328be90e621b82076c10f01d926761a9899c8f931f241564ac78c7a2b1a5bfc67704492dd627b84f9091239125b9d24721e60b148184b61896653da398c68d0e610e2e3be838a8c0b1d643024b5b89ee1b1450443b581ea0ed25abcf31168a3912135c26b1e6123ce3bb871927aa51c23aac8f30eaa2da42908ccc96a72f2c5e2852d16352d466f58514963b526c58e4b3b839a029453640ab807202ac4e74b2588aa06c2586c38114da00a40ef810705f505160a281de960f14b45ae4b0196362a545e58985178925b6257896c934714ac2948b2489ff13fc6d2858291cb2394645413d827a268a57ed12115eb0afc8714ad586fe077a28ec51d17052b0624886a2955b51dc28d40a1814237ac1fe46c794d229b43634aa9800a4dcc0414a8d976605245e2486b863e21aa544cdc91e61) (ReplayFast.packedGroup 6 0x2e945d74bd381ba319229dd41f190614ec63d4bd1892a53da379c6f3270d13263c284c88bc7026c2f14bcd81fe136a264c429000213225dccbe9258514e625e853881a7006406980848acf159c1868c448aef3e4406e9004874308cc4a9862704ce0d1c1d085770466248a4aec4f9005235d4090895c8743383c1b58789074207ec2bb823316012cee0ea8b3a9763071c63981a897532ec45d48ad697630c3c1858c9a97530c34585488daa6e22325d1c60301460a2c39845778c4e13541198576967b29fc4849527158515de5238577167a4d7c3c48785157a248c1a393e313212cf64a9842921fa2cf44d94b938d361a742c14b8b9bda43d25c3c4b327012db62cf934c96ab455415f91a69683105c0694b3d9bae4dfc58049b3a94a28522bbc9530aed19ce1878bd08aef15dc9a68a47004115de52380211f0e472485985df0062013c2c982070b5216f43f2815d23561fc42bb82d321fa26cc6eb8672936726cc1468bb2967304840b44b2d8c7a2662592c59f29ad20262c98809040d20862f587f28c1f183c1034157a60a055c41045c59bb61712588c08505612c0e24b84069523491c54882c72221208687e882120752b462568582955b1afc17c45c5968e0f646c485c505f126862df8e1885eb1afc17a415782ae054c7aa479b908a1b3c3cd45c783da2682122d29d0ffe132c26685c729cd088e1228221168a088c0a08da4904f18cc413495392a62f22180ca9506022e8a54cc08505652a4692390f29033545c40c451d8a4a14a428e498b931632141ad8b4e950745f415e908e946752bc6e14989931222ba4c8cbcb17660d361a68bac93170d5cb354945990a31fc28f8c7c812f2d8c663809719a5243e7e082bd1fd9243684982bd230123f696f93fa91f33f9c15f900890d7525c01447e3a8ce4eba3a4c6f92bbd1bce39184ac885f38bc28b442787020214a2443e78ad24d820c1c2b32c3e136a055cded206502160818bb88107020c042837d01561014a3f8087162251dc596804d01d20f9c0d18266815702141be8083008202ac2138087162251dc596957101ce03a46cb83e7012a04a40d18177073e1d4418d8c971ab234cc93e8b550de5021604180ab1a0e2584042840528fe021ca3b8b2d009a03a4ac4826703460f9c523820a810b341c2f08083008202145968128810b020c02080ab1a0e02140c1848909ee2d043b08c488307020c020808500b6116c55e831f0156109c683842f18921d8449740838e92060c04380e928fe020c1be83e500b651dc0219571080a02ac21393b10dbe4ef452387510ea6282447c929f2cb626e4a0287668e930bf40418183010e101452388ef04ce0da458040838306020c2028267068e1354305cabd1245020e0c18d0701560c7c202842701062af45238d3e876324343058481121d060e0c184f90306021c68385e10e920c6c1d886a30dbe2af4522842f004238a45c943b18e920c6c68385e10306021c1d893bd165a278c1ae82ad0ecd0ec652283b08e93341c2f08183010e02ac2138dfb2c9e1d2435187e30dbe2af421790590eba11545c947e391de0c7a3a4c0ab1a0e17840c184271bf6593c1d8808711de060c05584271bf6593c3b38455164a26445e88bcf179a2f4c1e743b1863e2af421791cb233e120c82c428795321f8c53c418391fa13540c180870156109c27b828706fa4ef436f83b10ce74dfc64c43b1a556050c722868910d50a1e47e84f70306021c05584270ce61094143862d04ce098c2038daf1502560c58186f909424a7c39483b0850f02ac6838a5d0156109c043818311fa13dc33984d5050e092c5b68347035a2e2a339c0e901ce0e0495581431c8a19cc344890728f2097a339c6730e9123f668385e1030623f4a46808708b610bc55e86df277a4dfc1ae894504c608fc5d88953861e2a5247ec0ab084e37ec0c1808700da254c9de93b10dbe4dfc1ae87510996110c47e8263047e24241a087770c7e30bc62e94811585254e68385e10306116c55e8a47085d251631683398c5659220c1c18309ee060c5969477063e0df418d808701ce02ac2138cef0286571c483849f03ba061412f833912ad127e1b481ac830702ac2138d070bc2060c596849e90d751e4483449f8d1a0c6c6fd891b016235548bf8cc115d2333c1e78cd483070c6c05584271bf60c7c1be8087093e060c401d48d0ecd060e173927d2ace060c48347e39522549c54f442fa38e55548cf43b78b1a33ca1d2c2631ade099a058c5a10c5a0a7a055d47701620104042805f165a04a40438b11085e365c4358489074a1254ac4845b012a061c06a8d070bc22af47e7910121ee43d487d91050b5e475401c83b7015619bc41f80090126109443687e3100643e2435c42f157a2b42217c0b100822cb40948095010a2c4404380e9085e122418f8dc703460e7c3a88b3c885f02c45968095010e039c0748041010a016c2178b11063e0df41f281a3073e1d44556831b221250d46ac82cd22891c96819846520710a1e14392e88db3143c5c3465d8616254a058c0b10cba0f0c2d289e309f2331232ec0b109f234640588d070bc2021c06a8b2d0cba1a8c38486d914ea278c7ed903b22861e841658a33128a442419690ca8db31684352867f13c61e8232ec0b113c63312058c6d9165a02c4a3a840528fe122ca6e805b099a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5c2ee8bc505fa181c2ee8a1503e637c43b7862d1792155c44988bf112a23645e586930342269c3a083510e2e147c16c93f918ad17766f887510ede07ec316837d0c0e0bf4189890907ae2ae45298ae719a20d0461c81eb0d2617740878a0695732ae46fa43d782ce13544f1948d035a493c92981230ba624bc5ac83d700292ae60f98df10ede2ae47038c3d02622074704c10f0359381e0f98df10ede155c44b88c3112622fc44a88d9131e269c61d835128a630bc9688be695732ae4a498aea9beb27bc6f0d5c114ad370e316809705fa23ac6138d21948e2c02613c60705fa0c4c6908c26930f261c4c28d219212278ca468d2106822d8c5738cd11efa079408a964d198d34860f98a0329320d6c5ea8ec51efa332a613c9090c0e26144c3cc3916c62b9c4c38cd0930b24245019499130a2baa4d1c9a316392e9e4dd8282972309f40b448c1931e22520f4c1e90aad22d646088b50a5614bc6904a3997962f245e29499163528c695492eb0e9e097c0d792670bf2026cb3f49f98626309a4fbcb91174d27ae5388a31026a28e24f4c9e913ee27ac09a89f889b329cc51384d9144936c66f68afc99d7556457e4cb19a2a2732614cc8519ae0a3c6074bfd9bda45b24aecceb2d2d25369928e34924b06ac98c809e91cb445c8908467223513fe6f6906a86730ce45fb444798f232dc1498a4c867311a45fe410b8c5a2eba04bc09702162574933825d05fa18b4a588bae812f042c4ae84ff0c5a08dca07844709aa080c12e88e508b6181c17e92491316025c6e096a1270a0ce464244478216257427f820304ba111c472d2671bea48ea223c62d0f16042c4ae84ff281e116c11b81c904ba080c18c898b04363704011894d088e249227fc4f90c5a1e2c085823712ba4f3c93381c901aa17e412e820305fa278c31584251bb652c460a84ff185234c46588cbb18f22054472495d863e36ac587810b04ba08dc3168db108b637046e18203172a262c12881ad24a60c649248123043225726e1c10b04ba36ac5878db108b6370411b862d0c56080c5ca898b2c9209440918121063208640144db189f236ac58789e3133d36aea07831e9b2710ac20087389673048c59c4d2f852630ea68fcded2231267650a8bb305262f1a409c2cd0f5337b4890454da8764a74a8e43c78a9a39fa19ccc7f133a2d3a085c81324ce0ce412f810b0e5a4be43519301092a31341b8410b84be204c93383390c5a042c626834709aa181c17e8371012e100439f41bf8f521d52085c62d0216097c1a3833909aa181c17e808906c60f1ca0f81bf18f12ffeb638d1e904f0bb418c410b84be204c9e7926703920ce44138bff008e18b46f08e07068e135430382fd06e2025c3828dab14ba042c11b4bff84be0d1c409833909aa181c17e84890c5a37846fa8371295e025e04b8d9318fd025e3aa8096904f097c1a38813279e499c0e4833909aa181c17e8bff008e37841918dab1c0e34bc3a288269b574ba4085c10b09412ffe22d825f10260ce4244862d1bc237d41b894af0eaa2a2e6f6911a904f209c6e141bf990a06fc5674813902613e419c49cdaab24482380d3771bb61c045ff8282932737b47e9481390260ce431685a10d4219e433d878b092a000412f89931b0a36c44b18319063e13dc1098dab19dd264e2d086a10f160dc41bf89930bfe2c3c4e648139326097c5878a8b06c6204c250927d0645204e00081210246068c0d28813046e082407a867700524e7c215481380020c54a68842b01964e7c4094a8b93262c3c12f862d06e210ac4e6d39b1b99264e9bb842a92c71044a0289cd06311a160e381a6867318b419c868490ff073c0e381a88db3082407a45078a0e0c8a342c6a30c93278c36c4637a83e31e2283ca2513ce298c2728766867318b43248338812f1d147238cd3012e2d8c6638ae70c6e141c4c9464984be0c7c11b820901ea18b46f082fd0f160c64924960905da086c109853d12c6069409081230346077c0658d890c9221fc24c86850029258e12f8de106e21c14545926712c60052545c7450c0e1d545878a8a9c0f12bc9704e03a4ce31326ffc1cd065e0bea6fac121024627ca6f2cd152289378610089509ba7100439f8dcd8eaa3726aac911a9b8f4f2c74c48279a5e05244138bf89b8731fc6048ea516c52b2e3fc92b109352a2e5458bf9190231fc40c8aca95171f846678a8b1811348e3448498924b262c3aa8924959718cc565425784ae1dd43bf8d229b13362418b40cb81964a326d5c53d156a0c5a6b7c349169133ce67995591add369663284ce9b2f003ca7f4d89876a19224cec99d18a502960528a688db3345469d44c7898e1d842628940898f14f455a89410db2131a6b7d161057e4772343d44724ae1a1ca364d4794da0bea624d5dd0a292f3eaac91dc88370ab42a382af010a106cb0f4bbb896e4caa492cded23b5229e49288a7177611f46244bbb914e2eec8fb4b1d963a2f3a69fc7511a7d2e2694e964e924b4f2449291f908be4892545c63315152df60bc85148a472e242918b7c89df10042774d3f8eb21d843984d3baab247da679c2bb059a339eaac9172998b326415e955922c13266aac906098e731cc64bc2cd0576460a639d1df057e458a632c7590ec21d943984a9d953a0ac2624c46723d531161b892b30ea92c7e2978b1e975f) (ReplayFast.packedGroup 6 0xcdc20dc4d5121217741a0433786f2106c251898c84170df407380e902ce097c24f85f911c60e7c483801f24a602544ab4199812e005413f820b0c5a066419b83190a0603a403e807f25b608143e4450387020d1c07380e905fa068c2818907025e050c22d806d123613dc68f96a118522b3cae58c7e866f066404b8015065f03a432c41998c5a0cdc1b8837f002a025c18c819905ce0cbc4834199866e0c64316837106fe097404b801500fe03a4073819906461e8c0bd890708022cea19bc62d012e005413f816704be17e44718336893f097c0b3849e866f01fc07480e703320cdc12f816712ae127e24f801f2aca021224fc6a904a20ab219bc381120e0b9c4ab4199824a03ec1bc96b1003e1d943ab83372ac9005600a85cb093e025c00a85cb254a13fc189827f0c5a0664321835d055a0c8a321cdd32ab5066604b80150b964a9427f831306fa09fc105802303320e543df8a028bbb17745ea41998856100421081cf038e0e7c95884a109f206622e5c09709fe082c0208125289637c402c875309dd005613f8b0f0c86025c3168319070200541b185cb064649f42508cb08b97512c1f2c1a503460f9200ac31904fe2c3c04b92a50456082c409832305d2556c15385cb002a10aa409c4ff161e0104094845b1026370200ac0010029190e41e8097192a09fc1158b0f064610ac000820b06320a9c17485cb002b190c00a45cb8002172c00a483d812e09fc3168371254a556a13fc097045609fc12e92e905060164a2584ff107a0c4c96882ad140520f604b822b04fe09741428283038e4ba40e78059289606a4315864512aa00543b0862d05c909fe04b825f049a08ac4aa883d0ea6252403f807d01d21aa4975827e929308ac51d483d8456459494f842a89ff0044ab7427f803e1d8412f827f161a0c621cfc39f107a556a0ccc94915c2255c34a92b109fe0664b27494983622e744c492b1192d1a5608a89af194d130e6f6911c841718b434a820b098e025a105c20b012e1a5427b84c30976020c03f84f900be03a40738425094230444a494ef0ba51a5604b820b0002020c11584d50c5a181c17e862b0c3e1a5427b84c308560f5400a867f12c63cc419d88eb130e24224bec37f05591a5604b805f0416020402084f70976128427c420b8416347404b4649849a2e9a105c20b012e192431684c7884a0f9c91b420b8c92025c041822b253e025c3168425246e3044aab8575012e039c074808300fe017c10584a3093225246b283191a9a1a52105c0970106278c10584c70a060c4c588876692930e040a185d2898f0c643c5929d0212131a19bc37106fe0cda481d06f057a45ba324c0970c56017c316808100820a7cb248648834f140c0d3486b818a2554115807f00fa4ba418c824d16191f2619187a392be26c414789948e8308dc18f4701872a1e2a375c4f72b0631222facb9f17c20a4450e433783be0cdc18b4459893228c422c4559a6ee1c046ed85692a490d167cb82bf1ee90cc62ac940d0f450b961b883450631025e316809705ca17d40d792670c3e1004198869586d252c2198d26706fa4f3c0fe8d2d01864c7c2cd86070662185427c8d411bde134c375848912f918564858c6a866313dc2f082fd06261764198948d0aea0f9c518849908b2261439f83408beb025c2f082e50c5a025c11687690a7714ec613833b86d20cec12f453b862637d452945079206252453743f993360fe4b408ab087f3266c9ac8c1e867737c40fd8753249e0a2449243318d4634544f184f91a750b9631680970b360b943c5833103924f3c5cc87690bb2350426b84010aea16f42dd96bf09f213dc26995830dd61224383804718c221aa198c62d012e0b943c5859b07f20cc422d8b990bb229942de85bb0f9212b419d850706c64bdcae383188a0f1e2c6228dc88677116c6e0825f172a262c19d92532b190d162fa8dff054e0d1226cd55919650fe604b859b0bb22c3c2de8d92866313e4172c2e50bc2025a172c62d012e2ae41728a7704ba025c11692e9279e0d1c2cd85cd05fa17642de85bb121624bc4cf96a118fe2b3c0f7853a85cb025c316822d14ee097430f8b3d0f1600042cd831907021afc198836309b2128c24c81a5024649f479882fb03aa2cec53683f507f2185417244d986321e2c00084d924fa0b9c6d2964f133e298c53989e7144a289c4e081ef0d29136679885072c9e13644cf43318002166c1b8874106620a9c692892c8e833cc4a46874111d52cf62cd95f9050929de04b862d0b3629dc0e493cf24ce52c42ec83e7012e08b4316859b0f16135c2ec8a650eb216f494f82fd125e267c4c58bcf2d4224fa55cc59b07ce176253bca77012e166c18c85d9161e16f467a4a77812e08b451dd165085528d6390872709ad28c694984a294173ea42358fa08f9337b40ba44d98046289426c88a704162eea140d5410a8e0a043e44a03aab22fca4ffcbcb292a2f121ebc37d062612c411b4097812e0f5c1b4835d06d6181c51c831313d724244f4c77706822cf44e98bd49293282c53b95271475240e4f489eb130227fc4e98a348e83267caac85768e2f03744a443d78c5a025c1eb81af039e52c420080c503aa181c51c92eb0e9e14643aa831325d61d4406a8a3113f24ac449784d309ee30522eec9032c1a280a1ebc0971b860df40fd8df10ea2)) (q (ReplayFast.packedGroup 6 0x2fca22ccd411c721164052861488bf1db40be802884df097449293bd08be075e0e88083045e08c413741d18c5a10a463585bb0802020c0738e8f084a4c4c00280e91c721da411881d104ba24940eb845b0e0e1d5422d86eb28fa523462547079bda468222fc95906f259220ebc9e309f2377404481d683a310a463585bb08021094989800501d2039c6a0808300fe08c40e88707039a0294411948d09ee04248cf845f1bd91c1e04184291a821094989840118d616ec0e8862d14ca001407480e71c721da403e807f04620354483892f1bd635d40bd870712fe1e2c4b7837903ae13e422d8ded234e37b42cb90d32a7a3fca0ebd2bb239507460e881d712b22164411496f91de4daa4b6d0f521fe441448ec47d1bd915862ce856088b34dac22c445fa33a46848df845f238924564b78b1c90eb10a450a47dd8b7a21d23cec4651b71151e18b82e90a8d1afe018879c8b830f54268433b8fba301a17dcaa7181627ba086c1cf021908668b286471229082e03a93231cbd06ce21482150366086421487691c721094116826704c60cec17d8d17041615564dc831885f735e479d420ba79e10a43b48d411a2e02240268c8d08b64c7c54282fb04161afc2cf8bfc86770314954857f253e092c43380890ea61d6c9c78370836724740d94333a79e499c0fc896d1e7506ce0d981fd01d6030493392a91b1a0f5a176c493080d06ce17682190852099c0448d972a8e06cc79d83630afe1e2c19942ed846e08049e7926704320cec10c82371a2e0c6417695ef249210945428ddb24ce0bf421480d504ce098c1a38abb29060c5c3c58daf080e14642498b990b8112be1b48266866708dc13185550bb60cca19dc4af1e7603043a14333862e0bb42ae4219885208541338219085208541318333035e4aa41ae876917410cce2148215084a086411682fd0ed20c64199898d06ca0cec26a819924fa2a1219dc42508521da4199898d06ca38e413189cb04b6007c6af833a93974f3c21284290ed20ccc4c68e3904c60d1c062929f0ec61d843a9875b2d520bec9c7869f09f22e3a4c6c37119162a1419d43339e7615fc06083328fc71f8cb4e45c1a24a3dac02889f1116d10762e0841c8433086448ec42904290cee798891c8433086418981fd046e499c95480eb04ce19dc2aa83950ab9086610c833b046d0e7e3298296843308dc9248219046e0c644c68e0305fa0e7c11b821b2bde0d1c9338201077e10941ff87b7150a2e6210cc2370632086c10c82630b4e109454287670d72272a4c6c4f913192e7e5ff8c9c973b12fc4624b9988525a1cb508c93159e31f45a78c810a425a925c8d2a70f7a1cba5c7c1b10c6d0cce19993ac967b0cb42374b1faab20d121efc5931b9d012e02583de8aab03042aa415982b20d546b74b1188c23e3a371d3490dc52c363168daf080d0f6e1ed83d9001a30d231bc637196926a64d4823c85b70b6c8c582bd213d2c162cc92e494ef172c26941078cfe041a0acc159169d298ea908de2946300541314a25944a2f12513c597116d1a662c48698943b3ddc15f8f988423322c1088c8c8d331b3c34c440d943a1032512cbc30a422c6a50ec4dd14391036582840c943b2d7c2908cbc93cf45fc3d0470b8c9a1c2a086c1d5021a032a4e0c7750aad26c600f84451831244e6fd8912935f084c8b249a38d9e025a4bec1e103521d123dfc97d0f7d266e23e8465227926560d181249313556482a49879f520afc7bd49858a7e150c2a28ce492df268c58f8bdc8ac71a4c2b14963a6020dc24a4c405126b189c00a4145876a08a204fc935227d026e12d809f0136051249acfa501ba405247bc21b0fed23ce89c846b2295177613d88768a7714ec16185dc91db0c3c49a48cba8d2140a435c4d51311219e4aa8d1a90cb255447b454f840a153a05fc59d017d20f602f8866905f00345c7482380fe2192302c7610c091c0e39487029027080441141bb88ce06ea3fbc205105d16ce2ce85b28f930d5c98745f78b4217da3b2cced168d158e1ab88f28a470bf4465451d8ac6147429141ada49e14240d647578a06495c8a94305860a3002052c1cd03aa02920cac671032e06547da4743824604840144671a0a6464c0c98ff0820f0ac41578107263519661098b468c872e1492a45dd858e4782281c50319d21fda2e5c75118c914ee92691928a070b1424fc2c3058e419a237c0850559106e3a188ec873f4924191433ba492255a19bc66f0ce2439a172d139207a11bc8a542aba11e48b42379220842b101400a419986324a74a464169842a2e42058c21502d1025e15f90ec802b025c0aa8097010618b404b822b002a0b941be945d066e1094058825d072a4ba42ff40b185ca18b400a833703fa025c03f945d0cf608aca02833b0b421e5c18982fd25d6097c3a9929f03320aac1cf801f024a106c0584337812e0b94115862d002a501429d42e5802a18b424f82e50c5a005430f8336893f1604a2e43378b42025c115831912c651741c086bf038a21ac212878b0bfd0b960008015012e08ac3168337093e09742d092f912c60f9c33c8d8505c9127e3168015012e16841158337035a262c3cb8cc4866f00042d0944b00b6258a13fc96f0631082e2448a668333059c12f85f911c5005604b801501ce03a403f819906fa18b413f831304160da41ae839505fa) (q (ReplayFast.packedGroup 6 0x1e2c1c741c983922ae451a41c9946a1c8439381c9095a35c251ac62d129208f412e93bd24ce52c4508cabd175d219e0628866941b005438346298c521bd439849f99bb61c1a4fbc0c50ec522de68b854e900b20143bd877d18fd201666887831905055e0ab8a948f8b099c61f8262833f067c11d465188c60aaa1b3c04f0066164471a85b1107e4d0c97f83671e3a1fc432881eb140e39921efc8b707fe421484c8405213e3f14402809302b61f142f586c70a4e0f7a45bd55920e51afe02880310d7e081c45b8165031a07ac3f287791e363a8a4fac423000927c615b808c8d7b0c64119444b8d7a112a4e5c74309f126ae2e584f68fef4aac3fb8b469337125427c49958eb6379c6bd496b92d62de24c6c6230e6d1bdea8e89f48c83190437b497f93ee28424b7d53b04b51b6604d89070db21c1a466c493011121c624984f88abb16842ae8a348d0f05dc343833c901f2fac6f68f831b6642ba07ec0fd1329201e7c682bf1ee51f560d9823c8f3b591c25144579bd6115a3c6c0372a0e056a3a6c1152bb51b5ea0d88e68d9b34fc26545c39a120e9e36794ec873f1224995420f8bc24d341d04197808a124ca144111874e00ec04987d50f5a1ebc3c6879502210236878839f22e616647088ded0fda1ecc423808d231610047f788cd22f2461436380dd0f3a11c423f81871f0245ec8c19051022f0104934408d811a42b41cf91731c221fa495a87ed108e1ecc3f287f1250237b401f81172312170c7f7918510e21e74238847f21a245ec8c190510406028c366861307be192c2af86d7032e14ac8b4874d015a001c10782691b522c345cf474d811a42b406e82911f0251846bb91748daf38443f687b3007e166405793f10522001c0ae46cd9cde1c542979169015e03747c080411cea0f9493445c3873e45cc08b9189011a42b470887e9256a16648bc92bd0fda1ecc3f292850fe23fbc4668d5707da0a447c0840928c24c4c8ba439f880a0ffc7f7918b22f2461414ac15b0b2617ac04986c70fca0f7c9429472822f55648b9840507fe462c7f791790ca61f3a046d0f1022e462404680d5052a194c8c58fef01ba3e0402e840522e637b48c2847f2896414214ac1172312163414a91731c221fb4423808d01aa0e7c9b6896e873f045c8c4829522e638443f688471c6a3e0214ac295080a462a14ac29507fe45e42f583731fdd0a5608b91890b1a387c8b9408d822e462487885c323160a547c082091ce239b4041822b22be3fbc329858d006e3424a9e85cf06e61fb43f486d70d9a179c2f487b3101e1d34056839f100e023413c45c3aab2263214ace6f00da0a5408b823d0366462487887a522ea39fc3f3927b0fd24ad440785c323163b742af95048b8708f42e1826913f2189c58745c3852e192c10a4295822e462487887a522ea39fc3f4880f00da2d142e182690ab20a541cf8385231628542bf93b904ba2e348b44117a1e23fbc19881171f0123364668fee866308bc0414075894e014445b833100e906362c6818d1cfd045e08b8ce6919b1f548bc4117822e25fc8c580dd119a1e9c3d887d5080645e208bc97f2316037408b898d880a45ca08bc5991bda553c22d8117030e0224828497f81ba00c42c9815b0fda1ecc0568007116d25be9a3905092b308ac041492583261b1a2e7c15b06e61f9c2af85ce869b2f2c1a6892291e749f4722844e8ed71dac50646f78dee4f1a472cae115f6313a464cb852d6513ce18f84f2918b50cc27496028dbb1df436e48438852210a453c9e32da5210e9a68793810e0e82279cabd2c9e13cc010460f8b26183a3b6c84307751da6472899b11e51c1e11a80828dd7171472246c7806e5464695465f806e00c47a246198f124d7a30ac1b3063d174e6a680828abb1e142ce87210c32197c3c98ad088bf4ac4a57944c886f45946504271841209c2136cccf086e32020d6c25103fa06b404180eb25520304061854f0aba0404136845e8abb0da4092445f978a043c17e842908b22a540998bc0835b06b404192a8835b2a545e28429178e1dfc08782fd02662f0412881ad024a342c080826d96ae0c6a0d6c16704a207f41be826d0359116622c877f2b6511665ec877917b509be24494de84db020c12881fd02423184075425184de09b412888ef04ce0f5e1ae89fe84df0df4020926703fa4aa40068429062606cc13783e727320f5a137d2a906fa10a497887870e461574381823684db0114214801484a310a402281d7802a12ba0e8c28f135623249c841758b2e16648d3410584c6099c1288370813710a46a08e390ed2020c117807d00fe08c407380e9084a4c4c0ba826303ae02840518a812a6e241c01486c714d229b4082851b09ee0744a57809a83af05d42128005080d07462148e39253e219c3a993b12d6905d62148c6b0b76100404180e7084a4c4c00280e91a8238e411782310c5a07440ba84f91bba25640eb95a7118a229c570830f1971075e07480e7010601f403f8deb0a3214543a788c5276209b20bac1d1085231ac2dd8401084a4c4c00280e71a82020c03e807f08b637b40ba86eb28fa117ca46825d058647620bac425000a020c316842901ce3a3c2cd931301d21da403f823104de1094002845b010637b40ba862d0802039c07484291a8238e403e807f04be116427b81d7014a25bc48385d328f2) (ReplayFast.packedGroup 6 0x2eca426cbb317922f144ce86b7152906b69de8083035a2132376c47f0dd907964a981e4946b12449ed4183858e0f7a069c37d0306007c0694a19a06a40fc7aa88750d7d079658d8bc9142a2f1c5e08a9529b207945664a0d86fa178c12d41d986fa0762505c00f003e02c2324c00f0c9127ce1b1824b04c126ce1be8955018a3cec03f8d4d042a0c6448387cd14d926c61b1833c93330c44b4b49738852191c55d8973013608d2341c61b0c4218f44aa824b276e4adc0e782170b060ebc34186fe884f03144aa811b0426109c126929f0d5225ca4bbc2130236093462a48e391c60dc2324c01f0c9102c60588998839714b40e5495b8626375a49ec6252966238e1be86250f0a2e0c33546f58b3e53e441785d50852000432587090dea1e1439a83652472098c4698b930bca183a469c37d0b3e49b45b0800f0c7a5aca465c37d095a0ed411d48c9877e126236bc6d704cd22c62af87f28ddb11f41ef46d7880a326203ac03100e9149e29386ed106622fc98b433d84960cf40e786d6913f092c12f48758b2616348a647cb823a29e21bec37d0f9520be1188aa88f975584a788e2a8707061c044437d87060df400e479388521e4a040c09b01011dce997881a8ee3172c60c4077891638a2017c02f02a201da3b5c1931f5519d602786cf1d024c8c33a472f86d60c7a08fcf3d023d1bce3348663132d1b8643a8a188d2b194c06e8baa8ce33fa40a88f468ca3101c2118a8088c71944231848108d2488a32ec8af116221ac23f922c8be3162c9f9420b80a2082a0f4c89903d109de31982768bdf3d9487a90f72202256c71a4403a07a2bcc81c94dd07be1dac1d4815519f240fc7d890230b62165c337865d2082100c81b85ef0be20974815465d8376190e1ff90368a7b160c37a853d0e69006e00b801a8c6f080c46446358b224af22eec0111361078e2c081e289931994264415f870a057a1d5c529075517061b08e0a8a731b042e0452180c2177207ac42901e9139e1138575040215a43218220833313540cc44b582321a52225c203174507761b481dc87c714e44a043818e521bca00dc01b105d0cee5218a0a8503550c14043038406238a0f1c575089506ae6c08b46819705e463793d127460fcc2118cd70eb62df40be8ccf0eea1094216844101962954660842103e60f1425a8ae88197071c9e680ca818f55647f9401d803a0a9400e815f08521e8c52e834703560bec1b783632d0e31340878acf03de321462986ef085232043b981f91906159c40c80c70c6e3c1444f812300da27ca0d5c34702be2b3c5a781ab190a0d94629816b0606515496a8893003a057c56781e30852320497696868607057c5a7801d0852324c5678c812d0e1dfc290852b18fa31e4641856706062604619943d026631ea181c01d0852057c5a781ab190a5a1c2908c7d0df2560c6d785128357057c5a7801d085206ac296968683570074214815f159e320cb43834711d9057e00e8429035630a40af967b06220d5c9f39686835700742148303035620e444c89c52cbd06ae00e842914ba1e8c0d5968302be59ec18896852c490c0e00e842902be5a1ca4f84e92cf106ae0fc82fb06de06aa17dcd4d24cd0a96214826701ea097a0afcaa7051e2ba200ec01d18fe4c1c3bd8a3f03e62c3c4d9932f0c4e0bec2b38819054a50cc642889511261e14a3287cb11b24b543358b4f1926057c370881d01ba0d1c9fb42a5803a4c1c51f8c7f03e60bec40c89d3169e0a941818c32803b4d4c0fa9307061a0e041f18a5906ae1a4c27388152aea20e419d8a51113225dc526801d11da0bea00ec441260e14b4a578a05146e37a409a874f003a28ba1f1c38128ca0f8c5024381851a0e04607946516520f8e1aa865c8703139c41c8899234613a417d42a78c4e2fc2152c709161e24f41538347003a0a945ca42a7961e0a9c3778c5306c60074152c62705490a9e9838c7f2a2e28fc0f98bf90ee21c24587943f128a108c63b801d0c6a510c3a783e3274d0a9692582a5054e357a00ec3810e124c1c58789b3265e00043388a3f18fe24fc0f985670e5e2e540a6833b0d8a4acc18b89450dce0074303866b0bae17541d7472f947e31fc0f98709260e1fd463c872f128a545caf1472f947e31fc0f993070ee205e40a6833b287a110440c95c70a2a06841f184130e8e510c63b4671a60e4d4c1ab865daba20bea29dcde914a10eae0f784e507550dfe5f8842900021e14397869b04190d66022848d26c905ce48d831881eb18b420280151196499c1ac80c5035e2b24125825d080a05cc07a89df06fe234c109828722a6140c0448d330ce214ec967865c91970d6404d8083080a0054ada837f84ba0d6407a824b11950d66316837f080a097410a817301ea4ef455e8671277a26f41ac8b148ce3464c8c6891d23310dfe10a825d02e603d42fc837f04b6345c281437f842a09740b980f506fe0e3c07380e90c5e140a1c7c23d0393166c0cacc1d047906460ca86711ffa064482d4143828613da0b9c25d039203141c181f904063cec12680830d520cfc0b941c98bf234a412e94b081eb03d40e4427d840652bca9a8b508393072404d8405141903d607a862d28b903d612e81c9010608ac9de820901ea18b41c7827d0f1612ca1c7c6790aea09740e4808304564ef410480f50b4218b42fc8203084a)))) (q (q (ReplayFast.packedGroup 6 0xffca6b856d1cce38f476943cd81223aa42358406873f1c3c2c7839f1b761c3c01b94f31a86056c25c85450a8601441e9855f14850e7e1ff8545073e0f1e71e8dc4873f011459294d70ada15c41cf84bf0a8a00dc71e8ef70d9237e41e683c71a910f3608b805d1a4e4db46ba86d88543024437285450a820a8476483cd08b63cbc2408ddf07fe2c9477e8f3901264ab41f543d9812615142a08f790eb90f3604882a11d920ffc77e83d90b3e3ce468483cd0fc90f66049809105423b2437285450a820fac42e87991112490478792d71bbe1d7479743cda50a465a150c0910dca165401c82a11e3e11dc3cd80991e723bf41ec8ee1079a490c78743d981221b943cd8f3908ee150c29f8e27107e2114425887d02de13ac6ae86d302aa3a221e6c5450a8216f420983d91952110465242a18dca165404883cd1dc20a84787846b1dfa4b4c04c446b8976104c4c242a181221b9423592410f3221141508f2e879b02444268f390dca15142a085430a7e3cbc150847d107e2114425888902de0f342998d5d0092064c04d944b1bbd213601c86e501224b4c426479b88ee1e6a42fc84f10b610048cb8eae90af38046a9479b8a8614fc3cd475d8a8214fc8244091880a024204cd19710ae3a62048c0990dca02442008eaf232e217c43040918132024437280390b2a0eec42f8848813302446f68d7e81231b943ae80911afe116c75e848108ce36ec04c8eb290bf1fbc2cb8d2a813304042008eaf0126465c43087b50de238046a1409188ee11f423584831e2e3654784803908023bc40488e1d04ba0b3474f40918a8a024404c88610f6a544c3788187022e354a426ce270f231e441e5479b8f36389a3aec6e512920b1c716472b8a8214fc5a58cf68deb150429f8530890711f42418dd48dcb1b9479f84051d9a10046d38f030b324a6a31ad1e510be18d20b7c5450a8605ba372c6e52ab23b32372cda707fe3ccc14a8f028d9316bc2a2854300ae081c25c83d28c8b26f4063c0c7096a0374aac91a5233613d62c996bc896b55647c1446f81362b24364444d802a099a0d3c1a7177d0aa6014844d03ed08560d98232834f301410a895f05520e141a381a705f7227c0ac41a7818a07e42bf82fb034d0aa660280c512be0aa40fc82fb08de3132154c215180a0aa41c2821306322394453838504260c6404488e5018a1d8c4f184f920b21d74167867f23950aa64af8215180a12d494f87610c920e1418c864522ca23944f184f9055213d4acd807f246e1b94a0f8af916e233fc16e8cf089eb167446942a9a53e1d8432480c508521d8cafc959b00fe1aa41548d46896b3014062929f12e60a0a10acc0518f207f4062821508df142402080ea842b31e49548c79010620ac57086f5042a4dfc25a421598f203140fe895f15c24b44041882b08de01f404d86f511de1a8c2148959042a12bc94f86491ad21cac3b0884d01da13d4b27917e921b13e481d48d38852234a37ac42911de1a8c1ef890d150e0bf437a4a8791ae03d44f184f9255240ec04d95f4921b341468146f59d261bd2469c09b0366178237ac0c5035e13e404d903b20b22524afa455d8e5a059c2ae4641a2663f8489d92af21dd183e307890c817f18b4543878504ce1c8c256859f00ee108c1318c8706ca177c46980bf26962e4c32080e10332007437a9142950f1c0c1334a438b264e841034463a2863f6c89f8295225d0b961728a432072119c1ef42ab8556118c54383de94f32ddc11a40e381c60f7c536c2bd0119038e15f80e294bb0374478476b9ebe1dac7a842ab88c60aac1ef8467210d290e1728469090244f2314c1150dad0df61be86288a7b0df429e46f386fa1bca3eac37d0fa918561be86148abb0df42ae43e586fa0f922f1c37d0bc51b361be86cc83670df40d9454786fa151a025c37d009508661be821886670df419949c186fa2cf24d4c37d1739265e1be89a888df0df4237498386fa2dfa0d3c37d034d25d61be8d8887c70df41f1494186fa2f3248bc37d16c10e061be8380920f0df45c3444b86fa112a474c37d128122b61be8a98810b0df404245fb86fa17ea2ffc37d0bfd21361be8bd6907b0df4483473186fa1cc2381c37d0e051c761be89748e370df4474470b86fa265a364c37d130519de1be88ac8c5f0df433b45b386fa20f22b0c37d0c5d154e1be85b2848f0df4123454b86fa152a2a4c37d0a91142e1be850a8a130df4284450586fa141226dc37d09b5135e1be84d6896f0df425b44b386fa12ca258c37d096104ae1be812a895b0df4256443586fa10d2218c37d086104261be810887930df41e4437986fa0de219fc37d067d0c5e1be831683bf0df40ef452586fa245a28ec4870ac10dde3e9844115e10d361be842900024b0c1e48b9284af147474a852519f614b467b41ad978a2f2c5e3834d035a28540f982570d922eb41bb855325d90dde1af83768d93095c5e281ad142a07cc1a68bcb0d92291c4e046c997922f1444988bf0dde2f1c1b4869306ee0d4498143778a3e0b645e14257835a28541a68bc9178e2f2c5e282570a7e2c6c5a98e631122224c45f8553175a0ddc37783530e3a1c6c364870a8aa7259c968835d0d6a2e5a0d6cbc917962f1454a81ad13a62c6a0d6c34d06d206b21a6cbcb178a2ecc4268a47157a56a458d834d0292154c00e434d869a) (q (ReplayFast.packedGroup 6 0x10942118b0306a629846878607188624d464741d3891e19f49884117822e377a0b7c5410a7e3bc46e290891dcd045e79783d91df904062a1853f197e040408b8dbb007a074c0b78ebc84872d8c08e8cb483a7045c04885450a8214fc0e98cc7195626b49c5817908260f542fb840683a7045c75481011b0a00f404885450a8214fc6638cab135a4e2c0bc82430b4216740e98ec884870fec2b9853914ee121c27c4117820202442a285410a8614fc2d2811707fe331c6558cbf135a4e2c0bc83fb108206a41ea8d4e822f00f42a2840507fe090c0168331022e064c7978ef117a638fa198c3ff080a15146ea8ddf1b8a465c42e87991112045c19883c70a5e164c71e4331812216942a085430a7e116c24585311b961c2421c866d0d41090e1ff80910b4a15042a1853f048634e46ea8dc529aa39f48cb845b1b9621743cc8889087214c43368aee84870ffc048824329aa05bc6a942438122116c245811703263c24778937d1fd505be0c981178a7e2d8a080c03d01220404a7c81170a8a14fc20384131955045e04885a129f200dc08b864b0cca152430d8c6f1d86160c2c685a92a5e342208bc09129f23af412185410a7e024c8cb88610f6a16ac0568e9104ba383471884df0522333a080c091020253e475441018202045c0b788550fde056c42f8ec882df0f340b78df30662350a121c4011d5d074e76183cb10aa1fbc2c38d2a822f040476183cb109e216c8cb8eaf109622ac2d7840125fa3b22080d4f9012100f6048803d1ac60404a7c8d7e82030d6408b8d830486362c0e9810109aa0ecc01e8d63012215142a085431b7220fc942886d1bc610e421d8d730aca00246ac8acb07e252bc94e8d870826338a1acc1d3078d090e048803d1ac6123c0e985410a7e5384044802b030e16641dd884511123654219853483a7074c08041178202045c0e9c4711b29045e08b884b107e36e208bc03d1ac60f340b783cb1ace34d46c78d9a820336440808da10b22024401e8d63092a045c2a98d9b1ada194c0e98ca30795074e6c881d31a6a35b40808da1012200f46b18495022e154c6cd86530c6a361c6ca85451b0649cc02f841308ca512c2148ce083a73644048803d1ac6125408b85531b3604046d0868d1c6a0d9c41f8d6710964a140b791e51b06396c6c341178e12045c2a0853f1b7221140e98d94822f045c048867d0485045e01e8d630122045c5e88d9a822f045c121cd8b08ca365208bc709020236842c8803d1ac6150429f8e671b0636541e588511096222441f853711c2061c08b8d34820300f46b180910b42040412187210e5a1c9c6ca816708ca362caa4867d1cce12f46c1853d095a0ed46cd8d670b160f3494184011b0d090e08080910b4200f46b184951b2a1194a878d8a820302442d08101048600f46b18091092a543a121c101080200f46b180912a9212ec6c184950a8214fc384872b1b2a045c2988d3506b22212080c0910b4200f46b184950a82362c6dc883f10da378ca2f8d72807b02442a285410202116c1cf8d7f007a102c6d084011b0e090c6c884871b163fac437879910b621141f4855b0775090e2058da1073e35fc080845b1b2a043c04884d5093619f4121884511121bd4384945c88170e7c6bf803d0202116c04885430a7e0ef441f884510da21f47f58d8b090e3644276810108b60e7c6bf803d077a15046ca853f108a222408a853287a7162c1dd439f8202116c048848b1b163fac437885b07fe361c8f284051b4104060488d950202366c2a987090aba36841cf8d7f07fe361c2c9860d0c9630821cfc5410a7e11fc01e859115b904066ca839f1b060f4c6bf847f02010f4e048854529aa34d420283ff1d0a36846c3884f10b647921cfc39f1b2a02441e3846908fe362c6bf867d09764bbc51a439f9b22365423a83c682031e4475040918202365408083d31ac602446d0839f0dca12047ab83ff1b0d0f4e08083d31b1602446d086e519ba36521e9c101073e123402280911b421b942a0853f07fe361c6ca91e50e1e217444482bf0a6e35cc0c3840a873f04046bf86e50202365423e803f0dca165408080911b4236543b6923e86b3212c0b742a1a52a4792080c6e50542163c0808359007247ec1dd8845111248fc784810106b21b941cf82a0878f14fc65a439f8072163c1dd8845111248fc41f9281059a0afc74f8e6124fa1a7c19094fd1c390d6637282cf0dca0a840808359078e0ffc778923f1116234444488b90e1e0f4c6e2848d164a0e7c77b8eed13b21a621e9c35902020a8437283d31dce49044378887247e3bc21e9c3ff078f1b9415083c706b23abc080933d07e6151429f89850882337a1e3ceb319ba3af21acc1010dca0a842a283ed10ba222491f8ebd0a8a0fb442e8889247e1e649208f090a8a0fb443087b5006e0b3ca898dd5030e0d62080c2a10dca15141e38101248a3af41ff8ef10b1e4a621e6c5450a864cb2080c3cd078e116c37282a10b1e3af4241803923f63c24080885700724a6c1dc8ef1107e11ac425816f1db509262a0853f04920fcc66343cd8dca1a5c15086e50b1e0f1c2a283ff1c7a3bc21e3c45b0dca0a842c785450e1e11f42338481078e0e7c75983ff1c7a3b9a1e3c47308fa1c3c2c785451d6e0ffc71e8eec873f0a84372870f0b1e15141cf83cd07a60ffc1e343d38a8a) (ReplayFast.packedGroup 6 0x544a234d5091e863d4c2c789e1117a1fbca984467a72e11a421485d50bae119c00083ff011e294428f8a5288d31994214800117722962233c5d70baa10a400083e3890a49b400886690cc60f8c474850b0f6e12f4287446588ce11a41ef44338852000432580dd22a20dcc2f2843306451156020944b07ca049221dc6630cd227d42eb86650baa098c27b84178846105a21acc8b0a0910ce21a8582882f112c203440b8f7e038a0c1c2c503050246048801a87e3006c301826287b3013411441e38bae321c03481e30cca1754214800109f212545dc826304ce10a400084f70286159c13182670f120d7468b85db12824aac4f4890483c701a4a8485d7190e26f4034866504c613e499780692a12175c33285d5092a101c32893390cd210d40f184f6818f00744de406980d22c942eb8c87018e278c5c040c78bae321c03483d90cca098c0638ab687b3272404440c78cca099c0348b250bae321c10983d9003a027eb27899e80d3027c2eb8c87045e19942ea826304ce031c03483ff0c8901a6a1d83f100d1031e06380450846102c1f4948d1bb604f2063c9bd29f6031a205c26701fa04940b489c9034a01a41f4891b0961027e2eb8c87045e19942ea8263047e159c7078347139210a46eb835d07e223aca46809f120a0d043bb863f0a5a2f544768ac2813f352c0e18e0f139210a400082131b521edc3aa809e87f73d347cd8fa7052a3e921f8c3d91392352c1ae81c5038e345c0268b590ec625ba034c429000250ec6ed80690c760f64a8e8b39049e092c2e588e287b34a7434f92aa879b267caac8f9123ea15dc27a91e28287068c0d283cd0c5e178c126814304510f360d181a50c5e272a146cc9b051a29ba1e3c4b326710d862ce884285d319a448b42e7803e1cd2102d2490e8105be00f82a481a70ba41788232803f0f341ec80d30d3a167400f836705e20ba41a3836b2c9e05ba069c01f06ce0bc417483d90e5a0d1c10280d308521c0ca46836b02df1c1c11c860a803f1cb40b780d307b219fca3c82e70d3a115409383650566007cb2e42e78e5a05bc06982058cfe1a941ea83651ab231420b7c3d90e5219fc391816f040a0d943b082b30032040c112836b1c99081633f8205018a0f1c63884f303fa0d84456416f8cfe51e41f8816f05ce20f20b7c3f100fe1ca4afb83d908521c0c396867f040a56d401183fb10821a742d288a708aa50a40b788e487f710a4b6f43f188521c0c11e84290e065b221ecc3d5253a0d9493e43d58cfe0f542d284910d490f5639684070e520f3433f820509ee13e43628cef0d3a0d9c2fd8b36879b0d94a8140d38cfe0d941598011146a034c33f8365055e0f341b382f10e521c8c2a383d928ca0f54157927d253a08e4524836b03fe2af4456841707d10f5633f8365055e0f341b382f10e521c8c2a383d90e0d034e33f8365055e0f341b382f10b4a1ca43918205125a0f54a32886501a60dac0ff43cd87aa0f321f4d1c523923fec14a91b487b30f542d287290e46135a1eac67f06ca16943948723040a2cbc1b382af0d860bc41028b2f0a8e0acc33585df09fe08ca1e6c67f0b4a0814420842a876b37b47b34225876a08921e5c4d517110f1e134895f17090eee55e8a8c83b3076411a43b9846a08f402e8144876743bc15e9040807b00f4a6440d9807a03620e0c03d03810ebe01e88d4873f00f445143678e521c8c18b4359847a209c11b43398632265a198c66517710a8613d896e813b02743178236813b566cb0481df013a2d02124c7dd16e9074e02d944a82df0ce43928bf6822f474415f915c820321ac457865d0dda423a031c06319a62d8c2978cb480c734c45838cba800717ac2c987f30c223e3c45988bd09fa000a00dc59d0966160a00bc6630cd2181c21193d709820c5c98f8017194216f400d84290002101c2cf83af27da098a00dc6630cd21f7458484131cb6005c03193d71942006c26083170bf61ef4a5793ac813308e45de40918bca1fca01ec1010b320264048803d1b8e040204cce1102010246080811703a611fc2368f171e12026476d809105423ca2048c10103a611fc2368f0902de02420e9c11703a604046ea8dd108ca372c04c8dbf054209246ec409988d60262150c1010b1600f401c87910771092604881d3020237542328dcb02df19f43af411783a605bc080409983a6040404c811702df11e42388dd4822f00f408b9197250a20fc4e78100822f026426a81d3020200f42a0853f1de2371412481930a6622243e0409983a600f408080910a8214fc04c8ef11b8a3bb40c9847f02de14cc44488451d42392c77b8efd0cca157428e409983a600f408080390122465c42e888906620a8408b80990cca0d4e2ae8ab88133040401e80990b16074c794875d1bb10cc601e9197250a20fc0e9810108b60cc41a98dd90b164a6a1a9c10107660d4c048433188b604041d9809108fe0cc479483538aa6157420343318202162c9a3424983a604046e284791dd9074e0e9809106a6092408083b30b6a101a0e9c09106a619f4198932b267a092408083b30a8a14fc37c84070b42074c393861d02ce1cc44208caa86a7092499e833102020ecc0488ef50a26101c33d8ddc86634cf41248101076602443a585430a7e123c24a873f1dea144c28a8b7d0eb21d3c0e181cd0fa626145bd8d1118ce))) (q (ReplayFast.packedGroup 6 0x2e4200dc01700924cbc332826304ce0144027800300d2175c2ea84290002006c205864922ca093c20386510b0619a414583d48037005c024866504c6099c027801a80a3013c00b8665085200045928497008a0cc4024932f04ce098c02880b1049604841b840518cca098c2148017008a013c02881ff009a0de4211887680a319941338017008a03f41a3826300062c9402484290002125c198804f00d217542e6864b030e0d8c0d29535084627d4123823307f642f417e803100a2405480c880920350146214864b01ba02bc3d78795101a01cc14c8297283e0a341958a70809f000c00b80690bae1754332842900021e24211805100d608c418980bf164a0f0424b83ff05aa0fec0188789085237c4133826306ba0134092839307ba0cfc43b8269009e037428340bf80d608c43c486650846005c2ea80031be20134088406b8006005c03484290466272464a40518092005a00dc3710496007200bc01703c6199400185d50bae4cbc02886690e3a101c99c8262802f005c001805100361274332826704c61a7c3b3401780a2078c001801b093a523422285d70baa10a4000932f0cd212dc2c181810cca0b544fa82630c02094c18b815d0d8a01ac16b89c9002d01ae0f1800300a2006c24e948d265e19a42eb85d50852000425b85830cca098c3008317098a1b1422289f502ba0f04616802914d2094c0c082d5045a01ac0e781c70352005e3aa80168037078c1ff89f500a20f042118669265e175c2ea80030cca10a4000801b09160b0ca4695ed0c0a09543eb8ddb017e08ca161c66913ea17540f1932f0852000400d9239280a17540f1932f0852000400d85e500061994325870917d20b9c307405183c64cbc2eb85d500061994214800100a20ba4198411187ba0f32028c66913c610a4000864b0aa604440288b05036212dc2c185e51142184445e87ef1c22056c80240518c96108c02841118c96108c161805193ea0ffc936923907f600341ee83392032424c90b920b01ba014408843398fe617ac90c880924250b0e334843283c70b0c001948d0bae175433284290002078c33486630846098c133844b017e523419183390d3e4a7205fc01b280a02fc20341e38c9619942eb85d508520004334866303c6160c2f2843b06e60b1482043738c9619942eb85d508520004334866303c6160c2f2843b06e60b147d843738bca192c1b9443b9f9e0dcc8814435830a077a161c003207619948a1864b00760b0c32586650006450c2ea85d71fb610a400083730bca160c33f87a0886710a4000864b1bda40148fa91f3006e0dcc40485e5003647da205c26707e3098c1b1935c8673244c52087be856f322c1b8404980920adca4680030cca192c8a18f6b133e00c4a7c82c3a28a202489f42b78092000c2eb8231291a43f416382b7058645148749109031f007c3cb40498006175c33284290002192c02491430b26063c3f986111ed622f411887ef21fa3844163911929f245120c7c5e50bd617b42e5912f2196028c4cf92d7008a3062024c18f0bae199419c804887c7108c98f404993c60f8c2ea86650006063c20584cf0ea2108c1ee8019009200349898761253a116c5ac9257024a5194385806f1ad601544a3803107e1102e0e681c50846091a1f1c18f0cca10a400083e3081629a402284068817000c2148423031e175c33285d500020ce4af686cd04aa18121f8c2950c810f8e3328003031e13342eb8339a5ae101a0c7c00300d2175c33285d508520f8c21b89e304c6099c99c86032a6a36a45ac8b2b031e07140e9833887c7000c2eb85d5085200041f193390c061b3422189e287c7199413142d7956e102a0f1c4b30751013e7e590191e9a402c2c9804f12d1057618b80d30869005e7a587170a0d002e134801c800755640018665002e05740f1800b11fd078e00b86650006057483882cf23fd05763328017000610ec7ca8031223e13e427b899b08b612242528b0523fe47bc103866f0fca1fb443687b3087a002437890068007005c21d86650c960fc458282d703c60e8427c84f708b61224252843323f23e5c85d800300621fcc027928723d2157c2f687e50fd2057486e87f1256a09a4a2d83e31b5255b2219c64b08663e4c8f687f30cde4a1c2f687ed21b621cc21c84fb0ca110ce71b880887c7184c1f191f92572476a16bc665085200041f882d7265e005c2eb85d5080e19a427c871b0b06220c2fd43f185ae4cbc00b86650baa10a400084070cd20fc216bc01708763d9c01885932236175421480010c961fcc10386690cc617943f4801b05ad0f5625b8a328017002c1ea84c887c71c3c38a91dc85af4ad44f09120812300c451e401785ae10ec32583e30cd2198c1ff801701223d3c3e78f9c812317543258433104210a4000864b01224872219c821201e44c490180dd00a2289a1f1c2d72a1219941f182cf212d0f8e16b866509f2124491942d785ae0b3c2eb85d5085200041f186650852000416b868d177211a423395090bae17541ff808f086640e4820879f206d10ce2ea85d70852000404786650d1a2ee4a8480dd1f863eec3cf8fb885af13e41ff849108d2119ca8485d70cca175432586690cc610cc16b8821202111a69cb9509087619942348f5f059e3eba234c64b08764e5c234846b1b3e2782235c29507fe3e7a0a5c14b0f5a) (q (ReplayFast.packedGroup 6 0x23bc1ea83ed06420a941b4877706262c6a1f6c2a506ba0da45a443d591de0f541f183e986ba0a921f1cac318be274c62e43d591de0f54189952712110f56190818711de27fa1e9c16b27550f1e71c936a875f2f149308bca870f29e4043437f8b26173a1b9c04325ce4a9428d401b80be006a1b0c42b07ea108219cc67f003e1a9a123c59f048d0cc611e80030b3a309203bc5a500ed0c161e986cf1c09091e2de828a833f091c5ae419d94ae33541498c8282eb13e44f1808482770224571825481f70afc8774085810a03ec8e440858c0e02145c040fb9702181c1ff83e8810b10148e4407b8b7e094a03ac5bf00cf167c145406580ca019c0e282ef0b7e075404282b10ada067a033c13b0c2e0194117818b0226201c07180fb0b7e019c03a9589291605d4b5e91b080eb038c5db807b23625af42c2817500ea4b5c8e1407b81f601ec6ed854d2386191c05e80b1008a2d52033c61700ca08bc403819d005a062c08980e30b7e165c15f82070fda211cb5e915729162edc5a68b550b3e4b5c022830500ce25dc2a643058c2e019411781c5039a265c1828a6513b90c1607180fb016206de0228143aab22d52089c807036e0374089413b8b3a01940018c1a80cb04ec2df8065044e0bbc30b81d5038a050c18282551b5a0af40418f7301d63f9406e8a1702322792182c08905eb519435141438b7e04ec032822705de185c0a180e2827716fc032822705de04ec9d4861708b637dc0718ded16aa124c2cf8045004257f4689414380ca4ea430b80890bc2050c01042f1834606940ef42e98ae615ac14542e7a7c2109a0ddc4ad0515054e7b981531ef503ce04180f329ba3f8c0378197059e3ec2079cfd51fb603cc2028fe107fe06ea079c22b1f8e3f341738fb1059e3f8ca6a8e7d08b603cc7ec42e7a9f201ba0ddc82f1fbe3f542d78fd71fba0b9c7d894f91fc63c340dd8fd885cf3f6c7ea8fd71fba0b2c1678fd11fc639f433f891328f23f6428a85ac85af101417392e7080a022c06a878d05ad0b9e04582d7105e0e1c1ff8fd71fba0b9c7d895310fca1fa494292b507de4a3c27e870f1fb239f47f142e79b2e020c6fe8fe304563f1c4178fdf0b6212347ec81bb07fe3f5a16bd2e701aa20bc7f0887518d10b5623292270902422a120d05d059e475a11cc1b30471078e16389f08363166c11e419f800617620c4c42903124d14433411f8f661f0c0c9811e80a34b0c37c8650804319a400180830006067c332863d00424adc98e89a116da4aaca4683cc804310a401080d10a420e82010c003025a4d342df8051033e108c4a98021150a539c1138241009901460cf80030362078c02883a10b7e0b540e389291a964aac0018abd041e0084251964e85ab067c0f1863d276e000c401893b0602038a0f1c00306c106c60cf8665000618f421480010b3e2db40f18d611de6177c131828905ea16ec256824b039e071c1ff8d4b157e038c1b389070916250a0cfc0030c7a06c43df8019193e067a0d8c0030f560e8400186650c7a4d345b682ef05e2167418b81b1049624ac13041b1928224ec26d927d03621ba4b2780210ce62a5a0a1c665000610a400084f709f20b540969379269a16fc5b6859d080e19441338de90286514216ac1cf1761090626a842319421994001948d1236242c67e84d5000610a400089e3291a177c2f9859f0482194214cc4cf0996050498f414b8b261b1a06fc2d5052e0ffca6a845b1cfa101412a803b0296164ca9887e50fd24a1495a80df1ffa3fdc7e78ff908a62c8420480051ffd037e12a840505aa0a5c73e94d508b60ffc01d814b0b26037ca9887e9256a1fb43d987e5250a0a648db88f101aa4b9a14cc593052a0fb495e90ff0812194c00291cc829740048dc91c1239e03c414c40df85aa0a5c73e94d508b60ffc0218a3504aa164c06f8ffd1fee3fe47fd8ff509fa129c3ef87e52a61037e16a82971cfa0ffc2c982550296037c36391b282970b5414b94d508b60ffc12a82cb057a00d42c980f105ae0b9c0a59159231e0ba4057950101aa435427f887885d31ecc3f6815a85cf1b1c8db42d784aa0af42d281910326063c8ae42d58d1a0a5c1678254858700d414cc19302950a5e20291d704aa47442c983ff23762494801428d90160eba12acfb520b6095482e85931a560a543f69057108e0ffc5b590548517176400185de84ab10144c44253a732000c9c342478232047453f4231a76210aa0f1c66504cd06a65a3821b0fed067e001879283030c1469b8be482bb000c311894f2b8a0dfa09ec0f52725044607f8f12817f000c11b406b884a27e2034c06b00d216e43a9809b08524f3c46985e118d64ec411996b700e61d849998ab712d901ce4ee802280d710a4b55406988525aa202cc4bf09e1014600187aa809f000c11e4049a91a246cacc892e803701642104017800610a40cf40038036000c00b80690cca013ca4689e30092014409e8b2d08160492028c017009e199400180690baa10dc2058423009a0f72024c00d07c6006c00b800300d2013c0208233009219949978263291a175c2ea891b06321e2420b404f8036005c2eb8003164a5234022848d00d2175433284290002099c21189f52bda08cc2e5819901fa30b41c982470fad006e332826300a2005c2eb85d500924cbc00d94650f0a345c2118407078e) (ReplayFast.packedGroup 6 0x129413f85ef003a1e8c9c9824f135509fe041953f135617944fb801d220643d468c88fa84bf1d4406842518ea203442b341ab8b961dc401284430355054e93e8a8881c7038c1638152849309a44af8c7106cd089612983e70b7616e41b34219957e0c74042420f8d7e444a008c33b00210796a4785230109078e1a783d280e30d6c0384091807e02420efc1ed133102060218080804b00942ee41dd8c3a0df20dbc1e316a906ae4aa8328830b020c0c2944b00ba08d464a944b07ca017c0e9804104de00042cd825f0bf229dc27b4185926a124c2d1415387be023415c80e2829f18944a7412385fa0dac1b48d208227013400688b681a30f549d8409f841202fa009c153002605440424013829e054a008cf9116223e5a006c0150082011400980d10226099c131800d030a2b643d48a8b1bda447c57a870f0222081411b80e11795003602280150226004c04f80d10022003411680031c72357c091827f08b636c2091c113002200340018e391abe03440228015095e2b646d8400d8026044c133809f001a0c6c077808904920bb204fc1ab0026044c00a80450022077400181b71c7202246af84af02460c6475f809e83bb00540228a47133d06de0d5811301a200440018e391abe116c00a80451b6106ae009811304ce098c00a804501a201040c289cd0112116c68f84c30d9e2f2411b81111b61062e1e487c4830b004c0898041095e36ac091c267008a0fc2089c185002503460098045126a266c00a8045001e267c08986a307ce501424780d10ec2048c4dc948d0c8e57b2091c0d10eb6099c08986a3091e003c5198efb16050346009826704c6011400a899b133e044c0c586a3091e00446aa802b024603420c5c6a3091e0e540cc40d187ce094c351845b09661a8418b833524ba13ec0684123802a0114009899b02260f9c12986a30246099c4cf818b06ba523436289ea8317010409ec359063d044e133826300260104007946501c20d94391872901120c7c34d869d02ba18dc26b835906cd004e0898041009e08cc0098011001e322c1568d5f042606aa089c041009e08f411985bf002a094c032404f802a01144a989bc80270104009820f002601042cd804f1849004e02280150c5a3724020823d1796004c007800d178a2d4c2948743177d0346261955921c6445c531889a80cb078c0c5401581a2007409e8015022603447564015802a010405f80d1063e04f200ac0d1027a01040228015089a01940db83a503ba45940ef85e10e0606cc21541df827a01046d541dd81a204f40db8ead022506de068801c835715ec64640d1827a044c022800f001a0c4c12881ab002a1134518806501c20e541ae80d12906286c11296b30bea151c3498f3103c9034609e8045035611341c98395002a044c1288011001e10ac10c80d122ca0bac0db81de835704f408983131d8206ac13380e107ad06de28881dc8357061409ec13d1bae4dfc0db81ab0c0e28e20d5c13d036e099c1ae8dd726fe27fa09ec1b7157a04f402080450c8a04f408980450b8a104c203413d8c5601040db8abd0226004c0068315027a267400e94090356108209ecabd213a10845a38b45027a267218ac6070742199c33086250c3614943738bb3152a2f2c2b18bc8841f166c10741b7808208f400182330b7e31ac0db41d799ae29641488c0e836f010411e81130466084c00782e9137200720c2c0451269044e08981d7036e06140228319126a1dca0ebc185008a113418c81d706d60d744f5428b8a56391a0dbc1850226000c0db822d14760ba402281850226000c00a800f0aa906de1288318830b044c0208045001a08cc11e85bf045206149548ab7036e52f432241b783620a2a0c2c113008208f400182330b7e01140328d7104a638e492b81850856101c1f981b6830b044c020823d000603840c241b78eaa045a089c11306364dfc1808dd71a41044e18a843502260e3c50741138082044c022840b0226098c1258267001a1ffc8b281b7088a1ca43918676888b004c007800d06e21d0c35141b78022044c131824b055a2afc0db443582260104022831507421ffc205cabf0c89044e18a840b085218843128041001a0e84113857524ae285455f86a10225102e4ce838f801a0074062838f01ea139c141438f862a2afc0208045071e1ffc322438f818a0104022800d1ad219120e4c42515010196020804503ae0e3c0e48064871f01140eb843508160e3a0ebc1d726fd10d61f684348817011422280150816112e4d7842a888b0104119821326fe007221ac04103910e3e020899d039315fc00e4065933a0104022843500ca099c22681c880cb010435e8435008a0e3c2058263034a068c13d806503bd10d60209490871f01040228015071d0196116946506c607541b881a50346077c020899d047a2adc0324185830a51940444185a8ca0034020823d046616fc1148011001e2adc1298d7100ca193c131827b085610d4953818503fe077a21ad46503fe50dc21a443d845a06cc129831907ce05bca51443ba11e0b3c916443791424fd4838847b23fd10ce01d8c30884f04244d4845703bd045e0f1811685f70d1c17d4421a91a13dc042441789f202121fdc33f0d5203aa1fac3d527790fa65a9897887ab0f5447783f506260fa41a043f587aa2f121f7c429199d0fb61b482a487ab))))) (q (q (q (ReplayFast.packedGroup 6 0x169c4fb4023810601f403f80e701d2008c1c6804b0d460f9ca0280a5040207640fb8425080e028c0508c41074a204a0fbc1d9014a2564100802300960e34041807d00fe039c07493b10e9e00a6212840701462a04014810903ed07660258262814b008c1c6809b08521c1c51880230d46012c1c6808300fa01fc0748203014a4b6c4eb8742814b039c07485610406026c38383d50632008ca02804b010601f403f82a5020a0e9415b80290606042435d404b80461684200808301362524a9f80f5071a01f403f80e701d21a8c1f3940528ba19f421282a907ba1584b2484f7014a29da011c1d9071e09444ac808302de23bc18c8f31054a1ca4391804b2d161a6c34e886701ce03a4a3285610e12026c27b891b08661e844f380230c1e1794496425183b20e3c34e869b01ce03a4a3285610106026c21484250ec60a941318235161a2aec06f825106cd07661c7869b0106026c4a481d8871f0e3c39682a4871f1094b459427010601fc9ed807d01ce03a420380a1161a098c3e68a8100520424093438d810601fc2d28425071a25641ea83ff08521e5c35083190f16160433c8d472dba2cec12685fe871b131c04185a51cfa537404d953f071a5014366438d8b4a020c03f807d01d253e404d953f25b639f41ff8b5129ba10142148797291a0e064f3896b15050df65b28a0505262d3a1a9c24b0e0905b61e387030bc205b413341b58efe18cc32d81b514550cee36e88df1b310cbe4a4826685870f549e7843c844b00341bc4081810205b411282668103167412985e1269a02041f3422d9eb20af47ba41438c661de432d40f1896a10141ff8f8b1f123d2414a8f84818f03c4161405180a20cec1b5822d063d0146197859f0ada0d4c02880c704260abc0a1406180c209fa063c33b0b3e0d4c1b580c680a317842cf859b00a2098a1a9c33b06d6159a19dc59b0e6d0cbe2cd83650e6d0ca655e84208103000c194838101010ca6001898d01061cbc1d041e382d60c2c0f3835502620a74170838d0e761cf441481e2861313fcacd42fba87227aa10bc21722c90ace5fc814918110aa603e807f0ba6039c19792e10862208a02fc3d50631012e02f804a853f1a4c5e44287a79e134a12ec35b0c51071e1b288e683070304b48416793c63792095c949020318b4080818302ce189c21281c702560e620e3c18302ce1094313812b07361d4c0e381c50306059c21280010c3e18ac31384ef045e0a245568bc71792291c12e897f151e0c24042422f968a1ffca1d8765253904ae095825c830704040c18627045e09762f08a47035a4502117c627084a15e42ba856902560e641cd81c5038e1d4429c84210362172417c830083632104277412b979209749bb8a4702562a6a0c1c62726fe10ac1fa835d1792291c095828682cf0404202862726fe10ac1188083035e4f3c3a89659125e0fa2080d37f0c5618b4313818302ce06c4a9f823500ba10142008101046210ac3a7839700fe039c4548561045d04060c1840502ce4dfc315862d084a00dcb24829f13c60404042843b15c20c3c45a422fac920a7c4f18257087506c60b386271c72060c04d816d06ba13fc01b82b301c5059e315861f0c4e060c0b38399038a06c40b6822f1c722ab43ab41b1880a4ef40c1862b0c5a1c1c02e944b053e140a0c1c1b10c4e06520b6c00306a503460c184f7061e334c1ea89b707ea03441a3874f26fe2da40b68115199a09540268d17001a0aa216accd309d20b5452c818305aa29642148cd309d232141888085063e1adca0f801d13660bea16acbcb19a613a416a8c850622271c66b8c85062213a435b941f003a0c561a3898b172a27cc9f1868285ab334c2748bcb12120c4c095418387aa04ae1878084807719a4332812b0c7a000c130824b00764e746438e6912ae1994130824b0cd218f401d939d190e000c73493ff0256276c00684231942060c6398a850635060e27b926927fa134a095c6f301031894133403b80060c7a01bc4ff08a9006e9738a088017006c18a808105e20c541ff8315001648cc810801b243e00dca25849301ce487c18a8043246600ec91384fd2042006c0c183c30ae22d4409581870d8d04ae09583df05aa064c5b7403b8016006c18a818300862bcc242856d0ae200ec213418381d2367201dd0212466006c073944b006f24941ef401b803600dc0c191d6806f006c1ef9021006e47fc91981930076055491a8d090fda1ecc1ff9513243d00de00d83df246611fc6f6401b80160064aac958923fd002e8a8800b062a00161ff859f000a4ca400d8080801700dc81092351a121f9c93d82f10016079472f806b241d002e01b8083204248d468487e50fe208ac1ea90c30652483c0059460865300dc1ea80830456039c03e8d69003900de81092351a121f9494280370abe16c42d790c3241e396c6ed921f00af10247104037a04248d468487e724f60bc401b83b70ba207943259021006e0edc68487ed108e1f943f8884b246225648618057241e4afc97384371b7247fa02bc05728c20f4413484e12b1d0c760f28bc8862b55648ff42f18b2629f2175c4291526045458a42b98e9a1f2a13fc2f10099097e2dd8d7083bb097c27b86c11ae21b043b0875103ba54fc4b2425f84be130427b425f84a24cfca058491092a097c21487030d3a1a6c3b0870909ee) (ReplayFast.packedGroup 6 0x3d6a017cb6316be0f3c5b3402d802600941ea8198804b0f54011848b0c29004e2128023085200b4042801303fa08c40758751291a278c49880c1018600944524013805a021421280130b8a246a009c013080a098a009c02d010a2064017823f005a10940fa87830026019c56f8aa7003a23f2033c02d080a008c13480c51e76019c0d38267068e0a2c53f406780464f3c101802d084a0f041df824f049a10842e581ab1bb61342009c02f040600b4042802309ca019c13481a707820efc127824b049a004c3b8842080271234245950b052e0954160801280cf00b4042802f09d21e0c0fa823f003a0e44418883725b2230c6068425004610a49fd8cad1426196c13985cd04120262017c23f005a1094033801d005d019e1f78c7f0046031407581e124ce3cec11f802d07fe2d8c12588f518b24e0c1a587e3198d00be2148ae718fe30246678cab04ea171a016c02d004608f4011802d0852167c0ca402d8602109420280230852159c0fe82312552499c9e780eb0ea2030417c8075047a36344c14007800e159c03c802d000e0bf42128023085207f411892a9279e03ac3a880c3005e13442e282fd0dee019a017c02324ce0ffc212800705fa10a4118874f0a321b7c03c802f080a52343aa922a80f300b400382fd084a008c21484f709f2121437593cf156e08c43a88a091bb6019e11d8300805f0ffc2028023005e0344701402f805e00b400382fd080a008c033831d105a0cca033c02329f2380a017c02d07fe101406a84f913c648bc90b90190b1a1f6a016c00700460bf42cf800988523092003c405085200241ea86df000e17840d691d2800f00241ea802308520cc4003859f184900262028425004600b4004859f00ce16ec04081b30482542496b808505325232004c02d0046001c198800913c6122c0cc4007800e0ffc2028023036607940688240805b008c2148a47005a06b44918a8d24ce51945c68501003900b621485e1080a0c7c8e94007800e2f22004d39729f210140044007880a00b4a7c8007272e002680c922b0012064c8494009a72e1014040922f2032035458b4007880a53e401180071f863d440a88aea800f53e40118405010203540038fad0ed62c5a003d4f90046101491c808107fe109406a80072136163410590791a12376c3f382b52051001e03c80070012024c90d819308ea00ba03cc0d502a201e43d387b1015900b62028425004603540d98f8b200200b408280850482542449091d30b0a082c0808238820b008c20281b31f1640048eb842501aa04148e9859702125af48d74109884a376c03e4105805a162433a820b216e04066ed91ae81db15fc1d240e9818206bc08240e7a39a43fc32991ce81bf1534265929d099a1b040e684b081a30bb427c409b86be1a1a03fc00d0a9d01f604d8081042901ae18882d519a613540a440598ace1082025c587005a1a52013c357153d008e04d80830046009c02c806b09aa012c202953f0802278c24c84a305523592035c02704c50166035880500da01f402c8c7f15ce2e6c5b1405980d601f43a280590ace10844028083013654fc212806d0aae227441d807f02c25694097883d02f6056478c888080ff2b3cb128a7e80fb0164035856708422014041809b2a7e109403e807f01d251946a68a5f25b620f45ca8f19021e04bc1a0881d1df101ae02c86df26fe03a41cc835d00d602965ea8cd080d703a402c839906ba1b7c212806b15ce0d0478c830f084101ae074805907320d749bf86df00d62bb4561952714fd01ae074805907320d749bf86df084a009c03680d1290201ac3bb9527185d01ae78c84f70202098a02cc02700972524131402991de0072013c2030096020c07480e702121aa41268027003a00a41ff8083040603a4073804b02121aa4a4b802307aa4dfc6b2927d01c5012e013802907fe03d41018023010601f403f80e701d2026c2148b510096016403586df26fe1584155849d196e278c12b83a280d7012c01180590052039c074806b28ca1584155849d11ca037a035c0590052020c10180e701d20294173824d07f601ac06f40a5803a009a035c4290f1615f202cc059004e0f5404184291366007202cc95907aa008c01380f501ce01643ec8289003901661ea819907aa020c025802907fe01fc101807d16a203d407380e9013610a41528561056e0e02025c08300fe109407380e9009601641ea8a670631016601480f507fe13e417680df010601fc07480e7084a012c01184f71c8a2adc1cc89c101c5009e01484250046020c03f80e701d20164035804b014a49b42b680270a122a7419140a5805203a4073808300fe1094035804b004603d41ff83bf05da100c13380ed065a23cc27b406b80520ffc02c806b07aa03d4050c19908c5016604180f500520ffc03580e90406039c08486a90bc6016423182d707aa05ca035c02907fe03d410180230106039c074806b02121aa42f1805908c6278c24683a880b3121402c406b81361c1c014842501ea008c041807d00fe01ac050926d09e215a4375822904d2069c43882e481430ffc17683a880d7026c383806b00520ffc07a82030046020c03e807f08c652344f188c90fae523448d86cd0ae6096411440298046020c03e807f01ce03a404d8028809720042d94029884a03d4101840700522a0437e850d04fa)) (q (ReplayFast.packedGroup 6 0x744da406980b200bc00980230c2a0ca202cc0090026008c017861500be5a2c933802b0d021d643a880070476232c2d3858300d21b1402c406980524ac42588eeb03f227aa02fc009005e00ac2e6842900be2adc5d485b725c61b14033c2a504c60d1c11f81d102e200740da405f8026008c01786150056002400380230c8a1314210401380561a04014936b004600bc015813d002608f455e4013804600bc01486a3091e001c06a8255003a43d47e78f65220243fc0c98012808f0dc44ef86d680570024003840700be0024011802b1e7615fc0c1402b8056011c014802f0012001c21485a7054a098c034837117be0722023c02b00be00a40178009004610a42ce82a504c60e9407483712906072402382370f1601d49594047801200ac13181c9005e00a41528371295e167418f8009005200bc1d280070852011c55e8bc729c2039c12a891505d6116c5c5402b805201e42ba86a100ce072405180790aea017c0118029005e10a401589f70366096cb288bde8057019c0e480a300f2008c01786150aea00a401780070852026422f8abf018a219c5e3896d14d600ac08b40c5801200bc01483a504420134071409980be008c9e7802f08520bcc17c8113043e096c1968b73162a0bac24f819080f3017c004968b0046499c014802f0b0601e433e842f0392258c132407980be0024b4585830046499c014802f000e01e496781c904ca0dc437f94310226128203cc023005200bc0048089054a0adc30a80e280eb10544ba40678012098a02fc009000e2f8c13140298012019c0148075005e017c0118067010204f203ac36704cd00a601484f900be019c017831f063201e410d8201000e10a45c985fd146100a604c802f00be0c6403c82010052019c0b7800700ea116c34e8d1f10822a1203ac02f00be0c7c18c876100f2086c03a802900ce0204011842901aa509c55a804918d90266017805f063201d401480670102008c21480d50af61a6c33e8ab5079613e4636407980be00bc18f80670102008c11b407580be00bc18f831900ce05bc01180748053019c02f816f005e008c18c831f005201d61b68213279e343202fc06728ca01d40178abd00be026434e80790ec21d643a88009000e101c19486c50d82223448c801c80bf01e403a802f157a519402f81dd0187291c042407980f2255403a802f157a519403380c300be092463890f327720562061c07912aa01d40178abd28ca019c004842901321a741248c7103124ee4060cbc7171a465204cc089177e0ae412a407980ce01e41b382a480bf00bc02f813b13c6052203cc07528ca019c03c80c10d3a0262060c02f157a10a4175896104aa12542478d17002a021460c8a48813310a403a95fd00ea00bc55e8009000e008c2148329094a101c20e85ee80f310a42128c1680eb019c214816d00e9019e0118079005e2af417e80c1279e0264a328009000e1cdc033933f09420d94b1b40c180f200bc55b4099854a01e4a32808905fa00bc004800700460d9455b88e5279e4cfcb1b83b080f3109403c802f013203041a38bb3148e507a060c0090e6d026604c80af8012001c2034099804606cc214809915021be421092670a2e11044538194813300243ec939300121cdc1b28347004606cca328079005e108478c844f013204ec4f1941e8133008c0d99465005e019c03ec01d12f501e6a32807900be2f14033939504a9019e01193cf00124cfc0038407084a013400681250f3a216472d931f0475017e044824304a9013e3e483570835011e0038023009e011a017c3f5004600bc1ae83d526fe1b7c11e89fe805f10a42f08009000e008c1618233005e278c27c84251bb60f32017c023058600bc11984251bb61a2c199805f0b3a15ac9d8875103fa002400393cf24ce03ac203892f08de03041fe82f72b06128c0338d0a80bf008c161802f0b3a08cc9d88751000e10946ed8499050e13da017c02308520f540ca40099292008c017859b001100be03e895300fa03d44a4805f0402026401788d70215017e02f845b1292001c01180d5101d026603e8949085208040178bc7152a2f14a6c877f04aa04cc006804d1a162f049558220805f00bc02f407d929201d6011823c80cf00544cf405f89f204ac4a484f913c600b62b3808480572c8c2968b14804b333c272826c802725340574007800e10141ff80d1000e10142128023002600ac954857f279e0e949cb80c50fb20a246ed80248057001c9cb840504ce0d1c0118e030056001c26a802d05fa248a016c3a905d62af412a402b800e1014212802307aa1b7c1fa83ed06ba13dc56080e91e3208440714025a67e2822009c013000e008c9cb87d4802701d403e40078026001c04088d2800f001c02f8012800f026401286a30132019c0158025000e0ffc212802301aa1c240b78a8907b6593c2c9802d251e22ec45e87b30fde3aec7a68e7f202d02660098079804606cc1ea831e80cf009400983d500464f6c30a40258026008c012820112a210a41618af680972bb453f8acf03962b9a017c023066500b690a92010f4a3e6a012c01307aa0c7c0118405002600b401281b30d1a53e404083332db6008c1ff80070096004c1ea926712fa017c94e82fd00ce0454017406780ce2bfc56b8b0b0d6236d2033d41f15a6053456d404ba1223ef483e903b0096) (q (ReplayFast.packedGroup 6 0x2642017c2a7001100a6004802b1795004e31e814f269a02040284009809600a4009802f186606744ce8009016631fa025c94900260674014802f1866267400e8067190a04d4629824b04c5011e125836302ee1ff43438684807b25246af402f80262674225801c802700bc0098a1517922f143bc8291172e4b445d6803d28ca2f2c02c8a94807b2f145d68b1b02d60d3c4ff95df29b21be451289a4805f00a46408013178d00a6014804702be0e144ce802f042600a4149819d007a335c0258f3119822fec270800880970e140ce830d005207c4149803d19ae017c1a49697106220940af899d005e084c32489af053649f403492c7064e2d94664823f16fa2654142403d870a00a402f815f133a00bc1098293033a0c34b42946506fa00240b5811505ba59a466080dd1e622e6c93e84d5253900be014829303e20e140ce830d133a057c1348c3b005e017c1a4829d026a5a5c66b883510625194033881f104a0df4a5c96571d8e012ca91823f0ab2455a017c04700530e140ce830d2d0a057c01e8029005e29641ab807513620d4c1be8a510a4e589203ac02900ea25246454075870a067401e92b102be26741868029005e296451786b300ea095403c92c106c60df40f3811d081e111c26a849c80f30f1c1849664805f14041b286fb0386073c19e93e315aa1cca014c385033a00f4186802928ca00ba01ec385133a057c109803d02361964119824b149e01b451b83490152002203ac015021e0e144ce815f156e01e403e82930dce1d6c51780b101fe02641c2819d0d660a4cb42815f06ea5894418839f00ea18c451b9439149501f6b428385033a0054087815f156e01e41498a2f00fa0a6c07f94471376092c1a1828306fa0824b1294c3123d01f6517815f00fa02665029465136200a203ec385033a057c0f38075146e0d4c0e38a512c9a296203ac1e700e901e61c2819d021e295461d81f1008e017c09a8cd728ca0df403ac29d02d60d5417f838502be09a40ce96850d665a5cb34883510620b8440f8825026e0b7c0cd8ec680970a6c14994f518765a141c2819d02be000495883552c4a011c41a805f055e0ab440f816b2cae15d42bd856d0032040c0258cc107ba29da034c29b069605aca54882510620e14a388008808f0e14034804706f901a60af83630ffa26c406480cd00fe531a023d685070a06740af824b0ab2267414981f1061a589441a8833103e22fc023811b187601a466b89d50df60d943a981c7020e1cca034c6b3061a1a4c207893909aa33241a9829b122604e46604047870a061c0af89490c9e0e9201ec94905fa2954023801d133a28fc1098781007a06740048a370c9e27cc52c925106fa25743498069022a205a023c013142900f652a82fd070a057c3c0828f0692267410989af14960674004863103be20e4418883310d2209445f8069008e06e40b58a0528ca296434986ef064e00f438c86af0d5a164c56293a480d307b414d8f31149e138435880db058236d2023c325295208fc0238a5880cf519400989490056007432782fd005f00bc1be404ba2ca4ddc104823f293a247a017c0090096017c01781311a5e30ca02fcc530526316a025ca2f147e078c51b40478c5a098a015c6270026007431e8a0b0006000449e94b30cd600ac3e889c3042608744e882fd062a0a1403f823f049621fc02580a511ea011cae88c928057004c00e863d0006000449e94b317e22adc00e83191212108402f81db00560d0202fd3b70496073c0ea8559276900ae18c8ab7084224245ca802b00be391ca0f95d10a3e13544f183771995017e61981351905008e0018bf10771004e00987890006000499787731292352c0e280231292186c31082f311ee2ab2011c01300061dcc4a48e0f06ba25240114013802610aa02cd433112622fc44a88d9061e13a41a88693134e194c462402f822a0d3c06c4013802626bca1c8023129200bc07082fa805f252425740239bae4dfc4f54013ab1e004c0eb8dd70626008c017805919a900be6f08291181a26045f340138046563c017831300260da4b33805900be2f9c1488a2e80bf13a4349877503de38245034059930230ea009c7090026563a017d58f0e124dfc009c01313a63244475402b958631740598c2e805328bc52b8a37026a2962011cccf1826294a009ca0516ca0a445944009959e2ba414989ee800f00ac02c85bb0ec21d44014802f0012008c385861500be001c27b86c504662adc93382a508de07e41d282b70452013403e4007804600bc015876100521d4402c870b0c2a001c210802b0ea201640048023005e1d84014870b0c2a017c00385cd08522adc5d492e305ce019c2db4007804600bc015876100521d4402c870b0c2a004c3ac80070d8a2adc0dd8499114d017e3c78059805600bc0118359005200bc02f80230056016409e8ba508522f1c351845b0d1a1d1400986ab000e035455e8bc908b201a426a8a49048a203a034d2711b6a237458c81e91769017e00480230afe0a9413183632a6a02ba02cc02f0e8a002400385a700561d843ac87510d5600a4214831f157a01645e38bc92772029c0a38c8b0e6201945248a6b03422c8a009c029005e002401180ed00250166017802913be0dc400480230852185455e80c121e5004e015802f0046004c02f861500b22af403484bd0446) (ReplayFast.packedGroup 6 0x2ce00386e08163001c6ce40af80020432055c00116a102a600384fe814f001c64a408f8002023a052c0010a95027e00389ec8133001c539409580022d0a043c007085501f600381fe80eb001c4fd406b800e28a2031c00713f901760038a1e80b3001c5104053800e2962026c0071429012600389ee8077001c5284039800e288a019c00714ad00be0038a2c8003001c000402b8da22f22014c00725cd008e003944a8043000c012401b8006341a00bc0030636003e007800312a5003e007801b1d82005a00fccd905aa2bb200dc003178a000c58d801b00422bac00f8aed2a4e583434983e3291a278ca0e8f7d15c9008600d80031792000c31384e901c22c0200fc36b2849006e007801780062eca007c00f00062f12007c009002e052426a87e1001e000c31380070002006ca3280210c7a1f646448f37003e09acb27402189aa1e1425583170df2103494e842302a5006e0048017137e052200bc38500062af2007c3850006002455e87e102921354a4689e3287a0eba001c017070a189c007802b074a003c0158017003610a40108a57000602e401740218c4e003c019874f0ede005c1c285670852002401081f1072220d440f8003016a06f405c812d138608241718423186d000e00b8627001e00cc3b783850ace00240f8839110721eec00180e500da566a010ca530e121a4c40a803b2aea14ec527400f801e10a400b83850ace50941a3802110722264001862700120dbc5f8802903ea052401c802300a600ec52c8de92942294201ccc0d2ba22a9a011c83125b220e43dd8627004500a600b83850852159ca128347004220c496c88390f76189c0048a531812008e05b888f04c601b411f8271017d003e2148017070a159ca128347004220c496c80090846003c9c68a53181232ac6688059075a01b404f400fa84a10a400b83850ace0d1c01088391132000c313800917e2003c1ff8b0d06e21d5451980630892116c7be89930072064c055800d0249003e313800329662fc4a128017070a101c0df815d26a24f6c007818a804300241c5838903e2295a00dc00919b201ac576401780ba005c63f801b127e000c313800917e200843518a5b09f24512010c56718fe10a451f81f3127e320c0a68c7b190a002401093e511224b640118347131651b41a1823f17f24fec2118c768047320ca8b855080433df44a2401b80ba005c49f8c85190610a451f85670006189c6298b950dde31fc3fa81f318f22fc4a93814d169e31ec6f4894505a24f9200bc07508b63b0400187890c4e206c31c863b29662fc430c864b001201f400b8023003608ac6ed81452d76012402680871a32008427b8f7d0eaa00a2043c3ff1412118a00dcec10852000c31394b3001202fc27f8095010e0ffc1b98d9d08c6016c00d40878006189c40d80bf1a3a192c2618d19010e17c438f90a4810f32ccb328cda802f000c00b407d800601f400bc313002d01f676089ea80eb002427c86a302cd01760018627001251945f894b3129e18e402e89e30112067c4864017802e08f2034c2b101c5009666a8ae9061e01a40128ae92b56105a012c02516ca002417e8ccf00ea32049648839113201a465b8ae907560262012c00905fa333c03a8069196e14ac0128ae880eb01a465b8ae9023201d45b2946519ae0f5452a81eb00d232dc66a869118760c4c5e3407580d232dc0048187023a333c57484f90112139481d4069810e2d9403a80a500d20d6c66b80798b8201e4304406980fa01a40438b3f0012442a052c07d00d2021c59f8b650012316c1a7910a80fb021c5b28075199e0dac1ae807d19ad0266a328cd6810f01d40fd8ccf00d23324004836914be316ca328cd70a3e0d44885407580ea333c64080691992002466b851f06ae529c99d4075999e3204034800928ca2d9459f8355271901a603480d5085601d466b8ccf01964e6c5b2807daa4e316a03ac07519020dac9798b650f0e1be43dc8733129233541ce81c315d2049c08a830f0882552412a4079929236f203acccf0012335435b8ae880d3001c52a40679e1a44ea02fc00922190176313834c8043449488c871f2281005e00b8429010e000c11a805d070e189ca598bf1000218646a587730f12206c0e2842307723474497899f0d72318c10640178852021c01094fb002d0086214808700060e1c001864b0ace002401040238c4e00cc01140598efa24dc4b880b7180501462d2818e809707bc0f989ee8077295c5298a59149a0d5c0fa84e30a52578a01ccb6716be2d8c26e89c48067000c9af402f884632ba015c62700063cd2010cfcf21ea00e40104029a28e446c7b68033224e1c7c88d4021a1ee440438f90f48027165c1784009800e002401580131d8200847078dd707ad0086004802b004225245f882fd00263b0452395df16010086004942500520084009800900560d741c9802f03aa3584506402f8012004c1c9836b01023b0411280090056004c7608bcb29b20a7c1ef402980260024015894904c20dac1ae8ec113fd0086004802b00263b0496880211292186401d836b13fd0086004802b00264b447608dd713fd004e004802b063e0024009802b0f25004e004801d00560084009802880430024015801d005e173401084d517662f241958a94805f1c24017800900562af40618abd003a13545d789230686)))) (q (q (ReplayFast.packedGroup 6 0x26045cb937f06262f9a032c1fb172e4dfc1898aa1026a297c551402380462ca201fc64d073d008e5cb8021004639245fc4023801214b4011936f2a4e224c96a803f17ea0d74558807104ba308c0899384807f0d6c29689d3277e00fa011c02300ad0186296851f00c6368c035403faa4e2a8a011c9d300c10016042800d04a9000e002859f1292098c133824700ce008c04381bb066a000c03293ec8047167c03382471292099c13183650006019401140058b3e00140414025803e00940378853007e1b6a011c2e904b500360048001001a008c05383e504cd00ce05f833a804f0094013804909d200ca013cbbf290e13545d994650526023c1d78e8b0172009a049c2bd1ef5023e0bc93eb038a4f3404a40538e261b6a00fccd31202014c26a801e80a7014c0128cd92346227441d889125b207cc004808f2592033464285cd17960c4c4158c0f016e574c13b408f85fa014c0128cd92346225c461889125b200245e58093016e09dc04781428127303c4158566811f1734ae9400380060322012c003004902260018bc680cb000c032408780061c02041c003184901be00181ac80db000c589406980060262033c0032bf101860018aae80af000c615404180062cc200bc0410112125c00b8d271c6e015c3e38081129229d4247845b0012003c54589931bda081c3f2886d222e438c14a94e5222a12941f040178102125c22d8041014e38dc004894914ea081c3f287f11bda08dc2618f67002e428a02bc041014e02044a4849714ea116c087868d05fa38dc004800f00ae0ef442487ef00c23da473f912880c3125c040894914ea116c087868d05fa018435f84c280c3125c22d83b480af44741078f668083252413381a50346098c05582f50242125c040831901de101c05180a5013900c6018800500c23f7a018c057008202040188fde80c3015c0208031058a3f3c01480f280831694202804080af169420284910083099c19c82bd1f9900c62e694f9006208f40ab4031880a1734a7c826700620f041ff848b0b4a01041ca839300a202bc02b812308c6523406f864709661d8a02bc2370245010620283ff0916028201fc71100bd00f616789cd0752252400783df1fc6452c0c9814b07fe44d201dc0030bc100c6001808680330aec046400d80321a34006806f032e3f4c48e8fdc801b006415f800f0b2600340cb88cd030e1b1c016c3ff21c9003600c82c7001a26f4007815b0fd24ad4166868d2ab22bf48838dc90ff6431c088823701de044a006c019058e1a3400695091379003600195091c72003413787691bda2bf400dc0ff007900660078019133627341ff9135052a452a00cc65f001e164c7a28fe3040e1fb44238e3311c23f4a007c01b001e00b424a915100323dbc1668037221d00b6016803b22a100b600c8f6f001e0104a1480fa803700647b79143005a447c00d80292255006e8a1802d223e003c03383c500323dbc007842d003602d4266401ba286129c00c8f6f005a447c002914d003645443678cc28037450c016801b223d00b6016915100323dbc00794e3017a44ea016c03f00323dbc23b802d21520b1c8818155229a16c4182402d801e00647b78d27058e440a00ccfe1003200c48a6802d2286030401d91510d9e39fc0b28451076e1f9489590a90abe4a141ff913300ae376a01dc01b018100b6060802d07fe44ca016c019001e03042498fe110ea0e0c363401ba9f2003a00cc0c10006003ca8491430b3e01142e6806d1c860094a7c8b2525ae454422d913b229219bc7f083ff0cae44cc463809309fa021c20483eb00322174663803b0f3207cc06b8439087e12a407b81c0803300b40be851502fe023c06781cd2129003e00780c0802f55cc732400fa0820b3c16583b322a201448874003801e00640018083002e0c6c18087ff01e201a400d80030c9636b405980dd01a9006e001831b060210840ba8017158e0064a1280610442032c59c801a80c3050403040698006005ca128627018a0cb413140198006005ca128ef30b7e094c007831b044e539c494801904fe01a200dd0470c4e0e9200bc01700360e8206ac64b1fea06347ff40d1810603c2066cd5b2b421d1c37140bf8e8e15ba05cc30b0fc102ae00084ae8017002c7d7409f80122a3201ac035023d01961fb80b8805b0fcc0554001800201942d08949005a375c35186270d422b049bf8009010e31d46e64065801200b44a4809f07522a44032835d288d027e4a4802d000221ec4a4937f02260ea2016c0010c4e252401680090c5618b405f8ab710f61e5c04f40bf929202fc32a84111b5902fe3138949013f065405f83a8805b002400084d50775001e006812880030024066802d0c4e2524043862b0256001c2e68e391ae2097c6a88001042e0754485892f0842027c183951f1afa0602003c627025618ac066802d12922adc04289e308b606540038b8a819b00b40958a47043100b631580cd0c4e252400480870c3e18b4095878b005a1064068822f01062af44da40d1929208d40d4943a805b04ac4a4802c819b25246a8812b005b246c016409f8256027a065c6270c3103261ff8739010d031615682af00323b2a061d55919b50306aac911e800f001c1c3404b800e012a000c007000206c201bc007006d02fe00381848173001c1b040b5800e074a04ec0070139) (q (ReplayFast.packedGroup 5 0x48e444d87e9256a000401482db06460f7c32982bf1f660dfc3498612805f0004aac81b6805b0004009822c805700040098f60804f00040098162803f12cc350401b8002004c0498f5a803300041668018800300140008003002608f4197801b0002000c009823d126608dc1ca839306ba0a0200dc0050002000c009868e800f02dc05d80ac8003001c0008266800f006c00f8007288e011c013401b803e001ca23832d0036009c04d83188037007c003965b24ae1fe400680130056265c0d2801a80570024779802a8037007c00392570aea004c1ec8232800f001400f802d002e003407f801b1a46001a016c01f004e069400980d3000208cc09f82ef00fe178c13140278226007e00f8081004e00b4002867f002608dc1ae8e24805b02040098204804f007c0408013047a0012009c0010026099a011c097229d004e01b8023002601440048405001e009c7d8903d052a190a013c04327b6116c73e82bd0062439c87580c70059004e01184050006004c0138d4506460b6c329802907be0afc7d98d2b06fe1fa434993c080530b3c53640278046009c20280a91abe15b4344849d0785009e00480230162016c01480a9007a100c2b68b5b056100960048cda8047008c01b80090185008e054802300023552011c037003f002426c4005804a009c0028089178a013400f8b1b12ce398ca938023175900960268009004e00141b4803b004a01bc02f4025804e0da401d800501122f245238bc5003e01bc0298024804f00145088abd013e291422d802717890016488831f178a2a544888bb306160344a328089000a054408a89c700e900164888a9517660c2c00284e91791008e968835d0d6a00866048021005e30340118bf8805f303401c8aa70f0613a4a198311138e2274a32883b2c4a0102010c021003d008e0108023156600e401080230ef607cc5cb84e9286622540178313131e2fba017c4e90042008c9bf8b35022a0c3c00240238ef600041b5826128ca08fc0118a7b0e922aac8de8891104a00bc03c8aa2805f0d3c9d74023972e51944ad803903e600bc08a802317cd00be4c08b26804713a43bd8001140e1a344a54021804200bc01180592c320122011c0490eea018401189d300c5008e5cb804b26fe012418984e900ba23045994021972e07cc0118021006607ec9bf836906262fb416c8c23294222444128a0114be2fd2019c03307f20b2426a8021156230040348023011e308c28f80b8806700845588c0100ae0c2c4e34021972e0084032800900662a9427485b7056500ce03280090b6e1a4c0f9877506ea36644e387e1009e00cc418870d0d9600fa032c02300ca) (ReplayFast.packedGroup 4 0xcbc0098001000e003c00b8b1f002e000473f87ed108e38d40048afc80430004675400f800e002e4a4802d0026024444d87e724f61fb442380011c6a336c01a88fe800f001c7868045002e004c2e682370b1a2524000800f057e00847b893ef124e002c7d18d090ca603e43f287e90fce098c00d8811256a49ec95e8f9f2a6a0c8415182d32a3a54e450e4021800e043c2c682fd001e0afc35f8f0d008a005c01280130b9a08dc00d801d0a9a44b2007c949004a001c00b800f00020234009805527de261c2e18f7e80372524131827b02d210c403e833e801f25240128007002e3c340048e7f0fd6233c000808d0b9a003c19b90e921ce268c2308db721d5001e00985cd1292098ca07823f004a252400382bd0026009401480770d1a173411b80090b9a252417e80130a9a2862003c02106f6004c91c889b0fd24ad43f687b30b9a08dc1048001006e00ac00d8f631e8e541400394ed0bce17a413c86d50d960a3201bc0132472226c3f3927b0fda1ecc0008033006e01b40a8867114ba45f201bc001209e00d632988b11db900ce8748fcd205a43ac0a88475006900a62c689490002004c01482db0ece3d2c19183df074e4a1a012c03100260034048889b0fda211c012802daab200b2012c58d11c200340008024806300344a493970026))) (q (ReplayFast.packedGroup 3 0x2e00480010016001c00095591205002e0408a028013000c0048045002608dc4a4800b12660e4c07e862f01560d741318d1705420de2005c0030012005c0228013046e006c0038003003a000401140099292001c001800f0002311c0058008801f00047ae400b8006009c0008d5707fe236a004c001121d001e19780070016005c00480208017002c003c007002617344998237001e0e4c02280fd0c5e2524055835d04c6089468b82a0801f00c400383950052001c2d280770b9a004c11b89492472226c3f287ed10da003c0398911003d003e00080130f425234252800f00663d8a007c2bd207240f422e94e4800f) (q (ReplayFast.packedGroup 2 0x2c001808119e5002e0008d0100be005c00c4009801600240068017004200540008013001e0d146f6845b29be0042007c0091292002c00b8021080e001c0078015160a004c71b82070fda1ecc00095590036037437896bd1a7a16f43ee8413083e09fc04588628037000447c400faab200048b782bf23f9) (ReplayFast.packedGroup 0 0x140098001047a000c119807b005d000600080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35509 : (runProg 6 (evenMask 217) (s35509,get4 s35509 0) p35509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h26 h36 h70 h76 h82 h86 h88 h90 h100 h102 h104 h110 h112 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R Z6980 u70 70),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4756,Z7771,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5462 u124 124),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2744 113),(R Z6280 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3735,Z7149,(R (R Z189 u76 76) u100 100)⟩,⟨Z1174,(R Z4913 u76 76),Z1174,Z1174⟩,⟨Z2155,(R (R Z5714 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2952 113),Z6474,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3943,(R Z7509 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1397 26),(R Z5046 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2302,(R Z5849 u112 112),Z2302,Z2302⟩,⟨(R u127 Z3164 127),Z6625,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4470,Z7625,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5185 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6064 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6817,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7036 u70 70),(R u65 Z29 65)⟩,⟨Z964,Z4802,(R Z7833 u110 110),Z964⟩,⟨Z2029,(R Z5499 u112 112),Z2029,Z2029⟩,⟨(R u86 Z2792 86),Z6338,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,(R Z7308 u88 88),(R u65 Z238 65)⟩,⟨(R u26 Z1242 26),(R Z4953 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2187 u110 110),Z5751,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6520 u110 110),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z492,Z4046,(R Z7530 u88 88),Z492⟩,⟨Z1447,(R Z5070 u20 20),Z1447,Z1447⟩,⟨Z2352,(R (R Z5871 u112 112) u124 124),Z2352,Z2352⟩,⟨Z3208,Z6684,Z3208,Z3208⟩⟩,⟨⟨Z697,(R Z4548 u124 124),(R Z7648 u110 110),Z697⟩,⟨(R Z1657 u88 88),(R Z5236 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6095 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,Z6869,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7093 u88 88),(R u65 Z63 65)⟩,⟨Z1037,Z4852,Z1037,Z1037⟩,⟨Z2110,(R Z5628 u112 112),Z2110,Z2110⟩,⟨(R u127 Z2847 127),(R Z6392 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3826,(R Z7394 u110 110),(R u79 Z328 79)⟩,⟨(R u26 Z1298 26),(R Z4991 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2223,(R (R Z5776 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z6558,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4116 u76 76) u124 124),(R Z7558 u88 88),(R u79 Z556 79)⟩,⟨Z1496,Z5122,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6712,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4648,Z7676,(R u15 Z741 15)⟩,⟨(R u102 Z1756 102),(R (R (R Z5271 u20 20) u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2632 113),Z6136,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R Z6898 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7118,(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4890 u112 112),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2139,(R Z5683 u112 112),Z2139,Z2139⟩,⟨(R u104 Z2888 104),(R Z6435 u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3866,(R Z7490 u88 88),(R Z375 u40 40)⟩,⟨Z1364,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1364,Z1364⟩,⟨Z2252,Z5820,Z2252,Z2252⟩,⟨Z3095,Z6595,Z3095,Z3095⟩⟩,⟨⟨Z590,(R Z4194 u20 20),Z7578,Z590⟩,⟨Z1530,(R (R Z5152 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2515 49),Z6028,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z6747,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4728,(R Z7729 u110 110),Z758⟩,⟨Z1817,(R Z5311 u20 20),Z1817,Z1817⟩,⟨(R (R Z2698 u100 100) u124 124),Z6164,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3467,(R (R Z6957 u70 70) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z7000 u70 70),(R u1 Z12 1)⟩,⟨Z917,(R Z4764 u112 112),(R Z7787 u110 110),Z917⟩,⟨Z1977,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1977,Z1977⟩,⟨Z2755,Z6300,Z2755,Z2755⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3746,(R Z7159 u110 110),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z4918 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2166,Z5735,Z2166,Z2166⟩,⟨(R u113 Z2958 113),Z6487,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3998,(R Z7517 u88 88),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5051 u76 76) u112 112),Z1404,Z1404⟩,⟨Z2318,(R Z5853 u112 112),Z2318,Z2318⟩,⟨Z3177,(R Z6659 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z678,Z4502,Z7631,Z678⟩,⟨Z1627,(R Z5189 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2543 49),(R Z6072 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z6825 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7066,(R u65 Z34 65)⟩,⟨Z969,Z4808,(R Z7843 u110 110),Z969⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5505 u112 112),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2796 102),(R Z6350 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z258,Z3774,(R Z7318 u88 88),Z258⟩,⟨Z1277,(R Z4959 u76 76),Z1277,Z1277⟩,⟨Z2193,(R (R Z5763 u36 36) u100 100),Z2193,Z2193⟩,⟨(R (R Z3017 u90 90) u124 124),Z6535,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4074 u76 76),(R Z7536 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1470,(R (R Z5092 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2360,Z5914,Z2360,Z2360⟩,⟨Z3216,(R Z6691 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4570 u36 36) u100 100),Z7652,(R (R Z719 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5245 u20 20) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6100 u70 70),Z2594,Z2594⟩,⟨Z3357,Z6877,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7097,Z88⟩,⟨(R (R Z1048 u17 17) u22 22),Z4858,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2116,(R Z5647 u112 112),Z2116,Z2116⟩,⟨Z2855,Z6402,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R Z7403 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1304 26),(R (R Z4998 u76 76) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2235,(R (R Z5780 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3073,Z6563,Z3073,Z3073⟩⟩,⟨⟨Z569,Z4140,(R (R Z7562 u88 88) u110 110),Z569⟩,⟨(R u26 Z1501 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5999,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6719 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4690,Z7680,(R u79 Z745 79)⟩,⟨Z1783,(R (R (R (R Z5275 u20 20) u36 36) u100 100) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6146,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,(R Z6920 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7131,(R u65 Z130 65)⟩,⟨Z1129,(R Z4896 u124 124),Z1129,Z1129⟩,⟨Z2143,(R Z5696 u124 124),Z2143,Z2143⟩,⟨(R u104 Z2902 104),Z6442,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 Z397 104),Z3875,(R Z7496 u88 88),(R u104 Z397 104)⟩,⟨Z1371,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1371,Z1371⟩,⟨Z2261,(R Z5828 u112 112),Z2261,Z2261⟩,⟨(R u63 Z3125 63),Z6608,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4216 u20 20) u36 36) u100 100),Z7587,(R u15 Z620 15)⟩,⟨(R u86 Z1540 86),(R (R Z5156 u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2525 113),(R Z6040 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6797 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4738 u76 76),Z7747,(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),(R Z5439 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6240 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R Z6966 u70 70),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7015 u70 70),(R u65 Z21 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4771 u20 20),Z7807,(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2002 u40 40),(R Z5484 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6314,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,Z7164,(R u1 Z200 1)⟩,⟨Z1192,(R (R Z4925 u20 20) u76 76),Z1192,Z1192⟩,⟨Z2176,Z5740,Z2176,Z2176⟩,⟨Z2977,Z6495,Z2977,Z2977⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4012 u36 36) u100 100),(R Z7521 u88 88),(R u26 Z462 26)⟩,⟨Z1413,(R Z5055 u76 76),Z1413,Z1413⟩,⟨Z2341,(R Z5859 u112 112),Z2341,Z2341⟩,⟨Z3195,Z6668,Z3195,Z3195⟩⟩,⟨⟨Z688,Z4510,Z7638,Z688⟩,⟨Z1631,(R Z5209 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2547 49),(R Z6083 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,Z6843,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3614,(R Z7084 u88 88),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1016,(R Z4834 u112 112),Z7848,Z1016⟩,⟨Z2095,Z5595,Z2095,Z2095⟩,⟨(R u63 Z2814 63),(R Z6363 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3800,Z7335,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z4964 u76 76) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2204,(R (R Z5768 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u63 Z3024 63),Z6540,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R Z7542 u88 88) u110 110),(R u15 Z518 15)⟩,⟨Z1480,Z5099,Z1480,Z1480⟩,⟨(R Z2369 u38 38),Z5934,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,(R Z6696 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4578 u36 36) u100 100),Z7659,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5256 u20 20) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R (R Z6887 u70 70) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7106,(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),(R (R Z4863 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2130,Z5651,Z2130,Z2130⟩,⟨Z2870,Z6412,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3848,Z7422,(R u79 Z346 79)⟩,⟨(R u26 Z1311 26),(R Z5005 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2240,(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),Z2240,Z2240⟩,⟨Z3086,Z6570,Z3086,Z3086⟩⟩,⟨⟨Z580,(R (R Z4152 u36 36) u100 100),(R Z7566 u88 88),Z580⟩,⟨(R u26 Z1507 26),Z5141,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2475 u40 40),(R Z6014 u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),(R Z6729 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4710 u112 112),(R Z7684 u110 110),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),(R (R Z5296 u20 20) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6151,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3452,(R (R Z6948 u70 70) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3703,Z7135,Z152⟩,⟨Z1150,(R Z4900 u112 112),Z1150,Z1150⟩,⟨Z2147,(R (R Z5703 u112 112) u124 124),Z2147,Z2147⟩,⟨(R u49 Z2921 49),Z6447,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R Z7500 u88 88),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5032 u76 76) u112 112),Z1382,Z1382⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z5839 u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3136 63),(R Z6615 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4432 u36 36) u100 100),Z7595,(R u15 Z634 15)⟩,⟨(R Z1549 u90 90),(R Z5174 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6050 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R Z6805 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4745 u76 76),Z7758,(R u15 Z766 15)⟩,⟨Z1897,(R Z5450 u112 112),Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6252,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z6971 u70 70),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R Z7029 u70 70),(R u65 Z25 65)⟩,⟨Z951,(R Z4781 u20 20),Z7811,Z951⟩,⟨(R u104 Z2009 104),(R Z5492 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2781,Z6330,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R Z7169 u110 110),(R u1 Z213 1)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R (R Z4933 u20 20) u76 76) u112 112),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R Z2183 u110 110),(R Z5747 u112 112),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2986,Z6512,Z2986,Z2986⟩⟩,⟨⟨(R u26 Z475 26),Z4030,(R Z7526 u88 88),(R u26 Z475 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5062 u20 20),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2345 u110 110),(R Z5865 u112 112),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3199,(R Z6676 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z692,Z4522,Z7642,Z692⟩,⟨(R Z1653 u88 88),(R (R Z5218 u20 20) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6090 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3324,Z6855,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7089 u88 88),(R u1 Z42 1)⟩,⟨(R Z1020 u82 82),(R Z4845 u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2104,(R (R (R Z5613 u36 36) u100 100) u112 112),Z2104,Z2104⟩,⟨(R u127 Z2837 127),(R Z6382 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3814,Z7342,(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2214,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2214,Z2214⟩,⟨(R u63 Z3037 63),Z6552,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4104 u76 76),(R (R Z7553 u88 88) u110 110),(R u15 Z531 15)⟩,⟨Z1490,(R (R Z5117 u36 36) u100 100),Z1490,Z1490⟩,⟨(R Z2373 u38 38),Z5959,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3229 u110 110),Z6703,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4588 u36 36) u100 100),Z7665,(R u15 Z732 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5266 u20 20) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6130,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z6893 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,Z7113,(R u65 Z115 65)⟩,⟨Z1065,(R (R Z4867 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2135,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2135,Z2135⟩,⟨(R Z2883 u40 40),Z6428,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z356,Z3860,Z7433,Z356⟩,⟨Z1356,(R Z5009 u76 76),Z1356,Z1356⟩,⟨Z2245,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2245,Z2245⟩,⟨Z3091,Z6584,Z3091,Z3091⟩⟩,⟨⟨Z586,Z4178,Z7570,Z586⟩,⟨Z1516,(R Z5146 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2509 49),Z6020,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4720 u112 112),Z7692,(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),(R (R Z5307 u20 20) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6159,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3460,(R (R Z6953 u70 70) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3719,Z7143,(R (R Z166 u20 20) u36 36)⟩,⟨Z1155,(R (R Z4904 u20 20) u76 76),Z1155,Z1155⟩,⟨Z2151,(R (R Z5710 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u113 Z2940 113),Z6458,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R Z7504 u88 88),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5038 u76 76) u112 112),Z1392,Z1392⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z5845 u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3153 127),Z6620,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4460,Z7611,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5178,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6056 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z6812,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4750 u76 76),(R Z7765 u110 110),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),Z6263,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,(R Z6976 u70 70),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z6981 u70 70),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4757,(R Z7772 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),(R (R Z5465 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),Z6284,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3739,Z7150,(R Z190 u100 100)⟩,⟨(R Z1176 u88 88),(R Z4914 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2156,Z2156⟩,⟨(R u113 Z2953 113),Z6476,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3974 u76 76),(R Z7510 u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),(R (R Z5047 u76 76) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,(R Z5850 u124 124),Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z6627,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4474 u36 36) u100 100),Z7626,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5186,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6067 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z6819,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R Z7054 u88 88),(R u65 Z30 65)⟩,⟨Z965,(R (R Z4803 u36 36) u100 100),Z7836,Z965⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5501 u124 124),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2793 102),Z6340,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R Z7310 u88 88),(R u65 Z239 65)⟩,⟨(R Z1261 u17 17),(R Z4954 u76 76),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2188 u110 110),(R Z5752 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3014 u90 90) u124 124),Z6524,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z503,(R (R Z4054 u20 20) u76 76),(R Z7533 u88 88),Z503⟩,⟨Z1465,(R (R Z5071 u20 20) u124 124),Z1465,Z1465⟩,⟨Z2354,(R Z5872 u124 124),Z2354,Z2354⟩,⟨Z3210,Z6686,Z3210,Z3210⟩⟩,⟨⟨Z703,(R (R Z4558 u36 36) u100 100),Z7649,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5237 u20 20) u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6096 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3351,Z6873,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7094 u88 88),(R u65 Z65 65)⟩,⟨Z1038,Z4853,Z1038,Z1038⟩,⟨Z2112,(R Z5639 u112 112),Z2112,Z2112⟩,⟨(R u127 Z2849 127),(R Z6393 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,Z7397,(R u79 Z331 79)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2224,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6559,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4118 u76 76),(R Z7559 u88 88),(R u79 Z557 79)⟩,⟨Z1497,(R Z5123 u112 112),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6713 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4660 u112 112),Z7677,(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5272 u20 20) u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),Z6137,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z6899 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7123,(R u65 Z127 65)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),Z4891,(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,⟨Z2140,(R Z5689 u112 112),Z2140,Z2140⟩,⟨(R u104 Z2891 104),(R Z6436 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z377 u40 40),Z3868,(R Z7491 u88 88),(R Z377 u40 40)⟩,⟨Z1366,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1366,Z1366⟩,⟨Z2254,Z5823,Z2254,Z2254⟩,⟨Z3096,Z6596,Z3096,Z3096⟩⟩,⟨⟨Z591,(R Z4210 u20 20),Z7583,Z591⟩,⟨(R u86 Z1534 86),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2516 49),(R Z6031 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3258 127),(R Z6793 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),Z7736,(R u15 Z759 15)⟩,⟨Z1871,(R (R Z5312 u20 20) u124 124),Z1871,Z1871⟩,⟨(R (R Z2699 u100 100) u124 124),Z6166,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3472,(R (R Z6958 u70 70) u88 88),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3543,(R Z7004 u70 70),(R (R u1 Z18 1) u17 17)⟩,⟨Z936,(R Z4766 u124 124),Z7789,Z936⟩,⟨Z1989,(R (R Z5470 u36 36) u100 100),Z1989,Z1989⟩,⟨Z2764,Z6310,Z2764,Z2764⟩⟩,⟨⟨Z194,Z3747,Z7161,Z194⟩,⟨Z1181,(R (R Z4919 u76 76) u124 124),Z1181,Z1181⟩,⟨Z2170,(R Z5736 u124 124),Z2170,Z2170⟩,⟨Z2961,Z6490,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R (R Z7518 u88 88) u110 110),(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2319,(R Z5855 u124 124),Z2319,Z2319⟩,⟨Z3182,(R Z6660 u110 110),Z3182,Z3182⟩⟩,⟨⟨Z680,Z4504,Z7632,Z680⟩,⟨Z1628,(R Z5190 u124 124),Z1628,Z1628⟩,⟨(R u49 Z2544 49),(R Z6079 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6827,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7068 u88 88),Z35⟩,⟨Z1004,(R Z4809 u112 112),(R Z7844 u110 110),Z1004⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5506 u124 124),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6354 u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3793,Z7320,(R Z269 u38 38)⟩,⟨Z1280,(R Z4961 u76 76),Z1280,Z1280⟩,⟨Z2197,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2197,Z2197⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨(R Z510 u90 90),(R Z4076 u76 76),(R Z7537 u88 88),(R Z510 u90 90)⟩,⟨Z1471,Z5094,Z1471,Z1471⟩,⟨Z2361,Z5915,Z2361,Z2361⟩,⟨Z3218,(R Z6692 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4572 u36 36) u100 100),Z7655,(R (R Z721 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5247 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),Z6108,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,(R Z6879 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,Z7102,(R u1 Z89 1)⟩,⟨(R u86 Z1051 86),(R (R Z4860 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,(R (R Z5648 u112 112) u124 124),Z2121,Z2121⟩,⟨Z2859,Z6404,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R Z7406 u88 88),(R u79 Z341 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z4999 u76 76),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2236,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2236,Z2236⟩,⟨Z3079,Z6566,Z3079,Z3079⟩⟩,⟨⟨Z576,Z4144,(R (R Z7563 u88 88) u110 110),Z576⟩,⟨Z1503,Z5135,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6008,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6721 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4696 u112 112),Z7681,(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5276 u20 20) u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6147,Z2645,Z2645⟩,⟨Z3434,(R Z6927 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7132,Z139⟩,⟨Z1130,Z4897,Z1130,Z1130⟩,⟨Z2144,(R Z5698 u112 112),Z2144,Z2144⟩,⟨(R Z2907 u88 88),Z6444,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3878,(R (R Z7497 u88 88) u110 110),(R (R Z400 u70 70) u88 88)⟩,⟨Z1375,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1375,Z1375⟩,⟨(R Z2263 u36 36),(R (R Z5833 u112 112) u124 124),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3126 63),Z6610,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4242 u20 20),Z7588,(R u15 Z621 15)⟩,⟨(R u86 Z1541 86),Z5166,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2526 113),(R (R Z6046 u70 70) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),(R Z6801 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4739 u76 76),Z7754,(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),Z5440,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),Z6244,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R (R Z6967 u70 70) u110 110),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7026 u70 70),(R u65 Z22 65)⟩,⟨Z948,(R Z4773 u20 20),(R Z7808 u110 110),Z948⟩,⟨(R u104 Z2004 104),(R Z5486 u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6316,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,Z7165,(R u1 Z201 1)⟩,⟨Z1202,(R (R Z4926 u20 20) u76 76),Z1202,Z1202⟩,⟨Z2177,(R Z5741 u124 124),Z2177,Z2177⟩,⟨(R u26 Z2978 26),Z6496,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z465 26),Z4018,(R Z7522 u88 88),(R u26 Z465 26)⟩,⟨Z1425,(R (R Z5056 u76 76) u124 124),Z1425,Z1425⟩,⟨(R Z2342 u110 110),(R Z5862 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3196,Z6670,Z3196,Z3196⟩⟩,⟨⟨Z689,Z4512,(R Z7639 u110 110),Z689⟩,⟨Z1644,(R Z5210 u20 20),Z1644,Z1644⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6084 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3321,(R Z6844 u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7085 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4836 u124 124),(R Z7851 u110 110),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2096,(R (R Z5598 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u63 Z2815 63),(R Z6366 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3810,Z7338,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1286 u90 90),(R Z4965 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2205,(R (R Z5769 u36 36) u100 100),Z2205,Z2205⟩,⟨(R u63 Z3025 63),Z6547,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7544 u88 88),(R u15 Z519 15)⟩,⟨Z1481,(R Z5100 u124 124),Z1481,Z1481⟩,⟨(R Z2370 u38 38),Z5942,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3226 u110 110),(R Z6699 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4582 u36 36) u100 100) u124 124),Z7661,(R u15 Z727 15)⟩,⟨Z1712,(R (R (R Z5258 u20 20) u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6120,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,(R Z6888 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7107,(R u1 Z101 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2131,(R (R Z5653 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2872,Z6416,Z2872,Z2872⟩⟩,⟨⟨Z349,Z3854,Z7424,Z349⟩,⟨Z1341,(R Z5006 u76 76),Z1341,Z1341⟩,⟨Z2241,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2241,Z2241⟩,⟨Z3087,Z6571,Z3087,Z3087⟩⟩,⟨⟨Z581,Z4158,Z7567,Z581⟩,⟨Z1510,Z5143,Z1510,Z1510⟩,⟨Z2477,(R Z6015 u110 110),Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R Z6730 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4714 u112 112) u124 124),Z7685,(R u79 Z750 79)⟩,⟨Z1791,(R Z5297 u20 20),Z1791,Z1791⟩,⟨(R (R Z2671 u20 20) u36 36),Z6152,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3454,(R (R Z6949 u70 70) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3704,Z7136,(R Z162 u20 20)⟩,⟨Z1151,(R Z4901 u124 124),Z1151,Z1151⟩,⟨Z2148,(R Z5704 u112 112),Z2148,Z2148⟩,⟨(R u49 Z2926 49),Z6448,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3882,(R Z7501 u88 88),(R u1 Z421 1)⟩,⟨Z1388,(R (R Z5034 u76 76) u124 124),Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z5841 u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u63 Z3140 63),(R Z6616 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4446,Z7596,(R u79 Z645 79)⟩,⟨Z1553,Z5175,Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R Z6051 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z6806,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4747 u76 76) u112 112),(R Z7759 u110 110),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z5451,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),Z6255,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R Z6972 u70 70),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7030 u70 70),(R u65 Z26 65)⟩,⟨Z952,(R (R Z4782 u20 20) u124 124),(R Z7813 u110 110),Z952⟩,⟨(R u104 Z2013 104),(R Z5495 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u86 Z2783 86),Z6332,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7170,(R u65 Z232 65)⟩,⟨Z1235,(R (R Z4934 u20 20) u76 76),Z1235,Z1235⟩,⟨(R Z2184 u110 110),(R (R Z5748 u112 112) u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2997,Z6514,Z2997,Z2997⟩⟩,⟨⟨(R u26 Z476 26),Z4038,(R (R Z7527 u88 88) u110 110),(R u26 Z476 26)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z5063 u20 20) u36 36) u100 100),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2347,Z5867,Z2347,Z2347⟩,⟨Z3200,Z6680,Z3200,Z3200⟩⟩,⟨⟨Z693,Z4534,Z7643,Z693⟩,⟨(R Z1654 u88 88),(R Z5219 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2568 113),(R Z6091 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,Z6858,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3619,(R Z7090 u88 88),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1021 u88 88),(R Z4847 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2105,(R (R Z5614 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2840 127),(R Z6384 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3816,Z7361,(R u15 Z314 15)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z4987 u76 76) u112 112),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2217,(R (R Z5773 u36 36) u100 100),Z2217,Z2217⟩,⟨Z3042,(R Z6554 u110 110),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4108 u76 76) u112 112),(R Z7555 u88 88),(R u79 Z550 79)⟩,⟨Z1491,Z5119,Z1491,Z1491⟩,⟨(R Z2374 u38 38),Z5968,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3232 63),Z6704,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4636 u112 112),Z7666,(R u15 Z734 15)⟩,⟨(R Z1736 u36 36),(R Z5267 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z6131,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z6895 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R Z7114 u110 110),(R u65 Z116 65)⟩,⟨Z1075,(R Z4885 u112 112),Z1075,Z1075⟩,⟨Z2136,(R (R Z5669 u36 36) u100 100),Z2136,Z2136⟩,⟨(R Z2884 u40 40),Z6430,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z359,Z3861,(R Z7449 u110 110),Z359⟩,⟨Z1361,(R (R Z5010 u76 76) u124 124),Z1361,Z1361⟩,⟨Z2246,Z5817,Z2246,Z2246⟩,⟨Z3092,(R Z6587 u110 110),Z3092,Z3092⟩⟩,⟨⟨Z587,(R Z4184 u124 124),Z7573,Z587⟩,⟨(R u26 Z1519 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2510 49),Z6022,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6743,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4722 u124 124),(R Z7693 u110 110),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5308 u20 20) u112 112) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2695 u124 124),Z6160,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3463,(R (R Z6954 u70 70) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3724,Z7146,(R (R Z167 u20 20) u36 36)⟩,⟨Z1167,(R Z4906 u76 76),Z1167,Z1167⟩,⟨Z2152,(R (R Z5711 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2943 113),Z6460,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R Z7506 u88 88),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5040 u76 76) u124 124),Z1393,Z1393⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6622,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4464 u124 124),Z7622,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6060 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z6813,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4751 u20 20),Z7766,(R u79 Z787 79)⟩,⟨Z1911,Z5457,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6264,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z6977 u70 70),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z6996 u70 70),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4758 u36 36) u100 100),Z7775,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5466 u36 36) u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2750,Z6288,Z2750,Z2750⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3742,Z7151,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z4916 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2164,(R (R Z5716 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u113 Z2955 113),Z6482,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3978,(R Z7511 u88 88),(R u65 Z447 65)⟩,⟨Z1400,(R (R Z5049 u76 76) u124 124),Z1400,Z1400⟩,⟨Z2304,Z5851,Z2304,Z2304⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4496,(R Z7629 u110 110),Z669⟩,⟨Z1606,(R Z5187 u112 112),Z1606,Z1606⟩,⟨Z2541,(R Z6068 u70 70),Z2541,Z2541⟩,⟨(R u127 Z3292 127),Z6821,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7060,(R u65 Z31 65)⟩,⟨Z966,Z4806,(R Z7839 u110 110),Z966⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5503 u112 112),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u86 Z2794 86),Z6344,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z244 u70 70),Z3771,(R Z7311 u88 88),(R Z244 u70 70)⟩,⟨Z1273,(R Z4955 u76 76),Z1273,Z1273⟩,⟨Z2189,(R (R Z5761 u36 36) u100 100),Z2189,Z2189⟩,⟨(R (R Z3015 u90 90) u124 124),Z6532,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4064 u76 76),(R Z7534 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1468,(R Z5072 u20 20),Z1468,Z1468⟩,⟨Z2355,Z5890,Z2355,Z2355⟩,⟨Z3212,Z6688,Z3212,Z3212⟩⟩,⟨⟨Z709,(R (R Z4564 u36 36) u100 100),Z7650,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5243 u20 20) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6098 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R Z6874 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7095,(R u65 Z70 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4855 u112 112),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2113,(R Z5643 u112 112),Z2113,Z2113⟩,⟨(R u127 Z2850 127),(R Z6394 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R Z7398 u88 88),(R u79 Z334 79)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z4994 u76 76),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2229,(R (R Z5778 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6560,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4119 u76 76),(R Z7560 u88 88),(R Z562 u76 76)⟩,⟨Z1499,Z5124,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6717 u70 70) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4668 u124 124),(R Z7678 u110 110),(R u79 Z743 79)⟩,⟨Z1765,(R (R (R (R Z5273 u20 20) u36 36) u100 100) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6139,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z6900 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,Z7125,(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R Z4892 u124 124),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2141,(R Z5691 u124 124),Z2141,Z2141⟩,⟨(R u104 Z2897 104),Z6438,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z378 u40 40),Z3873,(R Z7493 u88 88),(R Z378 u40 40)⟩,⟨Z1369,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1369,Z1369⟩,⟨Z2255,(R Z5824 u112 112),Z2255,Z2255⟩,⟨Z3097,Z6600,Z3097,Z3097⟩⟩,⟨⟨Z618,(R (R (R Z4214 u20 20) u36 36) u100 100),(R Z7584 u110 110),Z618⟩,⟨(R u86 Z1535 86),(R (R Z5154 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2518 49),(R Z6032 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z6794 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4734 u20 20) u76 76),Z7740,(R u15 Z760 15)⟩,⟨Z1885,Z5432,Z1885,Z1885⟩,⟨Z2700,Z6168,Z2700,Z2700⟩,⟨Z3488,(R Z6959 u70 70),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R Z7008 u70 70),(R u65 Z19 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z4767,(R Z7793 u110 110),(R (R Z938 u17 17) u20 20)⟩,⟨Z1990,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1990,Z1990⟩,⟨(R Z2774 u38 38),Z6311,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3749,Z7162,(R u1 Z195 1)⟩,⟨Z1190,(R Z4920 u76 76),Z1190,Z1190⟩,⟨Z2171,Z5737,Z2171,Z2171⟩,⟨Z2965,Z6492,Z2965,Z2965⟩⟩,⟨⟨Z455,Z4006,(R Z7519 u88 88),Z455⟩,⟨(R u26 Z1407 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2338,Z5856,Z2338,Z2338⟩,⟨Z3185,Z6664,Z3185,Z3185⟩⟩,⟨⟨Z684,(R Z4506 u124 124),Z7633,Z684⟩,⟨Z1629,Z5191,Z1629,Z1629⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6080 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3317,Z6828,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7082 u88 88),(R u1 Z36 1)⟩,⟨Z1005,(R Z4811 u124 124),(R Z7845 u110 110),Z1005⟩,⟨Z2083,(R Z5508 u124 124),Z2083,Z2083⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6355 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3794,Z7331,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z4962 u76 76) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,(R (R Z5765 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u63 Z3019 63),Z6538,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4078 u76 76),(R Z7538 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,Z5097,Z1478,Z1478⟩,⟨Z2364,Z5918,Z2364,Z2364⟩,⟨Z3221,(R Z6694 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z7656 u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5248 u20 20) u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6112,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3372,Z6881,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,Z7104,(R u1 Z90 1)⟩,⟨(R u86 Z1052 86),(R (R Z4861 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,(R Z5649 u112 112),Z2122,Z2122⟩,⟨Z2860,Z6408,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z3845,(R Z7410 u88 88),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5000 u76 76) u124 124),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2237,(R (R Z5782 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3080,Z6567,Z3080,Z3080⟩⟩,⟨⟨Z578,Z4146,(R Z7564 u88 88),Z578⟩,⟨Z1504,Z5137,Z1504,Z1504⟩,⟨Z2466,Z6010,Z2466,Z2466⟩,⟨(R u63 Z3247 63),(R Z6726 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4702 u124 124),(R Z7682 u110 110),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R Z5292 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6148,Z2647,Z2647⟩,⟨Z3437,(R (R Z6946 u70 70) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z7133 u110 110),Z141⟩,⟨Z1135,(R Z4898 u112 112),Z1135,Z1135⟩,⟨Z2145,(R Z5700 u124 124),Z2145,Z2145⟩,⟨Z2912,Z6445,Z2912,Z2912⟩⟩,⟨⟨Z406,Z3879,(R Z7498 u88 88),Z406⟩,⟨Z1376,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1376,Z1376⟩,⟨(R Z2264 u36 36),(R Z5834 u112 112),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3127 63),Z6611,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4330 u36 36) u100 100),Z7592,(R u15 Z622 15)⟩,⟨Z1542,Z5171,Z1542,Z1542⟩,⟨(R u113 Z2527 113),(R (R Z6047 u70 70) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R (R Z6802 u88 88) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4740 u76 76),(R Z7755 u110 110),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z5441 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),Z6246,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z6968 u70 70),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R Z7027 u70 70) u110 110),(R u65 Z23 65)⟩,⟨Z949,(R (R (R Z4774 u20 20) u36 36) u100 100),Z7809,Z949⟩,⟨(R u104 Z2006 104),(R Z5490 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6320,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,Z7166,(R u1 Z206 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u100 100),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2178,(R Z5745 u124 124),Z2178,Z2178⟩,⟨(R u26 Z2981 26),Z6500,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z471 26),Z4022,(R Z7523 u88 88),(R u26 Z471 26)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5058 u20 20),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2343 u110 110),(R Z5863 u112 112),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3197,Z6672,Z3197,Z3197⟩⟩,⟨⟨Z690,(R (R Z4514 u36 36) u100 100),Z7640,Z690⟩,⟨Z1645,(R Z5211 u20 20),Z1645,Z1645⟩,⟨(R u49 Z2549 49),(R (R Z6087 u70 70) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3322,Z6846,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7086 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4837,Z7852,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2099,(R Z5606 u124 124),Z2099,Z2099⟩,⟨(R u63 Z2826 63),(R Z6368 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3811,(R Z7339 u110 110),Z300⟩,⟨Z1287,(R Z4979 u76 76),Z1287,Z1287⟩,⟨Z2211,(R (R (R Z5770 u36 36) u100 100) u112 112),Z2211,Z2211⟩,⟨(R u63 Z3031 63),Z6548,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4092 u76 76),(R Z7545 u88 88),(R u15 Z524 15)⟩,⟨Z1482,Z5101,Z1482,Z1482⟩,⟨Z2371,(R Z5955 u70 70),Z2371,Z2371⟩,⟨(R Z3227 u110 110),(R Z6700 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4584 u36 36) u100 100) u124 124),Z7662,(R u15 Z728 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5264 u20 20) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),Z6122,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,(R Z6889 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,Z7108,(R u1 Z102 1)⟩,⟨(R u86 Z1059 86),(R (R Z4865 u36 36) u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2133,(R Z5661 u124 124),Z2133,Z2133⟩,⟨Z2874,Z6418,Z2874,Z2874⟩⟩,⟨⟨Z353,Z3856,Z7426,Z353⟩,⟨Z1349,(R Z5007 u76 76),Z1349,Z1349⟩,⟨Z2242,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2242,Z2242⟩,⟨Z3088,Z6572,Z3088,Z3088⟩⟩,⟨⟨Z584,Z4172,Z7568,Z584⟩,⟨(R u26 Z1512 26),(R Z5144 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2478 u40 40),(R Z6016 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),(R Z6734 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4716 u112 112) u124 124),Z7686,(R u79 Z751 79)⟩,⟨Z1808,(R Z5298 u20 20),Z1808,Z1808⟩,⟨Z2680,(R Z6155 u110 110),Z2680,Z2680⟩,⟨Z3456,(R (R Z6950 u70 70) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3706,Z7137,(R (R Z164 u20 20) u36 36)⟩,⟨Z1153,Z4902,Z1153,Z1153⟩,⟨Z2149,(R Z5705 u124 124),Z2149,Z2149⟩,⟨(R u49 Z2927 49),Z6454,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3883,(R Z7502 u88 88),(R u1 Z423 1)⟩,⟨Z1389,(R Z5035 u76 76),Z1389,Z1389⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5842,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3151 127),Z6618,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4454 u112 112),Z7604,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5176 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6052 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z6808,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4748 u76 76),Z7761,(R u15 Z768 15)⟩,⟨(R u102 Z1901 102),(R Z5452 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),Z6256,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,(R Z6973 u70 70),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R (R Z7033 u70 70) u110 110),(R u65 Z27 65)⟩,⟨Z960,(R Z4783 u20 20),(R Z7814 u110 110),Z960⟩,⟨Z2015,Z5496,Z2015,Z2015⟩,⟨(R u102 Z2787 102),(R Z6335 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7171,(R u65 Z233 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2185 u110 110),(R Z5749 u112 112),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3008,Z6516,Z3008,Z3008⟩⟩,⟨⟨(R u26 Z478 26),(R Z4042 u124 124),(R Z7528 u88 88),(R u26 Z478 26)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5066 u20 20),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2349,(R (R Z5869 u112 112) u124 124),Z2349,Z2349⟩,⟨Z3201,Z6682,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4542,Z7646,Z694⟩,⟨Z1655,(R (R Z5220 u20 20) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2569 113),(R Z6092 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R Z6859 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R Z7091 u88 88) u110 110),(R u1 Z44 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4848,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2107,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R (R Z6386 u88 88) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3817,Z7365,(R u15 Z315 15)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z4988 u76 76),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2218,(R (R Z5774 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z6555 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4110 u76 76),(R Z7556 u88 88),(R u79 Z551 79)⟩,⟨Z1494,Z5120,Z1494,Z1494⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z6708,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4644 u124 124),Z7673,(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5269 u20 20) u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),Z6132,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z6896 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,Z7116,(R u65 Z117 65)⟩,⟨(R u86 Z1111 86),Z4886,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2137,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2137,Z2137⟩,⟨(R Z2885 u40 40),Z6432,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z365,Z3863,Z7452,Z365⟩,⟨Z1362,(R Z5011 u76 76),Z1362,Z1362⟩,⟨Z2248,Z5818,Z2248,Z2248⟩,⟨Z3093,(R Z6588 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z588,Z4186,(R Z7574 u110 110),Z588⟩,⟨(R u86 Z1528 86),(R (R Z5150 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2511 49),Z6023,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z6745,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4724 u124 124),Z7696,(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),(R (R Z5309 u20 20) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),Z6162,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3464,(R (R (R Z6955 u70 70) u88 88) u110 110),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z173,Z3729,Z7147,Z173⟩,⟨Z1168,(R Z4910 u76 76),Z1168,Z1168⟩,⟨Z2153,(R (R Z5712 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u113 Z2946 113),Z6470,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3931,(R Z7507 u88 88),(R u65 Z437 65)⟩,⟨Z1394,(R Z5041 u76 76),Z1394,Z1394⟩,⟨Z2300,(R Z5847 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4466,(R Z7623 u110 110),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6062 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z6815,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4753,Z7767,(R u79 Z792 79)⟩,⟨Z1923,Z5458,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6272,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,(R (R Z6978 u70 70) u110 110),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z6999 u70 70),(R u1 Z8 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z4763,Z7786,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z5467 u36 36) u100 100),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨Z2753,Z6292,Z2753,Z2753⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3745,Z7158,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R (R Z4917 u76 76) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2165,(R Z5730 u124 124),Z2165,Z2165⟩,⟨(R u113 Z2956 113),Z6484,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3982 u20 20),(R Z7512 u88 88),(R u65 Z449 65)⟩,⟨Z1401,(R Z5050 u76 76),Z1401,Z1401⟩,⟨Z2314,(R Z5852 u124 124),Z2314,Z2314⟩,⟨Z3175,Z6656,Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4500 u112 112),Z7630,Z671⟩,⟨Z1623,(R (R Z5188 u112 112) u124 124),Z1623,Z1623⟩,⟨(R u49 Z2542 49),(R Z6071 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),Z6824,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7064 u110 110),(R u65 Z32 65)⟩,⟨Z967,Z4807,Z7842,Z967⟩,⟨(R u104 Z2066 104),(R (R Z5504 u112 112) u124 124),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6348,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z249,Z3773,(R Z7315 u88 88),Z249⟩,⟨Z1274,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2191,(R (R Z5762 u36 36) u100 100),Z2191,Z2191⟩,⟨(R Z3016 u90 90),Z6534,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4072 u76 76),(R (R Z7535 u88 88) u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1469,Z5089,Z1469,Z1469⟩,⟨Z2358,Z5902,Z2358,Z2358⟩,⟨Z3214,(R Z6690 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4568 u36 36) u100 100),Z7651,(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5244 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R Z6099 u70 70),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3353,Z6876,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3639,Z7096,(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4857 u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2115,(R Z5645 u124 124),Z2115,Z2115⟩,⟨(R u127 Z2852 127),(R Z6398 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R Z7401 u88 88),(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z4997 u76 76),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2230,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2230,Z2230⟩,⟨(R Z3068 u124 124),Z6562,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z567,(R Z4120 u76 76),(R (R Z7561 u88 88) u110 110),Z567⟩,⟨Z1500,Z5126,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5996,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6718 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4680 u112 112),Z7679,(R u79 Z744 79)⟩,⟨Z1782,(R (R (R Z5274 u20 20) u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6140,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R (R Z6918 u70 70) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z7127,(R u65 Z129 65)⟩,⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R Z4894 u112 112),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,⟨Z2142,(R Z5694 u112 112),Z2142,Z2142⟩,⟨(R u104 Z2899 104),Z6440,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 Z386 104),Z3874,(R Z7495 u88 88),(R u104 Z386 104)⟩,⟨Z1370,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1370,Z1370⟩,⟨Z2258,(R Z5826 u124 124),Z2258,Z2258⟩,⟨Z3124,Z6607,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4215 u20 20) u36 36) u100 100),Z7585,(R u15 Z619 15)⟩,⟨Z1536,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1536,Z1536⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6039 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3260 127),(R Z6796 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4736 u76 76),Z7743,(R u15 Z761 15)⟩,⟨Z1886,(R (R Z5433 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2701 49),Z6236,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,(R Z6961 u70 70),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R (R Z7012 u70 70) u110 110),(R u65 Z20 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4769 u20 20),Z7796,(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2001 u40 40),(R (R Z5472 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2775 u22 22),Z6312,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3756,(R Z7163 u110 110),(R u1 Z199 1)⟩,⟨Z1191,(R (R Z4922 u20 20) u76 76),Z1191,Z1191⟩,⟨Z2172,(R Z5739 u112 112),Z2172,Z2172⟩,⟨(R u26 Z2972 26),Z6494,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z459,(R (R Z4010 u36 36) u100 100),(R Z7520 u88 88),Z459⟩,⟨(R u26 Z1410 26),(R (R Z5054 u76 76) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2340,(R Z5857 u112 112),Z2340,Z2340⟩,⟨Z3194,Z6667,Z3194,Z3194⟩⟩,⟨⟨Z686,(R Z4508 u124 124),Z7635,Z686⟩,⟨Z1630,(R Z5192 u124 124),Z1630,Z1630⟩,⟨(R u49 Z2546 49),(R Z6082 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7083 u88 88),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z4828 u36 36) u100 100),Z7846,Z1006⟩,⟨Z2084,(R (R Z5588 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2806,(R Z6362 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3799,Z7333,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R Z4963 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2203,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2203,Z2203⟩,⟨(R u63 Z3023 63),Z6539,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,(R Z4080 u76 76),(R Z7541 u88 88),Z512⟩,⟨Z1479,(R Z5098 u112 112),Z1479,Z1479⟩,⟨Z2367,Z5930,Z2367,Z2367⟩,⟨(R Z3224 u110 110),(R Z6695 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R (R Z4576 u36 36) u100 100) u112 112),Z7658,(R (R Z723 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5254 u20 20) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6116 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3373,Z6883,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z7105,(R u1 Z91 1)⟩,⟨(R u86 Z1053 86),(R (R Z4862 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,(R Z5650 u124 124),Z2125,Z2125⟩,⟨Z2863,Z6410,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z344 79),Z3847,Z7411,(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2238,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2238,Z2238⟩,⟨Z3085,Z6568,Z3085,Z3085⟩⟩,⟨⟨Z579,(R (R Z4150 u36 36) u100 100),(R Z7565 u88 88),Z579⟩,⟨(R u26 Z1506 26),(R (R Z5138 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2467,Z6012,Z2467,Z2467⟩,⟨(R u127 Z3248 127),(R (R Z6727 u70 70) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4704 u124 124),(R Z7683 u110 110),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R (R Z5294 u20 20) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2669 u20 20),Z6150,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,(R (R Z6947 u70 70) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3701,Z7134,Z146⟩,⟨Z1136,(R (R Z4899 u112 112) u124 124),Z1136,Z1136⟩,⟨Z2146,(R Z5702 u112 112),Z2146,Z2146⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R Z7499 u88 88),(R u1 Z414 1)⟩,⟨Z1381,(R Z5031 u76 76),Z1381,Z1381⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z5838,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3128 63),Z6612,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4364 u124 124),Z7594,(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),Z5173,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2528 113),(R (R Z6048 u70 70) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z6804 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7757,(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),Z5442,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2717 49),Z6248,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3496,(R Z6970 u70 70),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7028 u70 70),(R u65 Z24 65)⟩,⟨Z950,(R Z4777 u20 20),Z7810,Z950⟩,⟨(R u104 Z2007 104),Z5491,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6328,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3761,(R Z7168 u110 110),(R u1 Z211 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z4930 u20 20) u76 76),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2182,Z5746,Z2182,Z2182⟩,⟨(R u26 Z2984 26),Z6504,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z472,Z4026,(R Z7525 u88 88),Z472⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5060 u20 20),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2344 u110 110),(R (R Z5864 u112 112) u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3198,(R Z6675 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z691,(R (R Z4516 u36 36) u100 100),Z7641,Z691⟩,⟨Z1648,(R (R (R Z5212 u20 20) u36 36) u100 100),Z1648,Z1648⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6088 u70 70) u110 110),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3323,Z6847,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3617,(R Z7087 u88 88),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4839 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2102,(R (R Z5609 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u127 Z2834 127),(R Z6370 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3813,Z7341,(R u15 Z308 15)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z4980 u76 76),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2212,(R (R Z5771 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u63 Z3036 63),Z6551,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4096 u76 76),(R Z7552 u88 88),(R u15 Z529 15)⟩,⟨Z1483,Z5115,Z1483,Z1483⟩,⟨(R Z2372 u38 38),Z5958,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3228 u110 110),Z6702,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4586 u36 36) u100 100),(R Z7663 u110 110),(R u15 Z731 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5265 u20 20),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6128,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R Z6892 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z7110,(R u1 Z104 1)⟩,⟨Z1063,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1063,Z1063⟩,⟨Z2134,(R (R Z5667 u36 36) u100 100),Z2134,Z2134⟩,⟨(R Z2882 u40 40),Z6420,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z354,Z3858,Z7429,Z354⟩,⟨Z1355,(R (R Z5008 u76 76) u112 112),Z1355,Z1355⟩,⟨Z2243,(R (R Z5787 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3089,Z6580,Z3089,Z3089⟩⟩,⟨⟨Z585,(R Z4176 u112 112),Z7569,Z585⟩,⟨(R u26 Z1513 26),Z5145,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2479 u40 40),Z6018,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),Z6735,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4718 u112 112),Z7687,(R u79 Z752 79)⟩,⟨Z1811,(R (R Z5305 u20 20) u124 124),Z1811,Z1811⟩,⟨Z2686,(R Z6156 u110 110),Z2686,Z2686⟩,⟨Z3458,(R (R Z6951 u70 70) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3716,(R Z7141 u110 110),(R (R Z165 u20 20) u36 36)⟩,⟨Z1154,(R Z4903 u124 124),Z1154,Z1154⟩,⟨Z2150,(R (R Z5709 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2932 49),Z6456,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3884,(R Z7503 u88 88),(R u1 Z424 1)⟩,⟨Z1390,(R Z5037 u76 76),Z1390,Z1390⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z5843 u112 112),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3152 127),Z6619,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4456 u112 112),Z7609,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5177,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6054 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),Z6809,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z784,(R (R Z4749 u76 76) u124 124),Z7762,Z784⟩,⟨(R u102 Z1905 102),Z5453,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),Z6260,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,(R Z6974 u70 70),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7034 u70 70),(R u65 Z28 65)⟩,⟨Z961,Z4800,Z7817,Z961⟩,⟨Z2016,(R Z5497 u124 124),Z2016,Z2016⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6336 u110 110),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7172,(R u65 Z237 65)⟩,⟨(R u26 Z1241 26),(R (R Z4936 u20 20) u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2186,(R Z5750 u124 124),Z2186,Z2186⟩,⟨(R Z3012 u124 124),(R Z6519 u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z481,(R Z4044 u124 124),(R Z7529 u88 88),Z481⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5069 u20 20) u112 112),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2351,(R Z5870 u112 112),Z2351,Z2351⟩,⟨Z3203,Z6683,Z3203,Z3203⟩⟩,⟨⟨Z695,(R Z4547 u124 124),Z7647,Z695⟩,⟨(R Z1656 u88 88),(R Z5221 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2570 113),(R Z6094 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3632,(R Z7092 u88 88),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R (R Z4849 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2108,(R (R Z5616 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R (R Z6387 u88 88) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7376,(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z4989 u76 76) u124 124),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2219,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z6556 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4114 u76 76) u124 124),(R (R Z7557 u88 88) u110 110),(R u79 Z555 79)⟩,⟨Z1495,Z5121,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5982,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z6711,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4646,(R Z7674 u110 110),(R u15 Z737 15)⟩,⟨(R u102 Z1755 102),(R (R (R Z5270 u20 20) u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2624 113),Z6135,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3413,(R (R Z6897 u70 70) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,Z7117,(R u65 Z118 65)⟩,⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R Z4887 u124 124),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,⟨Z2138,(R (R Z5671 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2886,(R Z6434 u110 110),Z2886,Z2886⟩⟩,⟨⟨Z367,Z3864,(R Z7489 u88 88),Z367⟩,⟨Z1363,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1363,Z1363⟩,⟨Z2249,(R Z5819 u112 112),Z2249,Z2249⟩,⟨Z3094,Z6592,Z3094,Z3094⟩⟩,⟨⟨Z589,Z4188,Z7577,Z589⟩,⟨Z1529,(R (R Z5151 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2514 49),Z6026,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z6746,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4726,Z7726,(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),(R (R Z5310 u20 20) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6163,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3465,(R (R Z6956 u70 70) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z179,Z3733,(R Z7148 u110 110),Z179⟩,⟨Z1171,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1171,Z1171⟩,⟨Z2154,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2154,Z2154⟩,⟨(R u113 Z2947 113),Z6472,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3935 u36 36) u100 100),(R (R Z7508 u88 88) u110 110),(R u65 Z440 65)⟩,⟨(R u26 Z1395 26),(R (R Z5043 u76 76) u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2301,(R (R Z5848 u112 112) u124 124),Z2301,Z2301⟩,⟨(R u127 Z3163 127),Z6624,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4468,Z7624,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5184,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6063 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6816,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4755,Z7768,(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5460 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2743 113),Z6276,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R Z6979 u70 70),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35509 ok35509)
