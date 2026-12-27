import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s29881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047908880) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 927825094175735832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1135024767532761174) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547829) (lf 8560054936911655288840) (lf 16443547829) (lf 16443547829))) (node (node (lf 900803498022609030) (lf 819754099167117364) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8929061901273685835922) (lf 7896134290838605381660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 122606686879764) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 101162317971476) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 119859854639194) (lf 14161436819) (lf 14161436819)) (node (lf 101717107974297) (lf 1135030259721961512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925349) (lf 1004411580500721714) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1098969576329019430) (lf 3260709) (lf 3260709))) (node (node (lf 12684894365) (lf 702645109048705048) (lf 12684894365) (lf 12684894365)) (node (lf 565315) (lf 963872582892437562) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 122609103142986) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 882806687940509752) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597575) (lf 927831143637172248) (lf 1597575) (lf 1597575)) (node (lf 3154468875) (lf 112160655343644) (lf 3154468875) (lf 3154468875)) (node (lf 1071978770998051014) (lf 1008919574282502222) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306077785) (lf 7453331357280361742344) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13758505099) (lf 963877535123947578) (lf 13758505099) (lf 13758505099)) (node (lf 103916265447603) (lf 1008905279020367912) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569883) (lf 115455096930324) (lf 14698569883) (lf 14698569883)) (node (lf 8658067569) (lf 127550328799252) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282175639) (lf 8264825971336519286800) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 927851486481334324) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 1004418177973239864) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 7453331375972059414570) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 83570937102360) (lf 1269903) (lf 1269903)) (node (lf 13490495621) (lf 138552156323904) (lf 13490495621) (lf 13490495621)) (node (lf 16175194287) (lf 7248535632) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 1044936275868319800) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 927831143905607708) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 122606687084582) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599019) (lf 909801898767892488) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301723143) (lf 138551552344128) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669479) (lf 117653516058664) (lf 135802102669479) (lf 135802102669479)) (node (lf 2072801) (lf 1004411579695415334) (lf 2072801) (lf 2072801)) (node (lf 3285391) (lf 6936777503711955402790) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462601) (lf 7896017190651223769104) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107771) (lf 8265105214304626065460) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 1099000917242314812) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 891806191956049962) (lf 3473729) (lf 3473729))) (node (node (lf 4362346513) (lf 837753097870065688) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489772093634) (lf 13691846776) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248952553) (lf 127550597431391) (lf 17248952553) (lf 17248952553)) (node (lf 3457393) (lf 1044938474623008828) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 117658683621416) (lf 13356032135) (lf 13356032135)) (node (lf 1966224) (lf 85769960554524) (lf 1966224) (lf 1966224)) (node (lf 1761367) (lf 846751500964691976) (lf 1761367) (lf 1761367)) (node (lf 14020102025498824900668) (lf 1098969576328445972) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1187983) (lf 13691805816) (lf 1187983) (lf 1187983)) (node (lf 35737953558553) (lf 123158993305640) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 882798991828877354) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 9002857875967457067046) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 1080973871396290576) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198964) (lf 963870383869182006) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282160193960349040680) (lf 1098986069003329604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162443) (lf 8560136024794692288562) (lf 3162443) (lf 3162443))) (node (node (lf 1315106070263562244) (lf 963880281621315608) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 50033081278475) (lf 1135026966287581274) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 7231871349203642138632) (lf 16577880243) (lf 16577880243)) (node (lf 3375485) (lf 1098986069003436100) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 90119) (lf 107212048367632) (lf 90119) (lf 90119)) (node (lf 2751782921) (lf 963853891194765336) (lf 2751782921) (lf 2751782921)) (node (lf 1679557) (lf 1080987069562355808) (lf 1679557) (lf 1679557)) (node (lf 8121147479) (lf 801715505831755784) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033287691) (lf 837769597188259894) (lf 5033287691) (lf 5033287691)) (node (lf 3557187605) (lf 963856090218020892) (lf 3557187605) (lf 3557187605)) (node (lf 1549304248956297302) (lf 105015708942356) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2105535) (lf 909830483788398612) (lf 2105535) (lf 2105535))) (node (node (lf 83417800140907063963435012) (lf 123156242038880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416630936) (lf 112163609231406) (lf 12416630936) (lf 12416630936)) (node (lf 1925351) (lf 122607492595762) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 801734197529428010) (lf 3211559) (lf 3211559))) (node (node (lf 516129) (lf 8264843990133075312664) (lf 516129) (lf 516129)) (node (lf 1614019) (lf 113263120072768) (lf 1614019) (lf 1614019)) (node (lf 1126030764498567338) (lf 1044946171204460618) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211609) (lf 891813888537444408) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 1008895936929988632) (lf 1335443) (lf 1335443)) (node (lf 129204361715851) (lf 1008892084880736284) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 8265123247394833252438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66527500640313) (lf 8560136001704948105224) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13758603409) (lf 13691543616) (lf 13758603409) (lf 13758603409)) (node (lf 103366442524850) (lf 112162400288808) (lf 103366442524850) (lf 103366442524850)) (node (lf 9224371956382669815962) (lf 127558314950676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034785) (lf 127550597431316) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 900805697044971536) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1080973873812209716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 122607895412792) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 846770195682263082) (lf 3506487) (lf 3506487))) (node (node (lf 1564823) (lf 900818891721572376) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 117655797940288) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911023) (lf 122609640079442) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 8560172059089269456956) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764803079) (lf 1080953531236483100) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 900822190524940316) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 107764958093380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 1098953083654373384) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 113263121031246) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418967) (lf 8053588008) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980385949) (lf 122606687289382) (lf 16980385949) (lf 16980385949)) (node (lf 3178761) (lf 6936804525309719674918) (lf 3178761) (lf 3178761))) (node (node (lf 101165808427158) (lf 837748699823554576) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311925) (lf 9298167918430513791028) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 107758515519556) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 93464394596394) (lf 3178821) (lf 3178821))) (node (node (lf 10805813393) (lf 837753101628162072) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 1008919579651211342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255348851) (lf 134153237332076) (lf 8255348851) (lf 8255348851)) (node (lf 3178869) (lf 9003056046445689634876) (lf 3178869) (lf 3178869)))) (node (node (node (lf 79790579942186610048679940) (lf 131952334995496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11289920815357093109778) (lf 981894680399265820) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 65426915254343) (lf 1004411577682149384) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249050869) (lf 93463857414164) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319057) (lf 1008919579315667022) (lf 1319057) (lf 1319057)) (node (lf 66524279136281) (lf 963883575726948392) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450662432) (lf 105014769614890) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3424537) (lf 8560181054193896308774) (lf 3424537) (lf 3424537))) (node (node (lf 14698373275) (lf 963882480107700240) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 927843783054721082) (lf 532543) (lf 532543)) (node (lf 132506789388489) (lf 122608834707526) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490127) (lf 9002893911361545863218) (lf 3490127) (lf 3490127))) (node (node (lf 56628540153895) (lf 109961364307992) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 131954818089072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 747672310840082440) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506557) (lf 1044943972449714246) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 89620398538776) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 981868289704280088) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139599) (lf 1135039061183922288) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880247) (lf 7305739390291907379208) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269899) (lf 981884785264377910) (lf 1269899) (lf 1269899)) (node (lf 3825639445) (lf 109962840096808) (lf 3825639445) (lf 3825639445)) (node (lf 1794139) (lf 107764957872148) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 1044938474622779412) (lf 2023663) (lf 2023663))) (node (node (lf 10182836931262867980292) (lf 1135039058432458864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 7600896326860307644468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 1099000916571226162) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 7305739408983605051434) (lf 3391789) (lf 3391789))) (node (node (lf 778267) (lf 83567179005976) (lf 778267) (lf 778267)) (node (lf 1613893) (lf 13422755904) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1098989367538212938) (lf 1957999) (lf 1957999)) (node (lf 3440987) (lf 101160975990840) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73733) (lf 1134996726496591896) (lf 73733) (lf 73733)) (node (lf 1053937981793255562) (lf 900815593455075356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192721) (lf 9298167937122211463254) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643749955258445145505848) (lf 8560172030501967134728) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 112159850840196) (lf 117660831105088) (lf 112159850840196) (lf 112159850840196)) (node (lf 1499191) (lf 1135007169977434152) (lf 1499191) (lf 1499191)) (node (lf 15101288605) (lf 134148203995156) (lf 15101288605) (lf 15101288605)) (node (lf 8657838145) (lf 7231889380094826070054) (lf 8657838145) (lf 8657838145))) (node (node (lf 1253401) (lf 79169132494864) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 963882482523619380) (lf 1548349) (lf 1548349)) (node (lf 827461) (lf 1004410481660166204) (lf 827461) (lf 827461)) (node (lf 3440955) (lf 882798991359115306) (lf 3440955) (lf 3440955))) (node (node (lf 8191210140627507527822) (lf 8043591147639215128600) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 131949449314368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 1099000918718709842) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178857) (lf 891816087560699964) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 95668450738216) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 16309248211) (lf 127558314950719) (lf 16309248211) (lf 16309248211)) (node (lf 2072701) (lf 74774039166984) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 131954818441328) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 117661166649384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980222109) (lf 122606687453222) (lf 16980222109) (lf 16980222109)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 112159850233872) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 100063611715638) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 1004418178778546244) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 93465736839210) (lf 3293509) (lf 3293509))) (node (node (lf 1008894837687255184) (lf 927825091357048856) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 128106595131529) (lf 981902379933450326) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255332435) (lf 828737101985120264) (lf 8255332435) (lf 8255332435)) (node (lf 3252619) (lf 909834884116725828) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098951421958) (lf 837765199141748782) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 133602945179827) (lf 1135017067730141212) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164807) (lf 74773166751752) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 882803388063301652) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1812111379) (lf 981902379597906006) (lf 1812111379) (lf 1812111379)) (node (lf 31339638497305) (lf 1080981565829988392) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 122606955724842) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 91265371340838) (lf 3522845) (lf 3522845))) (node (node (lf 1279055281669775386) (lf 7896134284241535614992) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1564859) (lf 1135009369000771642) (lf 1564859) (lf 1564859)) (node (lf 131957033582792) (lf 1044943972181205062) (lf 131957033582792) (lf 131957033582792)) (node (lf 3260753) (lf 1098976173398556722) (lf 3260753) (lf 3260753))) (node (node (lf 10847144912193109426215) (lf 981896879154085912) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 129207314784459) (lf 981897982155374670) (lf 129207314784459) (lf 129207314784459)) (node (lf 13724918087124272316468) (lf 6789167505832317108232) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3408255) (lf 7248478288) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 109962102767640) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 1080947481506611224) (lf 57728185999369) (lf 57728185999369)) (node (lf 43435743043599) (lf 963883578008715342) (lf 43435743043599) (lf 43435743043599)) (node (lf 1112522164304265398) (lf 8560117987306438590472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11476885643) (lf 102265520652346) (lf 11476885643) (lf 11476885643)) (node (lf 7852236853) (lf 109963242799144) (lf 7852236853) (lf 7852236853)) (node (lf 12765696389844702937114) (lf 111057050353684) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1958079) (lf 107759387836436) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 684626312492679184) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 1008905279020466228) (lf 103916399583387) (lf 103916399583387)) (node (lf 1597603) (lf 1004411580903374904) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 8560118005998136262698) (lf 3162419) (lf 3162419))) (node (node (lf 1319055) (lf 963853888912687128) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 119860458373184) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110620845065368920025317422) (lf 6376063056) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375457) (lf 945857082723811384) (lf 3375457) (lf 3375457)))) (node (node (node (lf 565253) (lf 837759151358033948) (lf 565253) (lf 565253)) (node (lf 892971) (lf 918833290499489820) (lf 892971) (lf 892971)) (node (lf 12396716473473078771728) (lf 1008926171352268890) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389615675) (lf 891787500258377736) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 131952334995520) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1135009369000722472) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980336845) (lf 1004400584578973734) (lf 16980336845) (lf 16980336845)) (node (lf 141304157569248) (lf 765703202024013862) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 48932092846101) (lf 1008885487810969616) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311931) (lf 112162266611764) (lf 68723839311931) (lf 68723839311931)) (node (lf 134155989721284) (lf 122608163684412) (lf 134155989721284) (lf 134155989721284)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 819738699360550936) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 117661436018774) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132323242088) (lf 7248535640) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342697) (lf 103359999246396) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208351879) (lf 13423108136) (lf 11208351879) (lf 11208351879)) (node (lf 1425552) (lf 112160655540252) (lf 1425552) (lf 1425552)) (node (lf 2007251) (lf 860280996443275272) (lf 2007251) (lf 2007251)) (node (lf 114852675792889672658419772) (lf 801731996492808212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1187857) (lf 123158993854560) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 13422755880) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 1004400584847409194) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 7748479278952925855782) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 112163608985616) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665309) (lf 109963377573942) (lf 103916399665309) (lf 103916399665309)) (node (lf 1908841) (lf 107764958199876) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 828760193877082162) (lf 3227975) (lf 3227975))) (node (node (lf 434217) (lf 83570937298968) (lf 434217) (lf 434217)) (node (lf 1044945627757707400) (lf 1135024767264325718) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846332147) (lf 74774038609928) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 107759387934788) (lf 3506553) (lf 3506553)))) (node (node (node (lf 110511187435657) (lf 981880387217866798) (lf 110511187435657) (lf 110511187435657)) (node (lf 6863008549520194945170) (lf 1008918477186793500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 105012488142856) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007735) (lf 846777889042399252) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 1135024766928781398) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 119854821228584) (lf 66524816023593) (lf 66524816023593)) (node (lf 843843) (lf 1004406082942500914) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 945847188461338662) (lf 3490079) (lf 3490079))) (node (node (lf 1286299) (lf 963849493148254224) (lf 1286299) (lf 1286299)) (node (lf 11806492703664705601592) (lf 1135017069743407162) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 122608834936902) (lf 7315742795) (lf 7315742795)) (node (lf 3195219) (lf 8560136028093227171896) (lf 3195219) (lf 3195219))) (node (node (lf 100617059360903) (lf 1135019266484961304) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314768011) (lf 981902380201885782) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662517) (lf 7453250292487068925960) (lf 16443662517) (lf 16443662517)) (node (lf 102265520676922) (lf 127550597431384) (lf 102265520676922) (lf 102265520676922)))))) (node (node (node (node (node (lf 90117) (lf 112161125957648) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 8043744270026546003992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 1008926176989413466) (lf 13758980293) (lf 13758980293)) (node (lf 1135041812513980596) (lf 765686710691774472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 900803498022609028) (lf 98966985769012) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1482805) (lf 8265069172313467502620) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 105014769303572) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105591) (lf 1098979471933243412) (lf 2105591) (lf 2105591))) (node (node (lf 945853788618670227) (lf 1135026963804553306) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717040857240) (lf 131949449314344) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990885) (lf 1004413779524010034) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 6789203553321033809962) (lf 3309861) (lf 3309861))) (node (node (lf 1548445) (lf 900805697581842456) (lf 1548445) (lf 1548445)) (node (lf 581699) (lf 981886981401952314) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1004418179181199434) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 882806689282687032) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 927848735823216664) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 927827290380107804) (lf 7181033515) (lf 7181033515)) (node (lf 999912930287337614) (lf 9298167932724164952142) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077753) (lf 846751502105542664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13758603403) (lf 1008908582051905594) (lf 13758603403) (lf 13758603403)) (node (lf 134702591025331) (lf 1080962874132037672) (lf 134702591025331) (lf 134702591025331)) (node (lf 16846119115) (lf 122609640030228) (lf 16846119115) (lf 16846119115)) (node (lf 8658067553) (lf 7248412692) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429659287) (lf 684626316250775568) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 963880283500363828) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 105015709204536) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 846770193803214890) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 1134990677302902808) (lf 1564827) (lf 1564827)) (node (lf 15369609413) (lf 963883575726948416) (lf 15369609413) (lf 15369609413)) (node (lf 16040943823) (lf 134148203995216) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 1098979471933669432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 963877533110681628) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 918834390011133980) (lf 61026049777679) (lf 61026049777679)) (node (lf 12470512453668972421186) (lf 122607492390962) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980598971) (lf 74772696924168) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 13691846819) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669463) (lf 119852807749672) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843357) (lf 1004413778718703654) (lf 1843357) (lf 1843357)) (node (lf 3318163) (lf 801731998506172454) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 8043591143241168617488) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860061) (lf 8265123228703135580212) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927719) (lf 1004411581708681284) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 909820589123387434) (lf 3506497) (lf 3506497))) (node (node (lf 6509830161) (lf 918836588765986840) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 138552156946556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140753663541480) (lf 127558314983528) (lf 140753663541480) (lf 140753663541480)) (node (lf 3482023) (lf 103361341489212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 117660831105064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1134992876326354972) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1004406080123928584) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599029) (lf 828755793682972692) (lf 16980599029) (lf 16980599029))) (node (node (lf 9731956873) (lf 963883580894396494) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023607) (lf 131955086458920) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 891817740988891178) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 882796791798988838) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 109960827437072) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 1008906380142968886) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196222757368004648) (lf 1099000917779185732) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195211) (lf 846774593728774194) (lf 3195211) (lf 3195211))) (node (node (lf 1368103) (lf 981894680130830360) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 1080987069293920352) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 7305658325498614562824) (lf 16846315731) (lf 16846315731)) (node (lf 3391869) (lf 909835983628353606) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155655) (lf 1134996725959720976) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 9298122867041077215256) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 123158993502304) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 801715507710803976) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033385995) (lf 100066497396790) (lf 5033385995) (lf 5033385995)) (node (lf 7852171315) (lf 8265123215508996046876) (lf 7852171315) (lf 7852171315)) (node (lf 1549291054346977304) (lf 122607894986772) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2056439) (lf 103359462211604) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 123158389522528) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416614552) (lf 963880283097710638) (lf 12416614552) (lf 12416614552)) (node (lf 1990887) (lf 1044957721042681906) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 8560090984400371990570) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 702645112806801432) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 119860189937728) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 1044957722653294666) (lf 8389501035) (lf 8389501035)) (node (lf 3277145) (lf 909828285704781880) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 1008913529116033048) (lf 1597587) (lf 1597587)) (node (lf 129205167022219) (lf 1080949679992406044) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192783) (lf 981902374564741206) (lf 62128917192783) (lf 62128917192783)) (node (lf 113643749955258445950943288) (lf 846751503984590856) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13758603397) (lf 13691805760) (lf 13758603397) (lf 13758603397)) (node (lf 134152768102578) (lf 1008906378532012072) (lf 134152768102578) (lf 134152768102578)) (node (lf 1843419) (lf 12818677780) (lf 1843419) (lf 1843419)) (node (lf 8658034753) (lf 6567806593440074252326) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 918820095554453520) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 109963243356212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893029) (lf 1098983324787834936) (lf 893029) (lf 893029)) (node (lf 3326265) (lf 7305793452179133595690) (lf 3326265) (lf 3326265))) (node (node (lf 1826967) (lf 918833290231054360) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 1080983764853276736) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040714415) (lf 1044950569250971730) (lf 16040714415) (lf 16040714415)) (node (lf 3260771) (lf 882808888305942588) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617368583) (lf 89620667629596) (lf 2617368583) (lf 2617368583)) (node (lf 11745452175) (lf 918836589034422300) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 122608834625599) (lf 14698602707) (lf 14698602707)) (node (lf 16846250171) (lf 945830694444744712) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 117661167542358) (lf 13892722831) (lf 13892722831)) (node (lf 135801968320663) (lf 138546787123240) (lf 135801968320663) (lf 135801968320663)) (node (lf 2072781) (lf 1044926379995160614) (lf 2072781) (lf 2072781)) (node (lf 3211529) (lf 7305739406784581795878) (lf 3211529) (lf 3211529))) (node (node (lf 101165338640520) (lf 900822189719633936) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 1135006070466347060) (lf 4362575901) (lf 4362575901)) (node (lf 15638257863) (lf 122608700489796) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1044928579018293290) (lf 3195205) (lf 3195205))) (node (node (lf 10805780625) (lf 9297996766251510611992) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147973) (lf 1080977173689270350) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679251) (lf 134148204101727) (lf 7852679251) (lf 7852679251)) (node (lf 3195253) (lf 1098981670956924988) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9739988966106397196292) (lf 10939727912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11289920815357227327506) (lf 1008916278163537948) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 48934106488855) (lf 105012487913480) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719037) (lf 1044928579017981972) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805715081) (lf 113260637388878) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542185) (lf 113257751363624) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450596896) (lf 93464864358442) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 891803992932794406) (lf 3490073) (lf 3490073))) (node (node (lf 8043618171440365453450) (lf 1008918476381487120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 1008908577555349562) (lf 516155) (lf 516155)) (node (lf 131957033582820) (lf 1004418178912763974) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178833) (lf 8560181060790966075442) (lf 3178833) (lf 3178833))) (node (node (lf 56627600613383) (lf 1135017067461705752) (lf 56627600613383) (lf 56627600613383)) (node (lf 120410416455883) (lf 1135039060915486832) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157)) (node (lf 3539325) (lf 111057922883658) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 837759151089598488) (lf 1138821) (lf 1138821)) (node (lf 3825541129) (lf 8855446045267516456984) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806791) (lf 8043744299713359953998) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781975) (lf 7453313342881852227592) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 1008906383028650038) (lf 1400971) (lf 1400971)) (node (lf 7852204085) (lf 112161863352360) (lf 7852204085) (lf 7852204085)) (node (lf 50033349713947) (lf 107758515421204) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023647) (lf 103361341259796) (lf 2023647) (lf 2023647))) (node (node (lf 10182836931263069331460) (lf 138551552344184) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916399648939) (lf 109963242897460) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 1004406083345154104) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 828755795293700138) (lf 3457325) (lf 3457325))) (node (node (lf 86441664369572614215221262) (lf 109961363652632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 178127595151426) (lf 138551887888448) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023)) (node (lf 3490139) (lf 1044936275599687736) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 89620666974236) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 6862999529118679597084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890756686) (lf 1080981566367072342) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 113643749955257345633878072) (lf 882780301003620360) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 112160656195722) (lf 119859854393408) (lf 112160656195722) (lf 112160656195722)) (node (lf 31339772796967) (lf 109963645501480) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794253) (lf 134155384815636) (lf 1794253) (lf 1794253)) (node (lf 17249050865) (lf 7305676356389798494246) (lf 17249050865) (lf 17249050865))) (node (node (lf 48929945346069) (lf 109960826781712) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738222026805) (lf 981896881033134132) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 1004411581171810364) (lf 16443580645) (lf 16443580645)) (node (lf 3473723) (lf 8560172049193664806954) (lf 3473723) (lf 3473723))) (node (node (lf 2214830105) (lf 8264952076524132401176) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 1135039055815114816) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856946257) (lf 127550328922200) (lf 62129856946257) (lf 62129856946257)) (node (lf 3211625) (lf 7748542341442337062972) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 100066497314856) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 837755300651417628) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698569875) (lf 105012487421960) (lf 14698569875) (lf 14698569875)) (node (lf 68727732084845) (lf 1044909887589253128) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706439) (lf 13423108216) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 119860189937704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266031079580) (lf 1098969576328912934) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3326217) (lf 828753598149492774) (lf 3326217) (lf 3326217))) (node (node (lf 1946378251) (lf 1008885487811166224) (lf 1946378251) (lf 1946378251)) (node (lf 8389107765) (lf 112163609296950) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 107758515585092) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 1044928579286925354) (lf 3342661) (lf 3342661))) (node (node (lf 1368227) (lf 963853888912883736) (lf 1368227) (lf 1368227)) (node (lf 127556839325892) (lf 1008923977697722454) (lf 127556839325892) (lf 127556839325892)) (node (lf 8255332403) (lf 846751500763037704) (lf 8255332403) (lf 8255332403)) (node (lf 3375481) (lf 945863679390908484) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740061028098951421956) (lf 95668450885678) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102816485367955) (lf 927853683893977116) (lf 102816485367955) (lf 102816485367955)) (node (lf 118211661586583) (lf 122604674023432) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056891) (lf 97861903990804) (lf 1056891) (lf 1056891))) (node (node (lf 3422724115) (lf 1008923975214694486) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 117655797940264) (lf 66524279119913) (lf 66524279119913)) (node (lf 942181) (lf 1044957720505810986) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 1044926379995037734) (lf 3359007) (lf 3359007))) (node (node (lf 1279055281468424212) (lf 927820696129224720) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1564855) (lf 927851486883987514) (lf 1564855) (lf 1564855)) (node (lf 131957033566408) (lf 1044957722384859206) (lf 131957033566408) (lf 131957033566408)) (node (lf 3293521) (lf 1044932977333436466) (lf 3293521) (lf 3293521))) (node (node (lf 10847144907794660253702) (lf 1008918476918358040) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129206375243915) (lf 1008919579919646798) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724936101522781798452) (lf 6936741458422261956616) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3506559) (lf 127550597431376) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 109964250251288) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 1134990677303558168) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100949364644899552838074382) (lf 9298122896727891165262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528440393833) (lf 828737105475076104) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624369291) (lf 107214866481210) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299797) (lf 112162266054696) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825607806998102042) (lf 122609103093780) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445859000902036996286) (lf 1098986069003108372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 900803498021683216) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 1080962874132135988) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 1004413779926663224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 828755797172748330) (lf 3195187) (lf 3195187))) (node (node (lf 1564833) (lf 981868287690604568) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 123158993305664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 14965997648) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 1044936275599753272) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122437) (lf 89620667170844) (lf 1122437) (lf 1122437)) (node (lf 7315365931) (lf 7600869292068403839004) (lf 7315365931) (lf 7315365931)) (node (lf 1513271053890756624) (lf 1080987063925211232) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8255332443) (lf 909801896888844296) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154255887) (lf 131954482479168) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 13422297128) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698520733) (lf 1004403883113906214) (lf 14698520733) (lf 14698520733)) (node (lf 3162371) (lf 8560054953404329705510) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846089) (lf 79172890591248) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064504349) (lf 1135019268364009524) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 1044938474622804028) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 891806190077001770) (lf 3375425) (lf 3375425))) (node (node (lf 2214797329) (lf 918834389742698520) (lf 2214797329) (lf 2214797329)) (node (lf 118210990497927) (lf 119860459274330) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242064) (lf 14966161496) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244397) (lf 1044938474622943292) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 13423370280) (lf 13355835527) (lf 13355835527)) (node (lf 1966254) (lf 927827290380304412) (lf 1966254) (lf 1966254)) (node (lf 16443400389) (lf 1004400582565707784) (lf 16443400389) (lf 16443400389)) (node (lf 14020102025499227619388) (lf 846767993437601812) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1224996691971784712) (lf 123158993305667) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772813353) (lf 138551887888424) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 1004403883382341674) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 846767995316830246) (lf 3522833) (lf 3522833))) (node (node (lf 10537361555) (lf 927851484065415184) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021045) (lf 1008918478931623990) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243881) (lf 107759388057668) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260743) (lf 9002839868166017318962) (lf 3260743) (lf 3260743))) (node (node (lf 335877) (lf 1134990677303099416) (lf 335877) (lf 335877)) (node (lf 127556839325832) (lf 1008926176720978010) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443662547) (lf 6272640657369000624136) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 1098986069003206724) (lf 3539321) (lf 3539321)))) (node (node (node (lf 684626317392527492) (lf 1008901984982138926) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8929061901273753084066) (lf 1080976071224852508) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 74774039224328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 101160438923284) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 1008926174237950042) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 1135026961187029032) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 882810542271004722) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 1044926379995103270) (lf 3522847) (lf 3522847))) (node (node (lf 12684861595) (lf 1008885489422041104) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268288241696) (lf 1008918479200059450) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 1098987168514957382) (lf 7315742763) (lf 7315742763)) (node (lf 3227987) (lf 846777892263657528) (lf 3227987) (lf 3227987))) (node (node (lf 127005875364007) (lf 7896134288639582126104) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1008923977966157910) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980549861) (lf 765686708812726280) (lf 16980549861) (lf 16980549861)) (node (lf 89619861667856) (lf 1099005860212736104) (lf 89619861667856) (lf 89619861667856)))))) (node (node (node (node (node (lf 155653) (lf 1008895936393117712) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 8265105198911463276568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980293) (lf 1080983771027472474) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 9002776794681489833992) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 109964250480692) (lf 1138699) (lf 1138699)) (node (lf 3825639475) (lf 927827293198991388) (lf 3825639475) (lf 3825639475)) (node (lf 66526426882073) (lf 122606955347988) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105583) (lf 882808885621522452) (lf 2105583) (lf 2105583))) (node (node (lf 29139004465171) (lf 1080987066810892384) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416630964) (lf 1135039055815114792) (lf 12416630964) (lf 12416630964)) (node (lf 1876163) (lf 122607492530226) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 6936777505910978658346) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 918820096091324440) (lf 270363) (lf 270363)) (node (lf 614467) (lf 1008908579166224442) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 111057050468426) (lf 16846250155) (lf 16846250155)) (node (lf 3490135) (lf 891813887195267128) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 981874339165716504) (lf 1335435) (lf 1335435)) (node (lf 102816082649227) (lf 963856087935942684) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1080977168320561230) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305946681) (lf 7748479262460251439112) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537279621) (lf 1080966176089964602) (lf 10537279621) (lf 10537279621)) (node (lf 134702859460787) (lf 100059853537320) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698504347) (lf 14965997588) (lf 14698504347) (lf 14698504347)) (node (lf 8658067521) (lf 134148203872276) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 6641530507245635469328) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 981894682009878580) (lf 138001260044443) (lf 138001260044443)) (node (lf 860261) (lf 122607895248952) (lf 860261) (lf 860261)) (node (lf 3408183) (lf 846770194340085802) (lf 3408183) (lf 3408183))) (node (node (lf 1826971) (lf 918829991696121880) (lf 1826971) (lf 1826971)) (node (lf 8412634141899923931268) (lf 113257751363648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943791) (lf 134155384815696) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 882808886426894396) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1543577607) (lf 1008895937198424092) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 819740902141902876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 105015709261880) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315739) (lf 1044909887320621064) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 13691846851) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 123151745286184) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980385997) (lf 122606687223846) (lf 16980385997) (lf 16980385997)) (node (lf 3326211) (lf 801732000385220646) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635278472) (lf 8264952072126085890064) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362575925) (lf 981883682867068980) (lf 4362575925) (lf 4362575925)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 8560199070791429079082) (lf 3522881) (lf 3522881))) (node (node (lf 6510092321) (lf 7896044216647034552344) (lf 6510092321) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 963883583377424462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 1099005860212703327) (lf 1990771) (lf 1990771)) (node (lf 3506545) (lf 1098981670956761148) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1122313) (lf 119857706909736) (lf 1122313) (lf 1122313)) (node (lf 11289668611578937106450) (lf 112163609083932) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 65426915254355) (lf 882810539452432392) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067245757) (lf 846770192460890132) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10805715081) (lf 981897979403911246) (lf 10805715081) (lf 10805715081)) (node (lf 31339772715033) (lf 13691191336) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 1004411579963850794) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 8560172046994641551398) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 1135017066924834832) (lf 14698111123) (lf 14698111123)) (node (lf 138551150149788) (lf 109963645550650) (lf 138551150149788) (lf 138551150149788)) (node (lf 13282196226605860028456) (lf 1004413780866187334) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3244363) (lf 9002857882564526833714) (lf 3244363) (lf 3244363))) (node (node (lf 30239724216359) (lf 1008916277895102488) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 123158725066848) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 7453232278088559411208) (lf 16846315699) (lf 16846315699)) (node (lf 3416479) (lf 108858899562566) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 734172511369134104) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 8265123213309972791320) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 1135030265090900064) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 6936804508817045258248) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 107214598045750) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 1080949680529866780) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248486510616) (lf 103360468844564) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056431) (lf 945859281344233492) (lf 2056431) (lf 2056431))) (node (node (lf 10182836931263069331474) (lf 1135030262339436640) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1531963) (lf 1008916279371497518) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 105015306715186) (lf 1892547) (lf 1892547)) (node (lf 3424553) (lf 6936804527508742930474) (lf 3424553) (lf 3424553))) (node (node (lf 221207) (lf 810731499300388888) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 123158724870208) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 111063493083210) (lf 8389533805) (lf 8389533805)) (node (lf 3342681) (lf 8560199078488010473528) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7158066364012550996100) (lf 1080971123154092056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 85769960357916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 8855446079352376918102) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955258445950812216) (lf 9002857859474782650376) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85771571773572) (lf 113260637044800) (lf 85771571773572) (lf 85771571773572)) (node (lf 134153036538034) (lf 1080963973643681832) (lf 134153036538034) (lf 134153036538034)) (node (lf 15101288653) (lf 7248535572) (lf 15101288653) (lf 15101288653)) (node (lf 8657969249) (lf 6789167522324991524902) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 8264843985735028801552) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 1135017069340753972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 7453367404769078444074) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 7600869289869380583448) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 123153356161088) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8855513644349823500462) (lf 1044957723190165586) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309923) (lf 7748524327043827548220) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764917767) (lf 107212853674012) (lf 4764917767) (lf 4764917767)) (node (lf 16040452267) (lf 7600896313666168111132) (lf 16040452267) (lf 16040452267)) (node (lf 16309215443) (lf 122609640030271) (lf 16309215443) (lf 16309215443)) (node (lf 16846119099) (lf 945830695786921992) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 123158725419104) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 13691846696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1679517) (lf 1044957720237375526) (lf 1679517) (lf 1679517)) (node (lf 3227913) (lf 828753596270444582) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278472) (lf 9297996761853464100880) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389140541) (lf 109963377115190) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 945863686705791044) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 93465736773674) (lf 3227973) (lf 3227973))) (node (node (lf 15100813465) (lf 109961363849240) (lf 15100813465) (lf 15100813465)) (node (lf 110514274869385) (lf 113263120416846) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679219) (lf 134155384815724) (lf 7852679219) (lf 7852679219)) (node (lf 3277173) (lf 891820483728162884) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9740061023700435124228) (lf 138549404860456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816619602099) (lf 1080973872201596956) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 74773166686216) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249050813) (lf 93465736462356) (lf 17249050813) (lf 17249050813))) (node (node (lf 1204243) (lf 113262784872526) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 981902372551442472) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471083827036192) (lf 1004418177033715754) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391773) (lf 8560199068592405823526) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 1080976070419546128) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 1080966172667019322) (lf 516151) (lf 516151)) (node (lf 1080992019110461640) (lf 108858027212870) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211601) (lf 891810590002561074) (lf 3211601) (lf 3211601))) (node (node (lf 30239724199943) (lf 927853683625541656) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509478091) (lf 138551887888504) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867123) (lf 747672312182259720) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359103) (lf 1044946171472969802) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 89620398735384) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 1008889887468552216) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 8265105228598277226574) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781943) (lf 828737103596027912) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 100066497855542) (lf 1663115) (lf 1663115)) (node (lf 64325255864341) (lf 819754091852234792) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765570287405265141786) (lf 122608700391444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2023615) (lf 1098981670956531732) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 684626310882066448) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 112162266153012) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 882810542673657912) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 7748461266753439596586) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 112160386908184) (lf 1319067) (lf 1319067)) (node (lf 178125514752004) (lf 113263388508224) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584210991) (lf 115455096930384) (lf 7584210991) (lf 7584210991)) (node (lf 3539291) (lf 101162318168120) (lf 3539291) (lf 3539291)))) (node (node (node (lf 172037) (lf 783715955829489692) (lf 172037) (lf 172037)) (node (lf 8633913991695749628042) (lf 810733699129049116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 9298239994716249522262) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056315) (lf 891787498916200456) (lf 2056315) (lf 2056315))) (node (node (lf 112160656146564) (lf 123156241842240) (lf 112160656146564) (lf 112160656146564)) (node (lf 93696104730989123407855638) (lf 112162668757032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072795) (lf 860280998456541222) (lf 2072795) (lf 2072795)) (node (lf 17249050849) (lf 7453250308979743342630) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759285257) (lf 112159850037264) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575931) (lf 1008918478797406260) (lf 4362575931) (lf 4362575931)) (node (lf 15638241477) (lf 103360469008444) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 882798992701292586) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 8855247886883911794712) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 138546787582016) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722695761) (lf 127558314950744) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260777) (lf 8560199080687033729084) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11208302727) (lf 102265520603176) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 9297996768450533867548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 122604673466376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889558125) (lf 1098953083654602760) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892968591) (lf 13423370360) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 123158724870184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1099000915765919782) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 7231970444888118886438) (lf 3375377) (lf 3375377))) (node (node (lf 3959660571) (lf 79172890787856) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 963880283634581558) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 122608700555332) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 9003056036550084984874) (lf 3162439) (lf 3162439))) (node (node (lf 1400995) (lf 1008889885857677336) (lf 1400995) (lf 1400995)) (node (lf 110514207752328) (lf 1080981571735781462) (lf 110514207752328) (lf 110514207752328)) (node (lf 7718199347) (lf 74772159561736) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 107758045757508) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110511187370119) (lf 107214061174830) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213615283) (lf 963882480913006620) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 1044909887320743944) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056887) (lf 1044932977064558612) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 1008923977362178134) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1135024762163740712) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 1098983323848310826) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 91266713518118) (lf 3408159) (lf 3408159))) (node (node (lf 1279055281669775380) (lf 8265105194513416765456) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1564847) (lf 981894682412531770) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 108864469827654) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 846777890384609336) (lf 3342673) (lf 3342673))) (node (node (lf 10847144912192706764806) (lf 1080976070956417048) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129207314800843) (lf 1080977173957705806) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549875) (lf 7231889363602151653384) (lf 16980549875) (lf 16980549875)) (node (lf 3539327) (lf 1099005860212703312) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 112161126023192) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 85766202261532) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 8265123242996786741326) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393817) (lf 7231970428395444469768) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13624500363) (lf 112162669617210) (lf 13624500363) (lf 13624500363)) (node (lf 7852171285) (lf 927840484519739432) (lf 7852171285) (lf 7852171285)) (node (lf 14698569931) (lf 6375997460) (lf 14698569931) (lf 14698569931)) (node (lf 2105473) (lf 1044943972181000212) (lf 2105473) (lf 2105473))) (node (node (lf 10268893331) (lf 918817896531165200) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 98964100087860) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 122607895183416) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 7231970447087142141994) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 1008889885857480728) (lf 1826977) (lf 1826977)) (node (lf 13758963909) (lf 131955086458944) (lf 13758963909) (lf 13758963909)) (node (lf 16175194343) (lf 127558314950736) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 101162318233656) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 107212853215260) (lf 13221568645) (lf 13221568645)) (node (lf 892989) (lf 8264952078723155656732) (lf 892989) (lf 892989)) (node (lf 1728595) (lf 1135030259722158176) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 909801897425715208) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 13087211584) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 13690732584) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980336797) (lf 1004406082137194534) (lf 16980336797) (lf 16980336797)) (node (lf 3187075) (lf 765703203366191142) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252200188107210772) (lf 810727102059282448) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860085) (lf 7896134304032744914996) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 1044938474623066172) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 891806190613872682) (lf 3408193) (lf 3408193))) (node (node (lf 4362346521) (lf 7896026202248525037592) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 123158994157664) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323209296) (lf 134148203995224) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3211631) (lf 103361341423676) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11208417415) (lf 13691543592) (lf 11208417415) (lf 11208417415)) (node (lf 16107552912) (lf 1008892084880932892) (lf 16107552912) (lf 16107552912)) (node (lf 2007237) (lf 860288693024784392) (lf 2007237) (lf 2007237)) (node (lf 14020102025499227553852) (lf 91264834125844) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1225023081257508878) (lf 123158994116704) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 66524279136309) (lf 113263388508200) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1004406082405629994) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 8560136018197622521894) (lf 3178773) (lf 3178773))) (node (node (lf 10537361547) (lf 981894679593959440) (lf 10537361547) (lf 10537361547)) (node (lf 139100905971869) (lf 112162400829494) (lf 139100905971869) (lf 139100905971869)) (node (lf 66528037642281) (lf 122608700719172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 7231970451485188653106) (lf 3293511) (lf 3293511))) (node (node (lf 827433) (lf 112163609051160) (lf 827433) (lf 827433)) (node (lf 127556839309448) (lf 1080983770759037018) (lf 127556839309448) (lf 127556839309448)) (node (lf 16443662515) (lf 6789149491433807593480) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 107759388000324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900799099506311300) (lf 1008913530592428078) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 112160655999004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 1098953083654496264) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 101160975794196) (lf 1007711) (lf 1007711))) (node (node (lf 12013756563) (lf 1008926176385433690) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 1080987063388209192) (lf 66524279021593) (lf 66524279021593)) (node (lf 13060808272824844976194) (lf 882803389875388466) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178789) (lf 91266713583654) (lf 3178789) (lf 3178789))) (node (node (lf 12684894365) (lf 1080943083460100112) (lf 12684894365) (lf 12684894365)) (node (lf 11806492703664705601568) (lf 1135019268766662714) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 9002857885863061717048) (lf 3277139) (lf 3277139))) (node (node (lf 819750800901554310) (lf 8043708241229526974488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 1080981572004216918) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664461493) (lf 7748398197666958622728) (lf 139104664461493) (lf 139104664461493)) (lf 837759150552727568))))) (node (node (node (node (node (lf 548869) (lf 1008913528579162128) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 8855401009271242670104) (lf 3825541159) (lf 3825541159)) (node (lf 1679563) (lf 1135026966556016730) (lf 1679563) (lf 1679563)) (node (lf 8121147495) (lf 6936777487219280986120) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885804043) (lf 963877534721294388) (lf 2885804043) (lf 2885804043)) (node (lf 4094074931) (lf 8265105201110486532124) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769369) (lf 122607492284436) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105567) (lf 891816085010481172) (lf 2105567) (lf 2105567))) (node (node (lf 29139004497941) (lf 1080987068958376032) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717040857240) (lf 138546787581992) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876131) (lf 1004418177570586674) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 7231925411090868355114) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 7895909108658213191704) (lf 270351) (lf 270351)) (node (lf 680003) (lf 13691846720) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 122609103208522) (lf 15772246187) (lf 15772246187)) (node (lf 3178841) (lf 8560181064089500958776) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 981891931351760920) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 981870486713860124) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1135020364117508174) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926621024345) (lf 846751502642413576) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13758505093) (lf 1135009371618508858) (lf 13758505093) (lf 13758505093)) (node (lf 134702859493557) (lf 109963377033256) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407790235) (lf 127550328922132) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 7248478228) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 702640711002193936) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1008916279774150708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 1044957721445335096) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 8560136020396645777450) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 810731500105793560) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1008923970718318656) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 115455096979538) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 882808886963765308) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 837755296893321244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 122608700391487) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 74774039101448) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 113263120769102) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 131948912050216) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101173917) (lf 1004418176765280294) (lf 15101173917) (lf 15101173917)) (node (lf 3350935) (lf 9002812839971183280166) (lf 3350935) (lf 3350935))) (node (node (lf 87971199107208) (lf 9297969740255699828752) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738221977629) (lf 8855446060660679245876) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 1004413780731969604) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 909820590465564714) (lf 3547567) (lf 3547567))) (node (node (lf 10805813401) (lf 8264979098121896673304) (lf 10805813401) (lf 10805813401)) (node (lf 8486466154191170060422) (lf 981897981886939214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986913395) (lf 1099005867393450088) (lf 7986913395) (lf 7986913395)) (node (lf 3539313) (lf 1044938474891575356) (lf 3539313) (lf 3539313)))) (node (node (node (lf 22541666230281) (lf 123156241842216) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289920813158069854226) (lf 927851484870721564) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587159) (lf 1004410478170505224) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980598973) (lf 882798990016725012) (lf 16980598973) (lf 16980598973))) (node (node (lf 1187977) (lf 1008919577168183374) (lf 1187977) (lf 1187977)) (node (lf 66524279136297) (lf 138552156323880) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 909832139498405930) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 882796793678037030) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 927853683088670736) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 112162668806202) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 108858027147334) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342667) (lf 882803388868755506) (lf 3342667) (lf 3342667))) (node (node (lf 56628003282983) (lf 1080973871933161496) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328519691862294538) (lf 1135030264822464608) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 747672310303211528) (lf 16309182643) (lf 16309182643)) (node (lf 3441021) (lf 108858899628102) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 9518817189505810874372) (lf 878287699444989976) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 57728185999399) (lf 8855419023669752184856) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806795) (lf 131955086524528) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880279) (lf 7231952413996934955016) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171595) (lf 927841589735833654) (lf 1171595) (lf 1171595)) (node (lf 4094107701) (lf 1134992876326813724) (lf 4094107701) (lf 4094107701)) (node (lf 1549304248956297240) (lf 122608163454996) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2056415) (lf 103359999082516) (lf 2056415) (lf 2056415))) (node (node (lf 10182836929063844724740) (lf 1135030264486920288) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 819754092523339828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 122607492759602) (lf 1892515) (lf 1892515)) (node (lf 3375405) (lf 7231952432688632627242) (lf 3375405) (lf 3375405))) (node (node (lf 221199) (lf 819738698689347608) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 131954818023488) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 122609103372362) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391835) (lf 909828287046959160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 107212585238552) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422562) (lf 1134992876326158364) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 1008923972329013334) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643491687329514818043960) (lf 882780299124572168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 918820095555354756) (lf 113262784528448) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 134153036562613) (lf 100063611633704) (lf 134153036562613) (lf 134153036562613)) (node (lf 16980386011) (lf 14966161428) (lf 16980386011) (lf 16980386011)) (node (lf 8657969217) (lf 6936741474914936373286) (lf 8657969217) (lf 8657969217))) (node (node (lf 7896026202252887867526) (lf 810727101253877776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 927853685504589876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 958565) (lf 882808887433527356) (lf 958565) (lf 958565)) (node (lf 3391803) (lf 882798990822244394) (lf 3391803) (lf 3391803))) (node (node (lf 1826959) (lf 7896017195049270280216) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1135030259721961536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 122609640243282) (lf 1974385) (lf 1974385)) (node (lf 3342691) (lf 8560181066288524214332) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 8264979100320919928860) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 14965997631) (lf 14430134419) (lf 14430134419)) (node (lf 9298289549712696230074) (lf 1044909887320686600) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 123158725681248) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 113263120072744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072733) (lf 105014501408806) (lf 2072733) (lf 2072733)) (node (lf 3260681) (lf 828753596807315494) (lf 3260681) (lf 3260681))) (node (node (lf 101165808427144) (lf 109960826978320) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723839311901) (lf 112162400370742) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 1098971775352045610) (lf 3260741) (lf 3260741))) (node (node (lf 15100813457) (lf 112160387104792) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147913) (lf 1135020369217814606) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986896979) (lf 765686706262409224) (lf 7986896979) (lf 7986896979)) (node (lf 3309941) (lf 891820485607211076) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9740061028098481635332) (lf 810743601377476654) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617462112403) (lf 109961632743452) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 1004418174752014344) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549821) (lf 846774590507466772) (lf 16980549821) (lf 16980549821))) (node (node (lf 1543675923) (lf 1135020366734786638) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 1008923970718318632) (lf 66524816023605) (lf 66524816023605)) (node (lf 140752589668512) (lf 105014769680426) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490077) (lf 909818391442309158) (lf 3490077) (lf 3490077))) (node (node (lf 10478020867438799962132) (lf 112159850692624) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516143) (lf 102262634971194) (lf 516143) (lf 516143)) (node (lf 128108541542600) (lf 122608834773062) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244369) (lf 97863783284786) (lf 3244369) (lf 3244369))) (node (node (lf 10846928735012546469894) (lf 963882480644571160) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113813212455051) (lf 963883583645859918) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867061) (lf 6567806576947399835656) (lf 68727597867061) (lf 68727597867061)) (node (lf 3383707) (lf 115455969345616) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 107212584779800) (lf 1335429) (lf 1335429)) (node (lf 7046766601) (lf 9298167903037351002136) (lf 7046766601) (lf 7046766601)) (node (lf 61028197556295) (lf 8855401038958056620110) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 828737104132898824) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 1135007172595253302) (lf 11476787339) (lf 11476787339)) (node (lf 4094074901) (lf 98960341893160) (lf 4094074901) (lf 4094074901)) (node (lf 12765696389844703002650) (lf 122608834625556) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1958111) (lf 107757508788244) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 6641512492847125954576) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 927840484519837748) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 1004410481391730744) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 828755795830571050) (lf 3457327) (lf 3457327))) (node (node (lf 1319063) (lf 927825091356852248) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 117661435084864) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 122609640030288) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 1098979471933440056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 4630683653) (lf 4630683653)) (node (lf 499755) (lf 900818891990007836) (lf 499755) (lf 499755)) (node (lf 1513271052884099088) (lf 1135024762164019286) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389615707) (lf 8560181037701221892104) (lf 8389615707) (lf 8389615707))) (node (node (lf 112160656195716) (lf 123158389325888) (lf 112160656195716) (lf 112160656195716)) (node (lf 93696104730989123407757334) (lf 1008908577555300392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794205) (lf 1004396186532397094) (lf 1794205) (lf 1794205)) (node (lf 17248952545) (lf 765703201487142950) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945329673) (lf 963849490866176016) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026781) (lf 1080976072835465268) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 1004418178241675324) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 9002893906963499352106) (lf 3522875) (lf 3522875))) (node (node (lf 4362346525) (lf 9297969744653746339864) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 113263389507662) (lf 113812943986823) (lf 113812943986823)) (node (lf 70926084186193) (lf 12818677848) (lf 70926084186193) (lf 70926084186193)) (node (lf 3309929) (lf 909830486070214716) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 10939269160) (lf 13355786375) (lf 13355786375)) (node (lf 16174669969) (lf 109961632284700) (lf 16174669969) (lf 16174669969)) (node (lf 1728709) (lf 1004393985495842824) (lf 1728709) (lf 1728709)) (node (lf 68727329366077) (lf 765703198936973332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 113263389204558) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 131954818023464) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 860285396771553322) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 846767994779959334) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 1134986279256588304) (lf 6107144219) (lf 6107144219)) (node (lf 8389107741) (lf 1008916279908368438) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 1044957722250641476) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 6936804531906789441586) (lf 3211591) (lf 3211591))) (node (node (lf 1466531) (lf 1080947480969347096) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 117661166927958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 1044909887320129544) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 1044942872669454404) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187370117) (lf 112161864310830) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816619585683) (lf 981896879422521372) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951430) (lf 1044957718224109576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056863) (lf 1098976173398310932) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 117660831383638) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 1008926169741606952) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 1004403883919212594) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 1098969576328790054) (lf 3473695) (lf 3473695))) (node (node (lf 12684861595) (lf 8855401004873196158992) (lf 12684861595) (lf 12684861595)) (node (lf 11806208975238779568160) (lf 1008916280176803898) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 108858899685446) (lf 7449976939) (lf 7449976939)) (node (lf 3162451) (lf 846777890921480248) (lf 3162451) (lf 3162451))) (node (node (lf 10847144912193109417990) (lf 112160387563544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509461643) (lf 113263388852302) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104664576181) (lf 7305676339897124077576) (lf 139104664576181) (lf 139104664576181)) (node (lf 100066497421366) (lf 134148204101712) (lf 100066497421366) (lf 100066497421366))))) (node (node (node (node (lf 1335431) (lf 112163273506840) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 109961632088092) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 981897976518230094) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440295513) (lf 7305757404690416893960) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537279627) (lf 927843788759089210) (lf 10537279627) (lf 10537279627)) (node (lf 93091568025198314593337364) (lf 963869282075574312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119123) (lf 14965932052) (lf 16846119123) (lf 16846119123)) (node (lf 8658067577) (lf 108858899480596) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893319) (lf 7895891089861657165840) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 1135006070465888308) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 945860937456959544) (lf 7315726437) (lf 7315726437)) (node (lf 3326259) (lf 7305757423382114566186) (lf 3326259) (lf 3326259))) (node (node (lf 1269911) (lf 1080947480969150488) (lf 1269911) (lf 1269911)) (node (lf 15369576645) (lf 13691191360) (lf 15369576645) (lf 15369576645)) (node (lf 16175194319) (lf 12818677840) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 1098979471933505592) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1613957) (lf 112161126055964) (lf 1613957) (lf 1613957)) (node (lf 164933992415274) (lf 810733702887145500) (lf 164933992415274) (lf 164933992415274)) (node (lf 63228026216531) (lf 122604673818632) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599027) (lf 8560199052099731406856) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301723147) (lf 138549404860480) (lf 5301723147) (lf 5301723147)) (node (lf 101717107859607) (lf 113254932676648) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843405) (lf 1004410480183771174) (lf 1843405) (lf 1843405)) (node (lf 3219847) (lf 9002776811174164250662) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 900818891184701456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 8265069185507607035956) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 122608163848252) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 8560181056392919564330) (lf 3440961) (lf 3440961))) (node (node (lf 6509830169) (lf 819738703118647320) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151111) (lf 131955087179888) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194345) (lf 134155384815704) (lf 16175194345) (lf 16175194345)) (node (lf 3285391) (lf 1098981670956695612) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 113260637044776) (lf 13355901063) (lf 13355901063)) (node (lf 16107552912) (lf 1080949679992602652) (lf 16107552912) (lf 16107552912)) (node (lf 16376283332) (lf 1004403881100640264) (lf 16376283332) (lf 16376283332)) (node (lf 14020088513050675347516) (lf 91266713174036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10035389081661512728584) (lf 131955086876784) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558569) (lf 117661435084840) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 882810541734133802) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 846767996659007526) (lf 3195157) (lf 3195157))) (node (node (lf 12550643867) (lf 1008916277358231568) (lf 12550643867) (lf 12550643867)) (node (lf 103916332548252) (lf 8265105215404137693238) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282196226605860044900) (lf 1098986074036666436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342663) (lf 7748479285549995622450) (lf 3342663) (lf 3342663))) (node (node (lf 827445) (lf 927851484602286104) (lf 827445) (lf 827445)) (node (lf 1663051) (lf 119860190183514) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 6936723444023752441864) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 1044942872938086468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900803497552822404) (lf 1135002774548742190) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061900174174208146) (lf 1135019266753396764) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 1099000913752653832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 1044936275599491092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 1080983768276009050) (lf 14161240211) (lf 14161240211)) (node (lf 94300641436780481776877592) (lf 123153356161064) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1892581) (lf 1004410480989077554) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 1044926380263669798) (lf 3195173) (lf 3195173))) (node (node (lf 1319069) (lf 702645107438092312) (lf 1319069) (lf 1319069)) (node (lf 11806492703664705568800) (lf 8265105217603160948794) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 111057050402890) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 882806687403638840) (lf 3293523) (lf 3293523))) (node (node (lf 1035927981531652258) (lf 8265069170114444247064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 117661435363414) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980549813) (lf 765686709349597192) (lf 16980549813) (lf 16980549813)) (lf 89619861864464))))))
set_option maxRecDepth 524288 in
private def p29881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d443e750e381e60e62870c24b012e08c286fc6e30f9d437603085570791034606880cd0059436e286802120d9436626b86b109d1435e09190c88de31d1c37850c3838a430a86ac6430651434e113832889db135c27650d18a9a15ba552c59d0b36146a4dcc37302420b323eac7d70fa9263e4dc8aa513220b8c4c74aa585f60ba455249b985fa0b9c17c89b8a19f15342b550cd93160cfc4e450cb84a216fc12d4aaf8e321d221ccc381006e043c84b8398937f2abc4df50b7871e0e2422f4a53a16e298419a8a52a193138c30983b908f9431e4f4806712c5431635990472172146a861c4d70d6213a482e82daa1830e342c3851a96a31434010820286570dc41954aaf96a20bdc1708aae96a32b241728b50937f26fc4d082df13b142fe00c802100f542f600e807aa177015410150b98aaa154434d50b7867e0d2c5b750b58c860caa823c6b3208d42ce03787b78f6e1b463cb86d0a163074c2a681fe865b0dc419650af8b0e027411950ad8d3e17bc32d50ab8a46158a854c5a90b4a146a246c463091913be35b84eea14f27745dc848517814296242848317c9428e2918398a14337c473181371e2d427e091847aa13b06540cf81468ea31e5c3a846e38f2e1b8a84dc5c10b7e1a6a84cc2fd0be1425e3a986e58e721b9284ac5090a16193a803c557200d109626f80cb0849424e2ca836f017609121bec6a306d207141a6837ca1231a941bd508f89ae1ab421884ea872f0e042948396a11b1734079810f04ce422e38c86dca1130e2c27284e30791421e09b810e8e331f7438c50858b1a3032841c52f0a563f820a7c14f1fb214b47fb414f8a4e14a47ed414b8296065c0a750818202115215ac36d056941fe019839700d641f6360874aa0ab0da482a507b80660e5a83cc38b00b603541e4420183a601841288200a0ef02541fd416182c205741fd507589c604ac016815b036141ce218842b12cd41c639d87158fde1c52837c79b0ddb1f94376463f8246053205bc6410c7e146a059c0b3002602da836c1d3040141ae04a83fca00f074c80350698a6615aa833c18f01b9408627280d52041419604a83fea0bf135c0e2905509d641763a187a18f461e8282cc36d05be41560e2837ea0a3072c0a3504986e2192c823c59b0d35411627083710c9a1a6a81dc28d01e60442812c52503c11c1e2a2804f07611b2e03686c38dfe1b063ef86ca8d7b3e7435e823d1eee1b0428385050a02348c6928239208a409482f8f171d9e08c418c82090496385c01d80e520ba039c0d8900900f51af635e8f9b0e061b0c3a8853520751b0635e8f9b0a6a3e0401c85331f3e3e7428e85070a02078411c904520a11af67ce86c11c2e411c76780470a82085c01885070a0208e48228f1720aa08c437e82410d7a1c1c0f950479f3a40962838501047241148128f169f3310347c8477d8c861a6a370c18301691b063608f9c87270e041c946c1a08a411c7cf851d0a0e141428090590dc23e0401e8f9d005a39f401a8f9920923b3c2a090550dfa1c0435e86c10f4e1df41c2857909f91df67c584030ef93e662e585cd1f3204047ac50499f3a4124829477d8efa0ffa824d0590a0e13fc824505f8a0e140411c905ea0c700ec07380b08dc300ec01c9059208e3e7c28e85070a0a00b41cd874f0d821b8401c80ed01ce39f4056829d02da04421cdc381073541860e38148a0bf08cc78b5059a0be41647bb505f847a3e7282ec05300a20044072831903611eee3e887baa0b703642d7825ca0b3014c02880111a46349482c40e582fa0394056505981ce02b40be81770361415e14e8e7ca0ab411c7cf851d0a0e14047ce820b03c208e4828c23d0516414478b505384723c5a825c6570be5411e82590470a6e3e0401c8f9d0a3a141c2808239047a3c5c7bb8231046609241898ecf1eb2082c0f082891cf941461198f7706263d62825c7030d861d4429b903b9f0200e41c0904a8efb1df481d504f8d821f342f9504d8c2e04b4168504b8a3a0e6a3b0c7610fba1d22824c2490401411e7ce90458472024c78b50438a5a00dc1cd50418bca193413f503f81ea044281ec617025a11ea81dc491093a3e641c385cb01ea112281cc111206f1c0481ac7bf0dc140ce0c9878f0fca1bd2818c03f074940be08c8609027e18c43e9c6eb0f461f62391c36d022e182c15b86310e461fbc3e94083812602b2040c08300220202816c4df09dd40a61c69028a057153415f805d040540a62c3809d07f9409e0499025849208c2811c4750c31406680c8706a04316ac212501f89ca16ac214471b80be00b2003c00700061c6a80ec5cd04cd1c2e27284248d8f1b1c385475d8f2e1d7280dc7dd0ec11d5635e8754a0331f743d850178eae1d8a395c6c70e553cb62bd85791e594056360877c8f6714fc1d746bf8d7e1eca809c5cd04d11d5e35f87568e3715e41f247098e121f7c38d50118fbe1c22807c7dd0e0d40363cf86d78f861b5a095c127025600b2805c129024a00b2804c11f023a00b2803c0610405401627083eb08490b6e1b4837c85b30b6c17782d905d62aba16dd00516a20b6c564500585ba0bcc552500393ee302c2418bfe9eb73d6c8018293050a3d927adc28f1eb5400e8018f5b85320a1c7ad50039eae0a2c7be5001977a10c44ac4fff80b201740d8439587020e527fec1c506f5) (ReplayFast.packedGroup 6 0x11f28d1c12308f940be08f811d015640ba306c60d056946863cc84ea82cb05940d8519f8de205c28cec6ef0e69466e09189bea333112c81e4b398d7e1d2a51fca3f1671454e8a9837e947f133451f50d3a10e01ea5a5d0d309d128fe51f8b38968b0d2c8c34a3f899628fc59c4b2b8b0e1c2a58ec1cf09dd28fe51f8b1d036e2d2c898873d0f7e1d0c39c86a5069e2cac1ce84b3168a055c31b865b092e17ac8cbc43d08bd119e39c81570c6e064c2338496a32b38ac1048edea3271bb40b85191876e109a8c7c2391e4546361d983d2a31739141058de6a3131e3c3cd518785b646160b891838dde1d0a8c0c0bd01b9419e0da91310e861bbc36c834f20cd45fe8ac839aa2fb07e413b802c8bc3178430c5075814a41d28bdc15b02ba00b28bcc1b1058a095237bc6d70ded45de307869aa2eb178434d51738b2e09128b8c5630d7e1bfa8b7c7430f4213b28b6c64b065945ae0aa833702e144c61a79130a2d31a4412a51678d4613aa8a6c34f229945960aa86390621458e352916185b6457e32e915d8f7e1cf28adc39d07b9445e0e29116a2b31c143a951578e2a1b528aac37b22a7441409f5151a0160b4a8a6c1b72299453e32684a8a23306e4218908f22321e7c0c786d701b945362189116a2970484168514985b6447c06e46f18de21faa8a3c1590c7a0c428a0c1c700f202948a05145873a0f528a1c4cd06c945068048146a00b401489fc199034e051a89ec12105a544ee2a6913980aa41b2833d06702e144de2d085c2a26b15348365133823204fa898c6a505b544be2ab83c6a25b085c72347e98e721fa288cc1b9223144ae1d98422a2530ecc213869108f9449e0dc84eaa24b06dc891c6af05b544860e7902ca23f1b643a1511d8e261d0288dc6b105b54466847906fa0de05c288bc6b122260b6a88ac14b02420c12889d05d09d5444636b80dea21f032c802510d8f8216f2885c15502e1442604a80b4a20f1d143e351058dd61d0a881d08700f9440627587c58f421f1287fc54d217543f680a874ea1f718dc24b50f98b5e0982869c7bf0f35431680680dea1470734816509182420522843c05100a606c283fc1930f591b6e06e85bb0db61f1a83dc59f084d417e01d80ad20b3006c03d50478a5a439281dc1c7028d40be051802ca04f071c8794ffd8b3e170a4dfc3b308f9263e05e80de8feb04042f3827e8fe7074c86247f1870241fa3f7c485205d1fb601790868e470ba439147e586d2417a3f1c1b501b51f7e1ba90d28fbb00cc85146418c82411a3ebc98f137d1f461b490908f9b0e0483d47b387061eca3e1c6b120b1039601d80e48f4700dc81d479783aa409a1bfc36906fd09161b7824487d30e141f444eb89ae13aa1d5c38307550ec61c183b0856f0db415b424786de091a1f2c38507c91e4e1b48ffc86f70da41bd437986d20de21bbc36906ed1d1e01b8394888f0e1c22343ad87060eb21d7c383075d110e1c38442888b0e1c222449589b2125224cc4d909311bce3a386f28e8b1d1c3a247378e8e1cda36dc7470db5064e3d181928ddf1e8c37747698f461da239cc7a30f251b663d186d88dd71e8c375400f8e72003a382c7390e091b4e39c86d28e3f1ce438f47738f2e1dca3bfc7970efd1f063e187c08e2f1f0c38b47138f861c4a390c7d70e411efe3f287e28f1f1f943c7472f8fca1cba388c7e50e211eae3f787aa8d8b1fbc36247838fde1e0a396c7ef0e591ef63df87cc8f171efc3c5476f8fa21dba3b2c7d10ec916663ef85988f131f7c3c4476d8fbe1db23d3c7dd0f4d1aee3ee86ba8eef1f743bb467f8fea19fa3d7c7f10cfd1eb63f9867e8f571fb433f45998f7a166227ec7ab09f91ea63d484fc8f4f1e9c27e46fb8f5e13f237cc7ad09f9064e37c81928def1bdc0c946f38df6064a362c6f30325003e362800e8d771aec007430f86d60c3a188c36b0621126e26c849a892f136424b446f89b611ba20dc4dd08350f9e1c283e687c70e141f14449870e1122274c4d709d143860ea90e0a1b3071486c50d586e24352277c4df09dd42ee0e990baa13f138c84f50c183aa430285ac3712169423e0e1908ea1bb1ac482a4161871a058283bc38d20ed42062f39080a0cb0e3483250438702410a820c1d7208141ae1c6906a8e0f0e0c3835031871240c212ac37504a910a62728428845b0754116423183aa08c2117c1d5045d0e961c483a488030e3420043fb871a0fea211c4e5084510862728420884f139421342cf86e60b3a169c37305a50b561b982d4865f0dc4197432986e20ca2193c371064d080e0e9820283ff074c0ff420583a60812119c1d5046509e60eb827884fb075c13e4455871e11520fec1d303f90f1e1c583c688ff138c23f447d89c611f223dc4e308f50b361b982cc85a30dcc168428183ae0a0213dc1d704f509fe0eb827e846b075411a43c987160f221e2c38b07890f061c583c087870e2c1e143fd871a0ff21ffc38d07fd11de271847688f3138c23c50058b3e4012254c4e1095142be1c590dc96a3075485745198a322d4281ec4e3207941361b9904ca057074c81550f78a66180a87ac13d0f3a1ba63eb86e8a1e704840a342018aae080237ac6f5032543c608890efa12e0e6a876c0f5073143ae299856b21d3142c301470d8fae1c323c2c7a30f091c9e3eb8726a1cf00dc872c5f10736)) (q (ReplayFast.packedGroup 6 0x472e18682328eff1b8c3bf810f090a111a8c3c04f03e545fe2a68c90a157092483650118a960f1268fc511046534563bf871c9a1b1a442e14cfb8c42122266fc6210abd335e284906c8b17161c1ff44fd8b1613f2655c049075d324615c8202990715048d745638a7e158a63cc6e5021d31962fe86709893185c8e5470987820f2402b83dc856707840fa90110dfd09961a185f280d30994034920305661c24298803918911c26298803922fd0ace1598cab05123432159c2b30472320a159c2890472335a132c06919f632d464882650566345414480350e1231e4624470999f632440798289006a1c0c371921084cb32d41ba8265041248146324265806a0a240798cb50e12480c66f8c7903c21bf438c821f04c91c2668f86fd03c213cc27882670e1207c268fd00f0e32347a82dc1b7230d412e09b806e98930dd40f08c4904b137263a287da9abf101c90a46fb84d21c7c37d4d598fb61d141bf4d4d8d560dfa025c0870096003a695c6c70ea5347e0f884f704cd01a6034853118f314ac6ac406980d248c2629c015004602c2622c01b016108d600a8023015d01a60348cb5046a081c629823500d232d401c82070522489a1b3c015004602d211ac069046a31246298039241a0dc41b98c79188a347c1b38d2b0bba09ec141922698f3483463c845e86cf0a741b381e098a7036465a80e718a633d6023923698f30dc41b985dd054609ea624d203196a08240738c7880d308d49068263196a31246a68c91006a33d49188d5f00d20d9c0f082091b910d9e2e580f5070e32d41b386fd0e061c043bb86e30f7a111c224903f021e17c42f984850c12046431b815703661a7c31887ef0fb2011c39c81930d76022424c406981b200d40348cb49abf03641318cf5006a32d49008d5f05463454034c20703c21c0c36880691b93039c6324069808e04d40344cf585060a749004c898b96412a11ad05b046a00e41c08cb50a82082c1b98cf518a6011c3ee87490ea61d2c80786d30e0a1afc0fa806f204a42ac16e813105060c1c6444cf5807232d42a0820b07361d2c35f92430ac108d682d8235007232d4105917f204908d61b8837306ea0a0c14e827904f6008c28885dd046a33d411c8dc8a0b7098c82d828324020a74648505b996a082c82d9025006a324282dd05b18ca0dd490252438b5e0dd4073825ea0b71bfc35f87030da232d42a0820b06ea011c018905a999f14fc024856100da10bc1d74cb58d321a2465a8ccea48316d42b0523f80da48f63db856098f3316411c8c78a47714fc2b05017a02e0f9291cc0f5021d48de019839b20fa01b291ac75d0df148ce3aa8749073548c61ba82588fa71f4c09e522f8b5e1582916c04900dd48ae2888602a45300e4913d17f03c148061b883731abe480467d505b80da416c2b052258b0e027411a521da0062fec8e189ee996b487465a52238afa0f92801c4612006120424289f2a443121c614521f8a420a3490f51718a4a45c48124c39890630e24bdc485090e25d24bcc9791246120c4bd521f8b9a1ca290ec37306ea42c290dc01b015d486609d806ea42f14fc1d55215893a4192909c057078d47c6046857d07cd1ca631085f08dd71ca4375813c999f0dd48f84cb5a40632d411c8ccea4230dcc08781310611483e34f8722a41b0dc41b9920b8202179c140520987a2481e01e83a4a40b039c12c520386e20dd48ff50df8b9a03cc86f82670e3a1c6437187c92133426408750df85ca0b9c08790df0be148062ee827a946728d45198339148147fe049822ca3fb14fc02483b0a3f700d4087903703c147e629f90aaa3ef00e41ca51f58baa03dc22351f38272043a8f8c5c304b5066e0d4819b028d47be1b586390f5545263578bcb838245224adcbcb12b62f24217895e92b710c4215895a979725845e5842d17c545d62f29174a3db18e432e51eb9cf60a747cb51e98a6e40c28f3c5f50bf642a28f2c19f0951478e0918146a3c300c4109852f05261b0e03786c303c11e0e023803300de41f41ca471b836203ec38d46e78c12046435481bf027a1b9c37587830fb211bc31883a70ab20f5a8efd11f06fd0c3e0aa8639061d477630a82d4a303070c2169180a3b70d5c10f91648ae705541a1857322c94766805802d04de0b428ebc60b05d218aa8eace1b026e3a028e9cbe908562f328e8c487090211dc4f0506f8372055c83784e8856f0ba408b860b056d42168428c08a39f27948e6d0a517a5472e096847e827f06fc09f51c9a38e2f5c24389e0a38f120424189e8a38b182431651c3890e400a07dc0ff01f606c2229c45309a5470650d8481141546fe2258476a3230dc40af81b0a23b034c2cf9190984b071c817814696571ab42c691aa92fb08c42d18b2a92e725cc61d897d085a30924b9c973086210bc610497392f610ac4b9460d8b560354213411b8236183288dc335043e451a389c43117c91c3e0e2821f066a18f40ac911b06221656397873c848b447411f41878b2a0cd410f823f0e1e1c4c38a8741048a061c89151bda0e209128ddc1c5223546e631e81590e5a0c428cecbe512c610b45e64573a33a05c22b8c57109fe15ca8dbc0bd036a10b48dad167201b403406e46f78dee03728d9c03b015946c6225847aa35f011c0fa51ad8b0a08ca8d5c6370cb946a63758728a34f46740b751a5825a) (ReplayFast.packedGroup 6 0x349e07b85d50df5342e2a0853f088133ce2e585f0995328446424c77881a1e42132c33b04c931462a08047042207ca61cc523073530d6206846313f52a2e1b6860b0f55283e0e286b106fe417486c497789c613942a0853f190242bc64b49758c42361a384c4e309ca150429f8cc3215e359233fc4e309ca150429f85d3997e42bc6a1449380aa0ae412481fc8883138c2728cc9215e35ba21fc4e309ca33548578d7c881f138c5eb839d17fd0f0e00a90bc800736d422084cd087e25dc27284e120ee362c26789751aae0f0c654803708b236b40018c5109c613545078bf918022fbc3a48493081d10fe27284e10882133483b8d8b00060f0c654813718ee25d46ab803708b236b41c084df0906118c6b98dc300ae422429485790a760e6c6018749087e1e9a220c0030262137c2e984cb200611022e9c3c3000632a409c8d2712ea355c50787490eee19fc1518dc30a5211646d683810d2e1a1c26f84e109a6101c6c58d9d0b8615e42e984830e1214ec3d3843f1516041c5a145d389c2137c26989751aae283c3a48777078632a422c8dad01ea00dc0018c5109c611142e98c39186a2a1c0838b409873138c2728a81020e2cf261ac0f50eee111427184d5081e10ac61a467f878632a422c8dad01ea342c33f83c308b236b468585d5034a06ac0818003195204dc63b803b12ea355c01b838108c635cc6e1838b00ae14a4844839b0a1e14ec3a4802d0f4e024c2bd8cf2941f25d46ab83930a52370a4bac45d07851e5620390768f23013c2a283ae8cff1754223440f8c6e1a8c24181bf0eee0e1c07a8133088e02fc2e786f30f4a19fc20791668e6f121c60c43c39b6a0f0c6ab80030e6e102422047378786355c001813109be49541ce90a4888304c426f84e308810f0e1e1803719510f0e1c891970785174e2498a0e8883470c5fd43c38786371c296839b0e9e1ef43a487190ea6000c62884e309aa13846d6838f2102342c654804b8b9a1b942968381051a1e8c07985f30be206cc0ab85d304d2099c24b8343022e1e443ca87270e6e1bcc15b804b22c90f0e00184df09c613846da80c1187230aa060c4df09c6138424292208007000c6d692531951000e6548441001a000c92f87530dca042c0b690e91b16023467980c112ea06ac271819d09ca36d40a38463007635cc02b83c300f2020a220d25f0e92406c6e190e91b1615e41f38ca924a611046d65253a4ba355c01b925f0ea61b9427184e1071e420422c8d0b24a6371a220c4411b39498602b9088a4bf370c92e8d570a520e4a220cdc324ba355c2948975088210fc92f8c7724c21d241c952619b8649746ab852921d2362c2bc838520360f942068d7300ae422429d87a6a4bf370c92e8d570a5243a46c58579070a138c27280330f9a1d2480d83e5081a35cc8578ccd008e1aea92ec4571b5a03044ba81ab033a36d40a384631ae6494627184e524a1413e827874ea4a703cc146810ea4a3015c1e683c2a49f036412c50e9a1d232a28e9c51108a931e663c8752a1d3138c270838d21d236b48408d0b01e6139483b8dc3080a355c29491c1806e0e6c3a986e50512043a874c97509c2139483b8095080a1004284870989c613946da870924a1284627084e5141b02742c3840093fb177413f47e789fe43a2232d1d317c903060608db483e3006c05640c1818210244ba8d5703e2371c508852d08ca120441783930e9e1ef43f385f108be138c27090811a160a3465447e789c6138421f85cd1b5a420468544659aae07c46e3852d2382194426f84e309c220ac92982831952117c1cc9081249d07c66ab91c112ea314426f84e309aa138427285eb08b232a46d6803701ea118c2328d73215e333492e87470e921d4c3a7900f0dca1e2c087835513fa27fc506848f0c6e1a7c85687e70fc21f543d5862b0b2e150c17982dd03e127f606089fd141f101c6c549fd89ca138c6ab838112ea1a5c34384e11b3a170c3848dc30a7614a42bc87a7087e27f42158a0ea4bb00dc08590350e9e1d1a8e0d1c10183367434b868709be170c06089f324b710ac4fa40c189ca27b205fc0bf01821aea8e0c4cb09be285c27191c11b69495626f92549423137c2708a0d12ea28446da525985620c2292bc4e309c248c292ad0031b6928462408a108f0708243c15253942e26cc2f78a14a4a3118c6b95173818645ca927c0f31a1516f60dc85bd09d5493684b810aa493122c923c7890e9525d69238974a0ab1ac482a91bd8186165c8de4c1789c625a427184e512ee10b45f7497789be138c5fd497592ea137c2718bfb12ea25dc27184e51b3a2f562158bee92ef138c5fe47c5a21a0dfa2dec7c50b7925d69248d9d09be138c2728977182a30b42178bd312ea01e48ad49779b3a138c2728409080e370c6ab8d8b0a5225dc2158431178a25c403c924d07ad25de27184e5182e10b42068bd512ee35cc03c924da15e31dc66680470fe1492e3578378a493137c27184e513f628149238a0708563672923c6970d0e170a886d10d0e81473626f84e3090e4732922c2b90605490e2428b40a4630e3c84052278562099a90ac29d03c1484602b83c2a40b19340b4832ca2c31a9431b91608ba7174c31c8268a25f0184897520186b642d23bec6b30ef9422e07985cd051a043c845826892f72ce42b0497992f625e2394c5210e51))) (q (q (ReplayFast.packedGroup 6 0x120c2af8c6f187e0eac223859308561ab42e785d10f5646821d4c19d0356051c2ad83a70ab20f648528523006e0e6c3a986d30dca1d2426f84e309c213944f089e313be279422c83a901ea471c6d443a987520e0c26a810b017e1aec0dc815707c211ac6278c731b5201ac236842d0ded11ae26a846b08c631348198494a14b156c1d381ab09be138c0ce85591aaa439c8528c6707b2051c09b89e1238e2792852c40f00aa00ec654855b074e15641e950818bba180a81cc03520720782511ca23085628a26bcc29103c133460988cc580764972620c2a706151b16144829719f1103e664840f0d8a35e465f46c58ab2124c01c8523081e156c620838309f2137c27184d509ca0e6c3a487530e9e1d2c3aa87770dca1ef43c586bf214a33446638463088e11145e28bd30762173c31d80bf009a3314313c10b091a189c0ab81b903261b143d68799082613aa668c4e309c20e3c840845919a1429627184e101ea03cc66392311971331620784f909be138c27291cd0abe42945e28bd308563312852c4df2149103e2ad83a70ab2103c1e950e5804600540564ce580020e6a668ccb9243e3352207c55b08ba334422b8ce5081d35e62ad84e308ba33445eb845719cb118c6634cd199aa18846644cb7873a02c22adc5590ab6124a2e9c4e309ca174a2adc4410ab6441409b8217033a06ac0a384df09c62674384c999090226822adccb71982156c28487970e1132de27284e3215e494465f85590926148c01b839b0ea61b9402b855b0a1a142c2708cb721021154872801501da0a240878cbd8262362a65bc0e70ab2124c91084e509c642bc9288cbf0a4600dc1cd87530dca015c2ad850f0a1a14242ac849301ea00dc65e8cb70472334265ec03b03560694049802d046646cc081816d062604443eec29719791c2667282391af1156e9308cc10ab2156c38484928ab71564249855b21ca495c91087dd197600d410a852503c21c0c3718441239703d48f951658e321e9c13485752395156e9308cc12176156c660908980aa342e01d8ca981ce01f22add0e7007600d414482b1198201542ac80e700f604c41e9908d08ba10fa27cc5590a76150429f84f9220a49842ad84928fbb498492f455b8a8214fc27c91050ab614ec660870985120a448729227197513e610b84f88cff115422f44f98a8214fc27c90e50ab61564144849289f3342c032855b050614fc2a0853b0356138c0ce84e50ab213e465d814d027632a431489e9087e177433f90af07b20e744fb467f83561a4c66082d32112007413e44f99a16019429f8541035606748738137028e13e421f8621134113e6873855b0bba0a5c2a0853f21ce156c141853b09f2330415c827d003a324227cc5410a7e495c91080f51a1604dc017855b050613e429d84e309ca42bc8449165197a010400e86c90da61aec13f875306261f7465b867f011a36b438450e589c613949294ca98526156e29f85410ab611024bbc21703c10ade01b839b0e921c640798267056e0e622adc53f0a82156c21f897721ca19fa4bbc5590926115c4bb853f0a82156c21f862109e213dc2f887cf0dc6488407a926492ef156c921853f0a8214ec65490e7026e25dc22f910524a2497e660922780aa3242873c5590925439631084f109ee4392654c4e309c215641c79081092625de29f85410ab610fc31084f109ee17c43e487190a7604dc88289770cfe49446608d01217603cc91349778c4213c427b90e68ab714fc2a084f109ee14ec27184e10ab648841c7908108b6176c4bb867f08aa00dc076801d07360e648448749026e33046348d010e32498a2add25f0ab604c46548a3e8ab7156c93485410a7e441427885590062085c0f087030dc61b44037800b24cd49a6921853f0a8213dc29d855924a2330485d805519220ac468080f704ce1c7437192678926499601a810ea4bf156c921853f0a8213c427b853b054625dc01a80f524be043c36e90350e321c040f08217220a49446608d0124c7489c85d525f826204dc8829251007a330492ec0551b15156e921853f0a8213c427b84df09c6139433f897701ea00dc1cc839b0e921d4c3bb86e5088e044424184850ab60a9c2ff8c3d06ae34cc8578cbc8ab71a5c34384df0ab2497c2ad925ca4bf137c550525d8b862d1a92ac74d0f76163a921c5592486124a872c03921c9490e2a0853f1976110431481ab09c6067427084e502720524417924301ea03cc910908124a734048578cb8a48706ac0ce81490a7e15042208cbb027218a426f84e3141227a427883990cfe0e74801522189c6139466390af1ad5470e10a81e0a2cb4224020806ea20b138c2728c69215e315a874c2b9060932ee27184e51a3242bc65d50bda01e1b226e3c20b042e315a6cec0930461362e073807a8d87011c3614ca989be138c4d7c9af248626ca4d7c481090e26ba249ccaf1b3a124c0018525193e32a44bb8cb31b160e143d486bf0b6a157c3108ca4892732a42494dc389c2139404a8400995315e42bd8ca91935124e2498459194536d612482588927000c249845d192936b627084e5080a41da6cecc9b142208e464244938a4a25dc1c3803907361d243d385d5190e1d2c35f8c9f0b6a158411c8c85042a082c10b8c8b1902124c62a4d8b89c613842e585cd1ae7328c9188c869aaf0bb409e910506f5) (ReplayFast.packedGroup 6 0x4c6e8d291c8a633153c1e051cf818e04a403151c9a392473a33ad2dd0ce90cce199834706922952984c9d50366297297bc5dd2611460e46a88cf0902232a585c481161505d61a392f7230605d25dcc48117714c5e5ce8b9b08562e525c1c15702aa2e0a98ac529246d46160db8347230a4bda962c091011e06c249ad2c512694c4e01f80ac84f303f418a8278a6231604118530f813206c20a2d00902894c361ab92a4a40309b4900819f05a14c2e008801b01694c262f3845ea60f04b42f382d4a60b06841975303889a2a9233cc5ef0d5219e2980c581045d1e163c28742a5ff163459d52fd8856277a940c1170c164a0297dc5ff0ce11da63b48742a5f3151c2b652f7836e0d1c1bd52d986024b623e9c1170c161f4a979c2ed147d1fce34c868d0d2e1a4455287f303aa075c97952f585a20b3c094906c831b1a8c083818ca5e70b540cf832ea5e3074c0eb82cea5df16046ce418d836613a43ce879b0dd21bb40c6813c8cf319e427452ed8d1a1a141ae8670a5d71e3c3d752e98a8e15aa8d3c30f068605548d352e787664b52684c5a71a114b962f5845ea5c74b7428d52e18032009c05a52df8d1a1a4422685f90bd14b761c7838b08ed179e0eb838f0bce146a96dc17901694b66138914aa5af179c22f4675825611f2319c44d213d18be31986750c5d4b562268476a5a7113481e52d1839a13ba856c0d70361249e0dc89268cf31e743cd87d50f7e18b433c90aca59f025c11846f18952067c23f416f8c6e055c32d86f102dd4b3639786f496972d2c8f647d38fa618b2965c313045d4b26136904ca58f04b416a52c589ce47ca579c48315e54b0e02b8422a58302440b55283a5062f8a86cc34f21b14afe1369200a227067c16a50e7822e439a885c33f22151e4e35891130f2511be304846e8f6f01243db923aa57b0c7c0d852bb890e2e4295cc60b05d218c295bc39f0c0214e22d6c3b30b594ad630083a30a714ace07e81b0a56303d422352af825a0b4a956c03903c14aae01880391be9461e2a291869cc3065c23e4e599cb20a2c730528581fa4a12954c1b7069e1f42953c78f0e794a960ab919f2355061618982aa82e705cc0c2817498cb1a343428c64a547116481e418d831a05ba619cc3b1432120c61952a183060d9294fc6ad20dd4a7617e89d6a53701741015155837a455294cc409016949f6048927ca52f16345d052958b1a2f0a949c169065d4a46030906ca51f41f4039527b80ba49ea946c58d15cd4a2e2a08c51203340642b05289837a4a1e1bd8dc90c614a1618a827ea507121c5f452818dd21c9c3ea90e7027a0a34316507f8c16045c83f527f8d5206fc24384ec83e300440f8527d82ee02b293dc2bf040545be0e2916ea4f302440bb80b4a4ef0c6411950f5a1ea13b293ac183016549ce26584cf0165436686c905d0f2545be358916f0f251ede3db806ca4e303ec22a526f8c1618c2936c3cf00ae4042935c40720d549a604980b0a4cf0aec931c0f904f94986019804718a242f685e806ca4bf1734079826892f725ec1cd525d95960d5c50e525381e64072920c01b0461349e1c38d26a1bf0a5486f517d83ae45f2644c51f24810a6e14d8c88a1230c04848508d851a42326e1c0fd1b85490e0dc84e892ef14944bb522781ce46ca6bcc0351af11df61b8877ca2330d5c88c522186964492641c21119050c3e1a1830ea26306dc898521f8372459a3efc64b0fbd1e4e3588792999b032c83d440f881e3332904c5230f9947e601f8405221147ce56e842d15c14746296839aa38f12741ff51c38a4600e48e151a58c2e46928e0c5470a921a6a855c54d2155468629a9208a2d714d481850e78c160ad24aecbdb12ba10b45e350a58afe1002819c54f0789016e02d81b0a00710c45df441b8186165c20d4f718392031c0d84e739ce60a2414e8f709ce73a941458e729b8706940d1917504fd27be8018bfb090e27ba31dc4810c7534262d1851a999f1a343854b4583721ac45a247e58d621f92627c58d0d4216ea621c09304650596270816497a3055c0dc817093c306dc8b546f785c60b8450a463b8d524712313c7a50e8a4372235c40d17e9013622e8559009a124a1d4c5750af2370c6c3410588c647d2026d0a50a46156c20783a70ab200dc1cd87530dca1c142358d0907a6013492b85dd075203b407a89e1020a409410a8d210572187e151827c8753148c01b839b0e961afc207855b074e0e6414183a903b247e21d4d2570356137c0ce8693199d01362ad83a70ab234241e9846b07524294291803707361d3c3c587530dca1d2430f83990c3e103c02a855b0512013230fc0ed0dee313a026cc430eee1d541c184f909c6135427090331a0e118c24683ab0762122c5e884470c3e02fc026863b0c4d40ce37b80151951342623590a50a4640cc6268d08a06711ac20790a50a46495c6d480f507320a0c14890e91a49333e874814923a22792627c0f501e6341a626c0f323812786089810b050603b407986f71a0e177413e82910572348237bc4e309c2176c22a45cf8af2163a235c3a919a2103a1d4c459075206740d581470ab60e9c2ac83d9214a148c01b839b0e961afc3a986d30e921ddc3aa84df09c6173c09b8c6f08c603d42358bd28b9f1d5401b85230ab631cc10b8ccf1b3511ae0df83a709f2135434991d1026e)) (q (ReplayFast.packedGroup 6 0x4dfe1d991a4a6f7121461052298a6248a29bccee304163f5a138c0e704e14d165c38a0f17794bb617c8a148aa315440ff51a9a5da4d1a09ecedb0412389a08dc117027a46a408d5101a68a2eb22ddc6ad220216ea9bacabb15b20b8c5534af395762b6417d89928e131c242438af2a6e7121c564534384723c62554cae5157a0b8c5544c659c363b4c7c18c651f414d069a08213040e37b29a0ce1b04123b4a6f4ce4f041637a299ecef50412391a77fcae315c210ac56e4b6b96d63bfc1048e5296d7085c1058dec949f293c5b552eda20e30ea891d2ed22454bf697e89e6a5f74d0c5df52eda20e4d02911c08d244542f602390bc90c34cf4184463f95be120c4ca42e190222184241886684e30b8413886990d1a1a5c34880e101d2426c9b985ff007e0b842cf86990d1a1a5c34292ed0ce2102493c930b03624dec97d863f26f14bee97d86990d2e00fc34686850ce2102493c81b126f64bb498585a125de0b84141937507b54df64ca8ae505f62af29bac59f01b24ca40969374a6f74bb4204930b05c2167c9bd812326f14dee34686850ce24bb4204930b25f60b842cf869126de4de699483daa5f700fc1c485a103a64d8c97d801b06ba4a629b9c68d0d221a6434b909b07b94da6157933d85720ab2138c68d0d0a4da413885fd88ba19c2138c5ff0bfa4ba49b4838906ba1024985933d08ae00fc05a82e107b6096c1388093050603642d590a926e64ca407492d323c60a849bac7d726aa4dd49bbca491c354dd698188c30a5e14947fd42718d1a1a442a8820326c609c485453698bfa4ba49b453738b5642a496f9328a6d30f741705261a6d2498410a82071bd549869308e18a6d3084c10b82091da14d96292852b0a623f7a9b1c55120d949861058ddca363082c8b845fd85c20e7c2fe4c65842249822fec5fd04b616ac074936901c231941ad92ed0a060b841ea936326521a448f191b0a6c71a6434b801b003a017c98581b1097205aa9aaced304723ab2981c20926c946c69b782ab255e46c2970c5cd0be540ce0058398977338041058dda9707172c2f94a31946238a41058dde9463082410b8edc8ec31d841f248c384124d8a170c4cb05c117de70b82091d9d0b8617088c306ba4cf49708a310bfa17da518c2e104ae1a4426088c306ba4c2c2cf903306b60cc45c38b83096a115c23b8bbd038a430c51891c905ae052a5c1c4c105c2167c34686910d321a5c84d88c306ba4c2c198835b170e40cc99e8539177a071486191bb0e8612d49818bb91705230e46288c325f71a34342867118ca17de2fb8aa496a70cdc9aa44659c86082477842e184b609442d584c101d21a3434286910ae217fc267867125f64c2c198903305c242448d18bbf16a611949b8cad915aa12045684b5396a62b32170c4cf0d220b845c34465a3162ef45dc8464a50f4db49b84b5397822d4c5328b870aba4a1a9b6c21326d94dc676682091c294dbe18482a1258d4d9e2d190652649462e9b3918aa6db081c6f3533fa67e2f029b5cad915aa121c4c9536984a2096a75dc21704123aea9b3c21704123bca9b2c0470d954d8e02393618a561b2e01886cb03c14d7e79a82371f554a3e3e68033251d4d7611b8fc2a6b701240238eeaa6b300dc82353578a560782039c03100e5456611c8ebaa24b38ac7e38fab006648248ac897696d72dac52e4a49847237c24c4ca4914ae0cfc5b2498193122602886c6af221a44925b5c33f16d529261a5833514914d560aa905aa50f06dc94352fb8d1a1a141ad92fa8fa70ba43e95309837a0bec9a3498193024c2299cc6ab26720dfa9a9c68522414d4619f8b6694a30d2c19a8a50a67b005c01280b4a40348045c842e193120b843a187a10dde4d3c35890c3267e4cf29a7ca6b13c22dda900d20113990b864c482e10d560b6a9a6c1bd036e260a518c3770e861cec3778b830e5a1aac518905b13c2055c5ba4b89971a2e245c7534b881a23229a4c53119e94d1e357837ea68b2e9c24289d4a68710ac5db53418d5e16ea5c4c42b171148062438b8ca237071435884ed20ba46ea527c34b066a293a61dc6af0b712a3609b8e7894a70fac21146f78142029c80542e193122a3416b82e12402294c8dd912318750b8617086f7069646ea546c37706fe1abc5464a3194d2292488d8a30a67f121c4ee52b394d6121c4c14a8d86962a32522c38b07120f524c4c981037a06dc4c4498b8202117a170ca4505c2262a8d8d2b305012e0e3778a7d170605c25b1d1b109a51bde37b8b62a67b13ac991d323181d16b62a785aca5c718cc971533b885a2e2299ccdc90c5d07d602781f4867b1a7c24384e886770cec19e8a62975f1aac5d75337807602ba0bac10702e94cd614b8ea49eaf39e41448f56a667071427650c5a18a13aa998c17d03a13986730902ca50f182c1719286a5cf1bbc0b9467f896619fa90dc69125ce34224bcc13112f117a6008921a84e309c42f453038d2211dc96e93028de31a3434886f0a65f0d3c9524baf8d3e2eba97ed2fd13c94ace34c869701f24aca996c6af06f54cae24388cc98671aac1bd4c2d86722922503cc33185a281c5094c2d890e12146164a078902281a994c54f07914c9e2ee827ca64b032c211532388562fda943c6ab250d4c860638062a5131aac9444981838a06e40df8980a63f134c98ec4570951) (ReplayFast.packedGroup 6 0x15ac1e94c8d89ba13640cb819908fa1a4425f8c928b4f169c816868509ba136425f8c8d21920ee40d38c93884e2fc2646c50b0a12137426c84db182611541da802307fe10822d3c4dd09b2136c0cb81992192304c1da85a7084d31ee3da8c71897e13645dd47b589b2135c5ed84d709b223ec26e8c1d09b630a41c784390962486c21381a718064eec4df86910c1e10841f6851a88ff10842118691034e11fa378c169229d192637884208c8b1914324851a8f1b167c38547898196109a3b8c4db09ae2f4a3b3c5490c1e146a244c24916b910ce3b384890b6a01fc26e84d70ee2369c6e287790eda10ca3b8c07f0c4212242da852119f61e1c3c587890eee1ed43e58dc50abe13dc2f8829d19411d9e03f84890b6a137426b877100fe12243b384571aa51d9e2908dca891301fc24485210ece356a244c40909111dce3b78758891336e43b9843900fe136c26b862109121e1c3aa92171aee1e3463d83cd240d1e3603f84db09ae1884244878d0e0a4ecc65647739ab601fc2908767995a00dc9238db88e3f1e243e543e989ba1364046857d07d112c626e84d909b6135c61483b3183910e638f807f096210e43b34565830647e221ccc930b6a31c42048217087225dc11e829d193247e40c18c8c8873324c2da8c71007e147426e84d70e061bfc3b986bf0872159406c862127863612670c4f50b1d31c626e84d707c610cc3b1c76d0ec51d9e258807f0e3e324c2da84dd09ae1d9c3b8c4330ee21e2c67d47678a6a324c2da8c7119c2137426b84330ece1dac1e68755242e35b2670c4dd09ae10142198d850ed6406c1f14c939b7233ec3c3878d0eaa1c1490b8d77195a00fc14e897718f612f607384bc8ecf137426b93cc897b0f349ca44b18e3e102438f85351b8201fc3b384d909ae060c25e8d3d0cae301c2588c0c8ecf1c7c01f85351b82137426c84d7016a021404a8d890af20fa43b1876d278e10d238fd0f900fe140426e84d71ab6353c3b58435278a101c6a283e30ece1c7c11e8d2f04723384621830d0626324c67e8e7124bd4f1606c92752789353e280901b0eee0f8c6a28d5f1b8a353a67dc4db09ae33ea9e3c0d901654f1611e8d2ea78702540584dcb9b96137426b85b50865491e26d84d70c42491c1cd53b3853a25da923d247091112f626c84d7097a132460150f9a78643e49d950fda1fa0e6a9e1c0d90a3a137426b84351b974ebc1c94dc58b96136426d84429b7b01548554d91812a00b26bdc0930059358626c84db0b960e5c87e84429963136c26b813709164f3c3bb878698fb023c04a870a80ff4f446b0807f18fa32c46e28dbd0ed61d5480d92171af6372c1f18d91080a085c26e84db159a2b741d98ade87c7137426c857907c536f665893c31b89334e03686d30ee932c69e88d610a6a32c403f8c7d005e137426b93c50ebe1d64369876f086616bc2b890cf0796334c6de8d7b026e082491653c580fe31f49e88d6109ba136c9e593d11ac214d426d90d10ade334c2a587071af501fe9e88d6109b6135c01e93d30ed61dc43aa878b278a4f1c6e283d100fd4f1e9e9876b0eaa4f143b8878b27a2358401e84db09ae485c6bd83cd00ff4f1c03f521789ba136c90b53d3a7a2358426e84d7086616bc9e18dc507a215c29e8ccb109ba136c26b8dbd0e8e1d243a7874b0eaa1e2c3b6848b086a04c409b8c7d278a036401d807a9af308546bc53cf89b2136c07a8444a7970f2c9e553c389ba135c9e153cd977e2edc5de86b71ff94f2e6bd93c980920eb29e3c131091636f29e2c4dd09b6010402b83ad1af54ece26e84d727654f0e21985b51b954f061048cf4a77f175413343e78af20f9a3c9c1c50f254c064ac8bbd085a2eda912d301244a1c2a2c5c09d0b154ef603093bc9fff005c01280b0840b3ffc1024e71853a0a2c73853bd8aae0f129ddc61308f94ee61c7844f01a146b618d91aca76f1424280856ea76b178c2ef869aa76747dc9d78432a763153410153af8ede1d322ecc5d90bae1a6a9d6c1b506ae05c268ac5cd01ee407468a8446a757190c19753a983824e9e1a682da8db706d436d4d2583820cd416d4d239a4a348c0d853a585f6283a06fc1c101bd4e8e1d989bf1ab3069c21340dfa3be037a237c119090a11ba276c6ad09d918ee35482ef1ab218ea9d0c3b30c1913b60e1843109d94e7e17d90dca6330f0498c939d8aa61a6a8b4c1d304a940de8b482d4821300d40f0903702114ce60e09338a7374e6c589834d16594e6e1a2835317254e6603e805100ae109a9cbc42f22914e5602b807ca7271a3434085c2a71b159c2b480b6a6eb04841854113a37a46ea026c04d000504360898005021916f635685bca5b300bc1cd429b8a4e0a6a5d7c6a9175d439e17490e6a5ab183c96a52af806647424bbc03112ed4a4630892d88c67183c31951798c2e4aba5aec55725211c6e1c5871a88cf1364233477f81ea1dfa373c4810dcd2d661ba9178969f16ac2cf825a95532aa45ac8b4f173d2d6616f82f916b92d3e1738b4e969b4dd45ac82e705f22d325accb5905be2e429c5d38d181d4df69be939327162e7a9c9c2f905fa273a9c8cf9304163b329c7c6a909d14e36604848713e94e2e17b89f6a71308e479f5109880e44229c3c21b0e1b1c3439f5385841648a2983d30720794e0e0a081b0a7032bfc57784851339)))) (q (q (q (ReplayFast.packedGroup 6 0x33ec41e489b8176070c80684ea911b205c41e84c71155205e4558817097e22da40bc8b1117a1a7c446818910ea0dbc1c6838f09ae06e440b84e90f321e843d691ef113522c60c4887507160e342c88597084222ba40bc481090e22c487c881691670e2c1c690ee8313467c8c688c1031246fc8a788bb085222bc1c5838d06c616347d88fb7081a3ef20c4d1bf233e4634460914f11761a8421488af0b26137441e838d071e1bc445986370b1a46ac3f092a503121eac44688bca37f46348cf88c106ae20f28a7c257229d467e26588aaa31b453c67dc0a9115528ce67d8a32a313121c47651778b1a4c328b4c58d23d942fe85f8a44a2bf120c407488d87160e3c3058609111a3124458514f915644e62668027003202b287cc38b071e43c60918478885316ac214489b913618dc37888b288530e2c1c680d5085143be2cf8420a03f035480f505da0ba2b820c2c185055d43260e391909f2f3e5c1478fbe93532c9c24389a8a15b4ebc21b506da1b2287a82eca2121b22b9a7b4c26d06150ba62a98617242504fe243811705d204fa7b2d2c521593a6e17a8a969cef185c9834e71858a4af2737d0210f69372e280922a9b87353c6e0c10120790fde06783f681370dd4066809b036136e6227845e8e131c249c04db795c226542438ae49b6716141954d7b83aa015c1c5803b1af51c963c787249b57127426943b987160ee4969851a9b4f121c4cf40c5819603141fe4d918a8225ea077c13301de49921fbc3f70e15362601b90f09b0b401c12a4d778b3e4ca26b8c0cb0f1935b685783d49ab715346ac4b0f8d7a15ac7cd42e785ce2c3a6acc1212535354e877810c9a9f185c9634d4587661e2269ec64b065d34be09d922c99fb011c67e47b58f6a42ba67ec20d2431128e2c184a307fd027604e8587046133ee1458299053a39ba519ca3305120a5c7b24a339d2a0a1c73b43bf8b3e0efc213433b845a033c912433394660ccc19d8a4699df480c67782391b6d335e28585030add333e2719176999745d41404cb1a38e117a656c24f20d911d623a83c8994f0c541404ca1812a4d4c2124c998492335c3cb46f386da045c3794c9393e6323692d89ec98f7067c1954c758d4a31c60ab905a986702f49cb449989d6462424c4b3996724822611c22d012e4c3a60ec2f921b9207e40f881d00592fe65fc92f313ed2fe617782fb13552fc607b93be96fb0d3419a8b7c976339c47b482891d352a0e17c929c9433286417b8bb091e71424280856a89db103427648e78a1e141c2b548cd83aa45a23dad03d200d1dc68d28b5d22f11d8613782cc8cfb14d42a583cb0add19260de81c112410c8e09083730d360c8c89e460f82420dcc30b91790d360c8e16a83010646370a2edc4e309ca0f2c0d645d782621fc22d3c46323f913b63b091f68977039c13044b189da41749a3447f86ea16a434d4439854a41320d6c54b078101fe03f81ad09ba136464984ab00fd10ce01d8d908317048c81d407f80fe06b426e84d909ae30742f5867d0322062c33b8bf3097612e45418c2306ae0fe68cf865a835b10e40d6847f083a135c1fc843288ff10cc25984db09ae2fec21cc4ab086706b426c84db09ae10cc614841d17b510ce5fc84bf035a136420e8bba87eb196c8ae8c32835b01fc3b88433035a176c2eb83f508fe0ecc5f8860f08f506b63da84330ee201fc26b81ad0a6e14cc8c683f989662ef21fac7b508661dc424e83eb0872169a0d6c4330f6a0fd43b884d509ae06b422585a7076623321fac38f071a0e2c32441ad9a120fe464686450a360fd438581ad09621a6a3dac4330ee201fc26c84d708b2169c1d98bda88671dc426b84db09b210cc61447718ee212ac5fc4771a05a065c0cc9129095631c2176c1690c9a0caa0bac2ed02e914ee6e4862a89631a2c23887b488730ecc63d441d8d0a1a0c9d143f98a16143c1de8c8c80ff01fc25584b080ff0fe403f845e87f30fe4258843909b6135c1c7841d089623cc2288d09093a108220ec3f9083a12c426d84d7076610ce2598bfa80ff115c26d84d707f21074219807f0a7631d41e585a7073a2fea29dc4dd09b60f341e8860d1ae236ac6e287790eae0eac383853b2272332a1fccc990ee2137426b88e911ce136c60a841d096210cc21c844b07420fe41e58c759b6631d46d58cb1194d326625884d709ba136c64c8c148ee3137426b84db182a107425884390ee23266225845e8ee3137426b88e911ce136c60a83cd007a0fe622592d5237e11e43458613033e04ac28d83f90951107626e84d7179212c420e844b0ee132366848421084e0fd40d393bb0a352f4e2cf92f8883b136c26b841d17a5183e0cf81a7199e12a220ec4b10b4e183c348868d083a479423d460f8c1e12c40d3870b07d631ee26b8bbc8c1f169c1de838b096210e426b847b0d16183c3da870b07ea233428d47b58342107c25445a788f211dc0d38691084d12c626b84d90f6a23ec26e8c1d09b630a447e85a7087231ec258921b1ab211e263dc7b517e3136426b8bda8f6b2fe426e84d9097e1ed45f8437ba2be0dea3dac7b5097e169c23b84d918f51ed62d38683205a065c23c84d9097e1ed463dc3b317751ed626e84d917e1169e2d387b517f3136426d84bf17f1169e26e8c7b08721ed42d38c8d07661364649c4bf17e1323664684ef08ae) (ReplayFast.packedGroup 6 0x170a282c8ad0d62075c0e985051a9e0b3416a88e305ae181486e88eb0e7e12043ea86310ab2456a282c8ad111e14140a388208a0b1f0c39f86e900ce04fc47544b9897216ec27787ad11b23ffc46f882311ae164c0e988a90b22071416b80e70a0a15648c545bb89de1eb441188d911ae10ac46f459183a6039c94344b984c213bc2dd85190972164448280a911721ac44528b53109116463d688630a32211c05483630f5a0324466859109de208c0e9858d01ce22fc477890d109e28c421585592219211e428884710c702a441f48518a3202a41b1484783a63b7c10480e71c55210e61d9107249512e625c85bb908602a43d680c9119a164441f884709de1eb441188ad117220ec45a842b037216ea421c8430f59211e2778847120a212447f884d82ae2d12423c4ef0f5a208c35788472376445c3a1842b0dde21045e888e4908f23ec6388844908702a441f84cb108622e42c688be9087210c424891118ea23fa421c6af0b1a213c6388902907f0cc4413883510760cfc44c4835866a0d2c41c482f83824d1a416c8bf06822262277c4bf09dd209e0eb81d5064e0ca40d0868d11991b6e0d3825489df1eb427780c926a62332277c8030f5a074c0ea84c30db6237c2d08255033213ba36dc6db0d5e22a236dc83f0f5a208c46b842f0b2602f436d823d229222a2411c0d50b5623323d6c877104620ac3d688270a320d8a3d6c7ad10e6131443d88b11056131443d88350f5a2f4425c8878905702a412c482790fe21e443987ad104e31d441a48278306208e12c81d30f5a209c11c8edf01ce208c715482784b21eb40ea81d31d5e039c6f98823841221423d6c873066a0d341a2887110fe1eb443746598d42163432c481f8d4245a240dcee1041238b228cc1690a311eb60eb81d506b64352339c5a504a9037e35580de8cc315743d6465f8cc219cc32f4679890e19e240bc277065d203e354926e90134c8c6054807927624dc2408938900314c498147c5806e14b486f47ad838a10ac2c985048de3092412d465b936a16344db42e9a25e0ba489e4639806e49341cd4627807a01f22dec1b9036e06d44a9451983ae0754326832e8a2b035406582588a1b10747fe45058d5e1f12233d0531f390e3e358838e88531a8c27443f9837a4d1a1c7c62726650e360df90f487171aa4921438985e20bf451f436f85f243620c4c2fb2551009e1f086ba8033009c00c8518804f006401384cd20c610a2010c1b90d4605ba00cc021071e460c0c48827004e006489c80b0831306241c7838d07f2120c4168021217e205c1b7859308560e241c588af07a615642de43f980420624483802110560e3c1c688af11ba06cc26584b3121e14343509176831300841c7838d03120fe4415848512150fe62408483105d0dbe474918910450626413838f071a0fe4282818906de120447084cb099a244c42688b3236e23b21b7c021071e0e3426d88dd06de242c43e8609017622cc47484cb099a12cc2cb890f108e23f434f8637036a119c3d6450580420e3c1c681c10a0a237445988e90996133425980bd121e211c37888fc8a0b0e3c1c6848111c2132c26684b312262134459890111da10b428a43f980420e3c1c6880709022022057c1b70d5e4cba010c4c311420e3c1c68485097e0082015c34f18e900860158021004e0064057881f104e23121c7c38f09860fe41c4838b07aa141401390628a0b0e3c0b690f9098e203a1c7c38b071e11e40cb92dd0d06009c1c4902d07f2489c1ea43f9a1f222dc40d438d900218e444383f911ea1ac447b82ef0a0a210c1c69185117623e21c6c3490bde0bbc355838d071e06dc8c283f502a2055c31a84a911e118e631c83f9898212ac85b84c311ee23e447885eb10861aac0ab8637036e0d3c1fc463991ea1ac40e2838d071e42dc47b85eb0bfe23e443182f91182210c1a783f50c7218dc32d48c185f21ac40e284b711e218dc1a683f4917b067c0a448bb82ae12d4478436f86d20dbc0c4887c901f22ec45e84cd101d22f624384cd108d22ee266884c916f233c24388d491631bb439e91ba915f00ac0108027003222bc26688dd0906207a457d15f108d228625f88e0904f01e452246f186d2119c3784515869e1ac40dc84eb0f3642dc3df85eb0a291bc63a191308cb7228437888f08a2b18dc352865a8a1b209c24188fc8a0b145428284cf0a1916562ca830e915704e41cc489ba12e0e52446c1a50d35221607390612365216e29892ac8c5b3cc411c8fdc8c07057c19345198852009c913450d87120e3c301845e88db09b416782cd0d1631ea214ca4508521464236862d0a0a2914286856e8c5b18b442d883d84123bea316c21710b511b6522885b0c5a37a2214ca4510b610a4236862d042a393a316c38d1c7a0e2c71a8a450a0a14342b688b32696390a236c38b1c6a29141c78c491196392c236883d1c2e0c04400881b11aa06f43559152885329141c5838f1892232c41e8389110a10a41808801103623540de86ab0c120dfc39f87d525ca18b2214ca45110a216c1c5838d1f163e142fb90db08523e6446448858426216a43ac66f08bd20f6522888503b2216a0fac54503e9205e1c5838d26492006400919f1181200641e888d116e21d440b880090eb10c421688bb116622ba41ec88d116e1a8c0c48875102e226c4004817902e)) (q (ReplayFast.packedGroup 6 0x20c228bc4ef0972087c44487f706b2146441b88910056222a0f3c1d90052075c0e981e713722204423888283cf07540eb84ef0972090412c860306be0d949d5819f0052072c283850f03ce15bc03c814685cb14a43f841e7803213bc25c824104b6180c1af83650d66145c28385c30fe60c12014c029061613bc0eb802503aa005c301835f06ca02d40f393ab098a0b940a88847106e2d1444947f789de22241ad88968df703cc2e686fa83cf12e412081d703a6143c0ea8848805312e4120825903ba0a0c25c84ef03ae00940e981d5002e039c41882a70c0602d4406871d1c1639546f68e031bb200a42e681e703ca088c10f80f31a9e1fdc37d471d8972075c0e981d50472376c6f78dcf1c0a0794079901d0e3a1d4482184091be900a625c851703ae00a40e981d51c1639546f68e031bb217340f38223043e03cc37d8d270ff2393428c8454901b077414184b903a60824427821f0472203472f81371df9213e0e981d51cae3ae40e981d503ae3aac09b90e31032212e1ce8eb09063074c0ea9341047220c4104821326a920c60e981d51be2081c6ed4825873a134a40ac1d303aa204e75d8bb8901b13bc1988813101a20541ad8519036e20c48b0882490930b3497a819f0d160cba423c4b903a607540f282df26a90b9625c81d303aa222c40a81e505ca4d52422c76d086d21066a7830884d703dc2ea826a8347068c44647e183721f823d6c5030f59207e1a0881e8cc30be433044b1838a12c240bc163102d11d62a98474877f034c1df483f81fa329a41dc5251af119260e286488ec304943b04839812646b21fbc5a307ed01fe03f8c9c906b01fc6a4482d80fe31b2415c07f19d520a603f8da0904f01fc6bf482380fe3652405c07f1b45200e03f8d668fff01fc6cc40d18032090425c80d08097136402547fd86da41fa3f5c1c321891f863518b4a8f5b142c97b42dd85ba4a023cfd3670f1105d60de81748e670bec944418d86aa063219ec1b306791c5e283850f0add1c5611c8dfe8c07060c27745059d6e08246fd44ef8972090438a8717043e13bc301825889df217427784d10a091c5e40285050152075c0ea84ef21aa227238ac50509de201405481d703aa435444e833511511b6646c842b11ad1976065870a8a0b141426084ee848f46ec83882468a0b141401280170cba08e405681d703aa13bc86a87ac8cbb075c0ea84ef21aa12e410f883906962262282c1d703aa13bc86a8505113220d436c81d503ae13bc86a860310a91416282833f0db212e4120825b0c06215c43391bb0e1e1cec432871522e6217c887885c8c07075441445058db2211425c880303ae075427790d50972141c0e9850f107620d48dd8eaf0e761c544199173041614144208f271be633341e7856e89df197425c82410e2e13bc415889c89df1c5c25c824104b2180c25c821f1016039c05484ef0a0a217238bc65d0c06202c25c8025002e1c5c41c821f015a039c277850510651c5e32e8603101612e43fe8899043e05548ed87350e661cb437787170fc24eb440f87ff11721fac3cf47fd901612e4898873b0e2a1cb48ed87fd0472009400b80ad0cba180c3d647eb802e1faa3fec65d0c0612e40ea9173113e3ca432e880b004a005c2c688a5015a1fae8848d708f3f45cc456465d8c06202c0eb81d50a320c9c3cf815f104619744488c75106d19760eb81d5064e057c25c882310161a940a883290c6a180c0e9905b0cba20cc0f287fc8cbb1a9432e87eb0e8a0de4171884a904707543cf888b0c06074c36b84b903ca215a301c80b03ae07541a68357105a180c41d480b83ae075445f880b066a0d2c4538603109d202e411880b09720754436882703ca225c3cf88a7043e20a628280e71be5209e0e981d50dad208e25c8241249d208603f8d34900b12e412082589007090412d47fd84723aba3fdc23b1d751eb625c81d303aa3b7c79480e7043e38ac10488548f3f075c0e981d506520c9c34591128daf3abc11c8ede8a0b074c0ea82091d5d13be25c81d50682087c6f944b98f5a12e427786d70f3e141421687fa8f3f208c12b885f085621a236bc4ef09721eb442b86d71042215236bc8270662445a282c82310bd13be25c84ef10cd12e627787ad03ae074c0ea84b90b42095405c81a1034e14143fe879f116a070406e86d70e8216ec48693ab11460cd41bb82d705be0b34449479f8ffa14140e981d50f5a12e42d082550172070c40186b10fca13ac9b6879f00ca4442401c7ad0972095c28287fd1046009400b88ad1ffe02b48c086d70f3e200c26888be9007070c8b347fd8a0a074c0ea87ad0972168412a81a104ae13bc0eb88050ffe200c40593ab0ffa208619a91169007095c3ff87c3869a445a282c7ad0972141412b8803099a095c36cc025002e02b2282c1d303aa1eb425c85a104aa069c0cc81a1017213bc41181d70a0a22d436c85bb121a4eac45189090d56349236cc7ad104612e40e985a103aa095405c8199034e141427788b503821d0c36c87c31052019c06d47c38f5a208c25c81d30b42075412a80b90332069c28284ef11b21f0c0a347e3a7560d7a3e1c4b900ca13343d681d303aa13bc45a81c10b42095405c883f108a1f8c36b874105b61aac48445bb8d4a4ea2282c42d11ae22b4463850511d601940e18c1d0e861b6406d45918d66) (ReplayFast.packedGroup 6 0x1d7c36986e510da118c1c188c7100e1f7426f84e309ca23240f98cb318fe03d409b802f021601240078447088a28144fd806b091a0f842e8842d0d5212620f9c6c500420a0c14e852f0b9631540f99245190107ce024875f0d8e1d741c1854504121be40f985750482088c9658c84918f201c485486d97723292403c80712421f7401084e51192232c6598493070e172c297926d148a325c640804f0a8a117c272849324da325c8d08403195e327c64d8579081a21b2403c9210fba201c22f86c5050646842659142900f2ee449087dd00420a0c26f84e309ca231c185937100f2117c1ce880723e626663ee899897731f7414e8dbe93330a746d248c78fba231c0108283133243a420749998416000a3eec6c5030619bc14183648d8b1b145fc8bd91a7e08e466e803b01ce020c26692688d8b2ee43628999184a11742728bd924da248401a82971a6e34cc69889010a6248ca362c02117b230943628a450fb930964cc845d09ca2f64936802112420bc46528c971946321c64a80390a620e6c3a48755120229146404bf9852e124a5ecc2830356137c271819d17722f640a3851697b32ee40d584df09c606740a38708977334e414b8ca495db11746aa49999332350414b8cb293330a644cc4a4580aa45fa512c031008e08240374999853a323a490c43d08b2232a48fd2571a210086010891f124234b249bc0230465248614e8c8a923f00841788cf7050606ac34985dd123e01340f182d304f629141898cdb047234a248fc02105e233dc14181af0356137c271819d034a14cc0a48d2311424202178c28705120bc2484c921123e120449142f184c600840d5819d191e322c24988c908b23294651845d192a24dc01c853104c6139493682f1121124de0a38c4085e343f40824021926e2ee422c82f10042081c14884e309ca2fe48578ca308c6325a178c02105d60bc416b81ab09c606740a489d280432ee414884e309ca0b5c34981ab13320b4c85784590bd6137c270828f17b232946518c9708c62bbc57a8aed004228942668ade97b319bc522499997b2013422c82d70356138c0ce84e502922fe485790ff052232946518c9718aa118c09d899897f30a446404bd985ae0a0c0d5869303c60b4c5dc845905220a142498ca51946321c2ee827d08ba007464a89ff0a6200e464b923312012ee6148829319652e7e14690e296971c645f84aa5954a00dc0198c54954b32540178c66948b2914645828f191d291614882971a2527fe27184e512b526e601b8c790e8d256e2a583c891cb06bc0d5819d034a239249bc2911949244e9188d6a9223078c026853321a1243e27c8cde921b06ac26f84e3033a051c8e4490b835606740a341ad89c613940d64909992e0a246804907806e354a482cc810412315244dc03711360442481cc7318ae31bc480c4630e0d23fe26f84e311fb145c38448cb89c2138c46492311196328a47dc5db192d23e6297828b25c123de2408bd891eb039c31348f189c6138468192311b0523be9138c6891db138c2708d0f246236ba475c95b1b3522ce4598a7091d303cc68848e59a4631cc09a8ca491c704dc09c8c5e91c3078c6e348dd881a361a46ccd031a0a1034680488f806a46c22cbc1bd111d126e0618597048d11a6231840d08d2104c975849a91af341c2318d0091ab06ac0ce814885eb2fe45cf89cf05ea2c52467c01b00f9233617c8a2091970a746d848c9918e32cc1458c86918f0a741448d10918b1b442a748c18356137c0ce84e5026e051c64948bf808e01242ad48bb960217bc57f48b98022311245bc5cb0b9a22d66a8925719fd210e17c855d108522ce6168a5688730a9c21c48b18026006c04c807b02864e0a457c03b21a522b673b88a996ba4692453cbcd090e277a452c89f11471cdc500848113f51cde24187369143132c90e489f982a4dec4ff489d82fa020a44cc28104fa0a8490248978a66420244ac40724e9224e3528b5291234dd416a488f8232355a446c1992059222e00b885c9113112c23c48878cbe051a02dc05f00b5220e88a903a91031e943a2939e90ff3c1411c8f6290fb034c016487b83f240da43cc34b222d21de04f80a50cbd21ce0ab90fb254e4aa2438cb5d20424ef224cc15703721262437c40520ee12dc8fc40018002002c087486da46a0eba224c0f50891215e00b885690d319140b5460f834a183a2a7c02f209510ce2a7939c803300642194645803219123b3c0190ecd218e00c907490a300648bd484f80324542425c01927191bde00c86f6828b00640a2484980323422423c01923cd20de00c91d8906300646124815803242a2406c019205d1fe600c917c8fef00648a047f380322a9205bc019016d1c7600c900a8cbf0064804412b803204aa016c0190059146e00c851a8c07457432f451783b2143e4d78a3e893f178c24f8454852b0a543de90352131141e0eb81d3053a0a2476341e783ae074c72c41dd87d61972014c20b1fe5005e27783310972009400b802903ce0a0c40287f305ae0a9c180860301ce02d40ee81e50a2e225444586ab06f21cf4388823f04121c720eec025002e02d409884b903ae141c0e9850f03aa1fdc10f8eab1cae20540ee856f21c6212a3fbc1d703a607540ed87f904721fda3fcc1d703a6397c762908b1e011fde7558e5721163afa3f9c80501ce))) (q (q (ReplayFast.packedGroup 6 0x8426f84e309ca3554107926d029a350c6a58463081a1cdc60a420f89c6137c22e820f1aaa325401a84591aa203d40078003009a13e4292820b111e07848fd89af0dfa1214151877723ea33fa107caed08ba345c26f84e3192a04e40a68003009a083c384414d88ba06b46a384591aa2008427184e524da350c61a8d4a8223000c026820b2049042e0208aed08b211746a8802109ca49b46a18105009e042a010c14d0042088c6334021829a31cc088802118fd044601c814d022231cc007845918de0e543a986e523963152111c45d029a31cc21f8c7e83e7003c914414d8446110408882d703e606ac0ce814d0426003c26f84e30276472491483a9073a358a220c11105ae06ac0ce814d09be138c90e822287530444109800f245214bc8f08499001622fc02491fb000623ec2e9422383e60444109803105ae003c6df852f03c21c0c3718223194a00048f041f388ba0444109800f2452355422c8111042600c4007845d2452003c6a881f3192a1b3c81a91ca83e733f469785d2835f003c8768d9708b2495c6d2848d1a0906b627084e50f29069620684368223003c0888c73034a366c0d68d55035e03642048dad08ba361c6df852f2606110420684df09ca2fcc5078b94835f06940d68d5518e600c40078dad08ba115c6c38dbf1b520e1429785cb1b760ea40d784411ade08242ed81e100061bf427c87a6835f06ac0ce81a5035a35540a38dad1b0e10246398d9b09be139420689ed12ce019c8f941ad98e6003c1c883d5074e11041049228834b31cc0d2800303e61c0c0d681af001e216c1048cc91b7608e46da8cf0835b366c63981a5000606b46b7803109be138427280d90d863554298839b0e961db422380a9080e36ec6c3823d081a2f1c5e48a67253e10da223c4e109ca41dc46e8bb683e731cc0d2800300621d440f98209199224446df852f073606ba0f9c1a50006003c91481af8d8635520d2c00f09be139427c88bf042e25dc29286cb0dfe036435f85610b5e23aa088c1af034a0444010c5eb087e319c01c83950e9e1ef43a487190ea630fc62a845f087a00842e6848d03e6012c060443f8a5e003c22b8c5518de00d42e580f5087e111c2318c69220a176c00184f90c4223848b8443f81ea172c00784df09c21e043bb86e50f92043c81f85f1170605b48e686511049044663f845d18aa319c5528c7f08b231bc07a800f072a1d243a987190dca04443ae845918de003c15382a318c6316c1ccc33f0baa09a20d2c1af0b8a1b043ae890b0d1e138c0d28399141204dc65985ff054e0a8c61b8c8f06560d045c043998eba242c21f868f09be06941cc8137090632cc2ff82a7054630f4647832b06822e121ccc68f034a0e6422c85ff054e0a8c50d87dd06560d044e4443f801e115c22e8db1196603d42318031026e10fa360c90d035e17140078807090a21b422b845d1b6232cc07a8463006210fe087843f0dbe1b04512486d835e1714486875d100e121448584810d1e137c0d2839908b217fc15382a3142e1f741958341138d201e3ae890b09be138c4038a05026e1a3c26f84e3034a32cc2ff82a7054630c4647832b06822dfa403c90b09be138c24382f10eba242c34784e3034a0e6422c85ff054e0a8c505832b138a0d043eec00f1a6234dc647853121d90e660078d631966117c298839924ae23a23aec00f0356137c271819d147e051c4d745c5835e1714486475b87aa152c2b545c589be138c0d5819d028e1c2418485c50eba06ac0ce81470bd6117c3ee800f042e0824001875b0bb6201c07a87ed0dba1ddc223846311ae0ae46604807990e0ae448247dd801e1f7409b84931946176c64b846324b234523eec0310612098c00781ab09c61a4c27282b105aa42348578ca3192e118c68a475d88ae1d74007852f04121264914813719291d763ae84e308ae13943ee8137100d1f7655284e3035606740a384e50fba201e6b68c808fbb4964846475d89c6115c92b84e51ada32e2363c5030ad5171600781ab09c6067427084f30b8a17342e581470d8e04dc24c875b08aa115c0768399116d1d6e6838cc70df30ae418446c789c613846b946c59a6e495c67c46c3881245aa2e8cb23164e120451f45a7881240c20d7c19d0356322c62f81af034a169c4718d228b4f00c400785a71a2e1744367903508ae48e469045d1806206bc0d5819d034a289465d804900d603646918d1d0812305c22b84631a41169e007853121da348422c92571a5a123467b449980620824361448d8a5a2e7a201c5271ab90f861ea82f1873a4872111c13b11c907ce0078c67208e31fa037d25719b1008627184e118b648c4637400f801e24843ee802100de176c22f406f8fba325c14e8d7c8043201c0f98031118e21b449087dd09be138c001849309f2149410b88bf239204dc037845f0da60e743dc82f1245e2302007c7dd1196201c436800f0042088a0f9c7dd03e5088e3ee80030b4e07ce63f829d18a9042e67f917f197d0086007886d12022484403822308c61f7401088c907c20bc4085840d075a010402481f28217008427084e502160a746408c9b080645fa085c7dd09c213940858d930807006c20183fa87c31f746b1829d19290bc64cc8c9e84471f741c8845e83e745fc481410b8fba00841788d1118fe33542d3917f0005003e3ad878b202a) (ReplayFast.packedGroup 6 0x1e4231840d00124ac2026c027006e0e543a4901b0eaa0004272802124da01e46b7840d18ee488c6648dbd19e1012e00184e5004200049368027006e01e4007806f0a520e5c3a48755203606b402584591ad6360c2068c770af200241f28cc7009a003487f8d07057206744558d20809706b4013803700de0e5c3a480031b2636c4025891e80df000c6e684591b5d012e079807900061394010800124da35f4206800f0eaa1c6480d8c77001233540258266801313ec27b8008809b03cc2728021000249b46b58079001e1d5438c8c7704ce331c025c2b121fd000e00185eb0221000e00188ed004e14b401b839b0e9e1ef43a986e50e921c640008559029a0084032800f09be138c27085cd091a03cc3e2901d0f4609a49ac85f306da09940d9869f00961fbc06087e11851000e013852d006e0e6c3a4901b09ca0084000926d009a000c2bd806f035a01e427184e111e2488c46c840d122501be013852d006e0e6c3a787bd0e921c643a980010ab205341c0800f0b9a1234079901d26b217cc3d3836d0d3e07a402580c10e45000e013852d006e0e6c3a787bd0ea61b943a48719001e000c2e6848d01e61e8c13485f3036615ca001c04d004e14b401b839b0e9e1ef43a4901b0eaa1394010800124da01e40078003142223c42bc806f0be613dc0ac840d00130f9400483ae80df0134013852d006e0e6c32b86c50306000c3a5876d0b1a1394010800124da01e40328a1111e200ec049808311de03640d2404d804e14b401b839b0e9e1ef43a986e50e921ddc0008559029a0084032800f01ea172c81f8b8321da0a549589359036619543f7400380de33b2000c1ad00f2009c01b800318721d2c35f852309f200046c785b50abe04cc02681ae826704cc00141af92ea364a000c003029a0004105855a800301e40138037000630e43a986e50e921d5427c8021001e31dc206840f075e334400041ab854e0d920cecdbf08b236a20accc4b004e17ac3a787bd0ea61d2438c8037001e35bc0888d6b24ae34042e6848d009603049ac414d83e6009a088c0270722465a03ccd9b022201e42318d97022201e4013800f08b2495c6d28d05193e1734246848526b1044608880030ab604ce013800f2709044601084e524da35a203cc079026606b46c0407989c613945e284e309ca137c60a802118320444354807912e22ba40e184eb0f4a2e8c3a28c1c8267137c27184d509c2106420b814d02b2487445084cd0266083c3518223033a487c3cc87a50e5a0dac5048a030c6e06bc0d584e30d260b44131826d061e27121b5c1b90356138c26a869309c2121c61581570de62d84168826304da0c3c5c042239512121c4c3420f986e121c505419d85ae138c90f87a50e8a4aa40ce89d2835f2a2c4de419d89c606262438ba8826706ac26f84e309aa1a4c2708c2f140a30a46188a870c6e1a7c0ab81b30ffa2d7c09982d105ae2e9c1b48189069e0fd439d861d0f5504ce0d984e309c2137c614815709aa098c1368b7f06d6469c1878133259905660138131193e14c40d7414d8042019400784df09c628fc5918b410d5226bc03c87eb1281044626f84e309ca044460a407d97ee25bc2168c0a804f01f4204807d0042494401384e32342000c0a681591b4a35a40ce8d970c42118c5ff419d88ae01f20acc14d00fa00848d08687004e1a5c2e1800309be13940ac85b51b9a18844044159829a01f401091a10d0e009c34b85c3000649442728c0f0c4235f42358dad1b25053603e80212342000c34b86870b8649442728d6f1b76366c2da846b1b5a361a03ec07d1aa9042e0c1922680fb137c271810b2392042c0138d63001e137c271814d0c4a345c03e8301164e1204591407d804e358c0a680210c42000c085845f09c2138c66b8455002a007403e84df26e215c487f8cbf04ae05645ab81e5161905662408b0b03ca2d520a6c1ab033a0524013802108be10f445a8c9505ae042c107813109ca138c9088d431ac622dc623800f09c22f345ef8bd71722053435880f3001e13543e487cf0e321b8c134810d02b20cdc31e84690f25083e26f8be48217009c6b188b70042003c0858223026201d41078d4313fe000c29086210be21c7c247420f870e083c6a543878042088c098810b004e358c00784df033a139459f8c2108be32548488621087a000c45a926d21fe03cc6a18cbf0f221d7c37292648447042c26f84e309ca227c6a580271ac622dc010800f041e350c02b89ff0006148431085f10f961afc48785b51ab9053620185f0821700840d5819d09c21394085926d1a86352c0a68079041e088c2408463183e2fdc0a484cd09960b5c5428c2710e62e92111c0271ac6138c27084e51832305c6098625099a132c5408c1b08be10f44398ba2841f10340d68d46829b352c26f84e30222103490e84071a8d044627184e51145042e0138d63116e003c27184e50006148431085f10f961afc487810b02221cdc50041118856352a085c0271ac6148431088b7001e17c43e586bf121e16bc01084df09ca01e44b98d4a804f009c46a814c804f0534098845908ba35440078c9501ea00d493290350e02044422e80211aaa053464a800f026211646a880f524ca1b743bb8035035a351c1c384e309ca49b46a18463020a111467f82a3167a042c013414d88ba06b46a384591aa2)) (q (ReplayFast.packedGroup 6 0x197c0a4497392e625e4523834114c529161ea89410791286e59a8a0f1629001e20684370ed61dd480d86d3000e01aa508c40d0f01283655e8ae115ba41545494a098ad2159c0ea85c10b7e42ac160801b115608b2456c3730c2e22b4502c58500f1280e1098e5093ff4bb44ea49fb83b2271e51f89ab090e2cd24e2ca99137b2aec56a8acf15220d1408948dd8a6e0e9246acfcb1f563a4c2468f62845f08bc1b988d5063223724d7c373025a185c037832500f123666a793bd234908be1b9822f070e161446c42e786e60b9a23fc98d13220bbc4d042e7825a11fc826405b80b628fc17c82e6866725cc19949a9825a185c13682d49333127c22f497b8a9218624bcc335069a29524bacb7d16ce0d045d0497386960d5c19f8b7092cf259c5c9834116c925c6359867092cf0d3419a8b7886a30d141a8835314c5252e046857d09d9252691e8072928311c422f492185220a4c75242d190c20b4248fc1a703320522489d02b028d244604c9276921f0c4c13d890d8a22310a485c5890a3523b61b288ed06c524262278478920b26442418ac083e707240bb80a503e61e52228c45109a5240e0d992a491ff43448ee46318d4e18c244dc32f0c8e226a47dc26504d2117a47ac26d06c5137e2c684de91e3370482648ab86e201e406088aa83531a540d4847c91df16243b348e98d1623a2327c64f070d23b6150832e91d7027c43148d58b0a2352474c58910c1239694189e691c7193494948e1852a02d2139c0a1015200b41b1816304e5237603788d9858601e246bc0010791235618d822e87df0fbc38546eb822e1baa465c46b03f9221633388849193218403c48c786c609c41af48c185a60b5445fc2a1061522de9b88abb15b641b456a44e1848212e40bb80a509c122d6180914a91630b0403c48af83a20c2415f806e84e709cc19748ab8c8e146a309cccf0c26146a450c42d1729227e0df89189137192c28d4135826a376409c8e50910b19b403c48818c1a2832436c31902ee0d8a430c6150c22146a422c9791211209611c8e00900f00fc65b45838b0601e2097c06f199e04ba3f7c079065e069430c464f863201ba2f2c5e50c9d13861ba865f09c1035e04b80d68fd7297c19f8b6c8c471fac3118fc90c4a3f02311c6230c523f123f5cf7d1ef218847bb47e992920d044ab47e1812202b23eed2530f9f2abc8e84135827604d475347cb9c1a2a347bb43fd98fa42ba0b0c09507fa02d4284816104091f1604892da8f47185c0968295106d08160f18cb500de1c7410247958406214438e806e8f0314a485687cc8e1b1e043868a568f030d341a58a708c7305fc0bc806e8a9f04dc96c86390ea6002c369854e8e8f04dc3a3907d00e5002621b876b0eaa406c00487a68efb2184185477394da0d2c5c7475fa4ba0d2c1a68a2e8ebb1dcc21b4737853a48a2391cf7d053a39e238fc74b081a21122edc5db1f7d1c6e2928b3924751c361ab8b928dc7148c4bd46df8286050414a46dd8286050403746cf808e150491f46c5852a02c2360c85100dd1a6e07480e100dd1a5e02892c28bb319142ec4693852a00b2347c65f20c108ae115802c8d0f0dc41ad831b0d7206c232bc9a9147d190629780352429176e14e8e8a8abf039c2af45d98b061002187c4f50ade1524187455f8abe0f4404085d9028609842df85c10a6a00f42b793b70a92176c12c463d854e0c1230ec94b16e610b45bb45db80aa014400d837504aa0c8c1078325046517661e8855f00a6006c4428080894f129c200421ba70e0dfa0f2c2df03ca086a2ead33b129d174e050802c8b8b0a241488f588ae72ca4590842b164d157e1e888f48ab703ec016416782ce14860b1802c89f7049408144f9a0f22d7227ac373024201ba272c88124fd138e0e4815889c3072c064806e8437086c38690dc89bf055c350835723561fa487d44d581a20952249c249013911ae02e805900dd099e01a91d10e9e1ef43a4871901e6173423588f9241e099a075c0eb00dd11fe18f806e88d714c46264469851a494a231c7a3212e4742223c59f0e164084967444181aa41ea21fc09900dd10ce94a8bbe8833059c037405b85b22a5451f82e3152d0006000805a882f0004869440f800222ba201c00108650fd600088b08137000404d43a980023d921ccc00121910e560008e70870f0004611436b8002332a191c00108fd0c3e0008322852b0004962426980024ed2132c0010bb1088e0009318840b0004102420f8002440a0f9c0011ee106c600091c0835f000484d41ad80021df20d2c00122e90676000871a82b300048c840fb800203ea0a6c00116b104ce0009086822300043204105800242e2060c001209101e6000869a80df00040d8404d80024ed4938404b8076362a013d02112f90086206804919a610da007c00100b60f12001c4f507c900060d680270a62000403c802109ca124c64d926d192e0e4c20687490eaa406c63b9223190236f46424001835a000c2728021000249b40078d931afa01bc6df400f804e012c2728021000249b401b800f072a1d243a987550eee1b940268d871aca472c48081051a36330c5228d02809b003c0138037009603d41ca87530dca043c09887490e32226c2728021000249b402691cb00de346447f82a7054634cc1cc8d0080df009c0258037072a1d243bb901b0eaa) (q (ReplayFast.packedGroup 6 0x9ae11e852b045e0754901809304ae47fc977809d01ce35c46ce85850aea003c2d780d904d60f5458e80e10b8203a40d787170632058c0b4831f02be2a2c41f88c31eba0a247424a8b81b23b6c76a8ec10f9a1d243a5874d0eee1db43dd843b0b1e194426980a7005a01041dd87f1009a120c8fa8ed884d708f4295920304ae47fc977809d01ce35c41868d9d0b0a14442ba800f0b5e0f5458e80e10b8203a40d7871702c605a418f815f04d60c648fb8e1c84d7024c90181d50e921d3438c87bb0b1e19444368e0709a6029c01683bb12f60134158826b1c491c5e0748716950f37846f18de5129700e438fc71f072d229620688a4845f036411780e71296298a523c0e707a9252e11c852b15263cba117c00f01ce08f42958257013a35c46ce85850aea47fc901821d0b5e03641ea8b1d129600c411788c30412011c141806d262a26f43668fa501521eec5438364937b2af457282ef141908be901825723fe36742c2809d1ae208f44a58ed7045e0c640d7804108ea1a6a4a5ce230632238e07481af0e2f1a6c0008474845f08f4295825725de03647718ed70fe24c5407085c101d204c4943822f0611003e361800e870b00c49ad8385011a1aec364876b00da10dc104840d1dd515f60188ebd1e823d1c10480208a3b01ac6f68e3902ca3902253c239118608244de43c185fa0bdc5c841658afa0592110c36506c607b615088e282cb0234206901718ed003e5468a4704ae1c5c9db85af01b2003c0b281ed03c6153486890b116ba44d465a851d0a663334020801b00ba01642df869b04420b040d784a70f024d7c1e082371e823d1c3eec40d0c1f42b48fb43c19e523ec44a58fb6844303641108f831fc2084c14986ca8443095c5ae822085673c6c11b8f7a844333342d780d923ee48dc3a582130eda3e2421b840d24d63e3a0f6c165001e0364110854b0ade147429981ed05663b9c7f09303053a3a62159c54b0ade147452380d905664f0431e42b381b2291c07085bf0b8203a41598d710a960c3c13384f50c1e05dc1e3840726150ace8088041078107b6110854b0ade147406c800f02ca01949a08ad9157607b47738f8305de4c0a0f6c25700ca4d04548854b0ade147406c81ed22f20acc1e341ed969a2a9c76981ed246d0ace020923684430364523800f02ca00c45468257276e335c666935b05660f047e78f351dce0e0c1048a9100da2b3c110821f0d92103435d8ab3201e3f4407681f5012a1004158889911c50f0629883c10c7a082491b463d9d7a08dc76f43c18a62175c133c55918820c2c14182a110023b1472f8f010b9a099c9ac430f8a620c24182863d02620a0c15084991d8a397c2468f0085674d6c018806526822b640368abb0d921b4c807875305663f3c7738f8305c607d2159c5310f9905960078a8d04ae4edc2d780d902ca44ec5ae8e33199a38e48fb874b0eda10dc206926b1c810596523800f00d608dc0738e331c5603842df85c101d200e40b2854b056623643ee84f502ee183c1e383c12616101c6b842b3948e01ac11b8e2b0b7e17040b2854b0ade14cc72a8e1b26822b643128e5082cb14c401c80e901c2335c71c816511b21f7409884f506020c3c942853305651f7646c82b118820c2c72a82830542382c3ee8dd891b30c24182863d02620a84159ce551c1612346ec41659bda15140278e1b26822d3456c8abb05620bbc159406b81ce380a007ca4704ae1c5c06c8239047a039c955800f00d6078c2a690d1216244d465a85330252010400d80590b7e1a6c0b28f1d1e6e236478782c10f0206ba46cc21305264d820b2c06b03c632d45238257226a42c409485af0e2e2a3411c80e7047a4aac007854d16ba006c02c869b0b7e0104868852b01b20e5c98a87f10e96084c098876d0876139c98d8165058206bc792878183c632d40f98a8a82cb4c6c35e406b847208f42d78a47151a039c955800f01b205942a5856f0a6601ac7588f3711860a74733406b8a9603643c08397107e102c3a98eaf20221b4c020806d00d6084c09888d91d59059611c823d0b5e4edc38b8a4704ae2a3407392ab001e036466680e101d2059475888c304122b6455d8a91159e1aac17791bd06f10596295823901b21e0441f8cb51d662a94024840d0fe23ad4098906b012a100418480a70dee05948e7802c907f011c41f4aa584723acc9aa804904264c5241fc2092629003e5468a4704ae4edc2d780d91bea37cc2df85c1072e1d243a587550eda10dc205800f16ba37dc2068aa4801f03a462c93b719ae2b042a5800f078215bc2998e0515ba2364098860f107e37bc2468dce91b30f0418583090542236256eca4922f22d32560cddb1bee31dc552d26b1bf12a562f6858e951b039c12b8a8d1fb2391c54a8041008e44d477a4a958a62391c06c8a9521a242c429982b11fee47dc91b87490426076438c8f9505723dbc9298ea2952b14c4723933d246d2a3652380e704ae1c5c06c8a63047214ac7978a8d16ba2a4e9e08eb6951b08e411e8f231e5e33a429580e714c603a42e085bf01c2095c06c8f3b009248dc10982091e263adc815854d21620b0414a869b03e601e4545c31d151322141b14267891a04dc1334a878ca2163a542c2a125092a0611c8fd894c708e46fd4a5f847237d252ac2391bed291e9db82571b39216600b885892f3) (ReplayFast.packedGroup 6 0x17662c782370c7a15f47d5426b81d2159c93c88d70b8216fc2b4856724f21c5c34d88ab04d604aa2c7cf350afa3af20afcfd9267a4d2477a40f781d217042df8257001e04bc58e83cf022615a42b381d5043a47fc4558717033e057c0a3930b26fa0f2450688ad06124d02046c00f022604bc33e83cf01d217042df80e11ae2095c2b38e331c820e0401c91f70e921c6480d858f0152028405385d900d608dc04691f11c56087c2488611008200741dd80010d7601340b58e4d062a03dc70546118cfa38cc1e4802d1b86236444387d71c35176607485c10b7e03841e785690ace07546ce91ff0a2222ac38b8163063205a418f802d1c56382c1dd828712f601341588bf11c99163e007812f079e044c33e8e3323ee1d2480d8e410b7e35c458e85690ace163c035823723e238ac10f84910306134c98588850cce23bc1e4458f801e04bc1e781131ca219f407485c10b7e2c742b4856703aa47fc4558717033e1f140bc831902d200440a38dd91c56134c52282970bfe271a2bec531278114769ae8f5088eb3d3411b8fbc870b1904751412f81d2095c07080e7199a044c00785af01b2291c01f8b1d025e42c489a8161234a01741c2847500620bc47f88fe71fd61034010843704261dac7ce901b1412488c7a844759c8e38e472088a51ca10e16074816581ce051a097ca47199a21bc00785670ad2039c523803f08ea044c2d780d90a3a163c2be8385041204bc6ba81651b190e167758eef045f103421b8763244504be06c85af001e044c07385670ad2291c01f84750a3a163c2be823726b600c42e085bf00da1b2436687550ede10ec2ec86111f623f8c7f38385045e04bc0d28f6d01e63a7a308c1650e0e3fac240839d15c9176677580211ddd163e089800f01ce159c2b48a47007e11d428e935b006217042df80d91fca4cf477a8f4d1b3e3fc40368237045e1b247de812f0eaa09a44808fee8a3b147472345219c8e38e471987dd1c810a16298923726820824133863c8227044c14283f184ae2d720b0c1d3080a0582142c23d0472044c0f18cb503a6003c2b485670a42095c89d90b1226a006c00e805d050a2c748d285bf0b821a6c1f891f911d2068c455886887e302a40bb8f25213a4872142c1130a42095c89a805900ba007400d8041002242c4158800f0ace44ec11e8239199a078c65a81d30ad216bc06c858f0b7e1704074869b0f0205842ec81af05820b1c43086110c2e0fc422a87f710663c3c7838213050a4d82419c23923ee4c543a481d904261c647818bf11e291fde11c8a5f149237bc6fe91f7050a2abc5f8478183a6036447481a30f0237cc78e8f1f14223c822c7c257226a016402e801b0082159c858913b047a14ac11c81e3196a074c06c8f2f14c63c8c91b82130b7e170434d8f1305821e040d145218226003c0498a47007e038412b80e9215647fc02e815910a9146604f8362845f005c1ce885c825f2c742b485670a361624345884b0c960d8c04f80a90cea1fdc90e4113847a08e4007822f163a19f466683d1007e095c2b485670b5e036428c84751066148409784b910ae005c42f811310cd14864378eaf1e3e2a2c790412f845e19f4666886f001e095c11783d10cfa333458e82390a32159c2b4803f08ea20cc2d780d90a4204bc65a8ce71516338a290cf431e7a2a2c75c412f81d217042df800f045e2c7433e83d1007e15a42b3812f035e22ac4258363013e02a433a8520825f003c12b822f07a219f46668b1d0472146407080e90ace15a401f8475106617042df85af0d1623a42c4851b0ece04bc2c78865807e21561ce80b4825f036400d8023014202440978aa9026228341048eb31d6a0124003483381b23adc4618209073a26f22c7c0a90a41146611e8239001e08bc33e8ccd07a200fc12b85690ace16bc06c851908ea37dc6ed8a8b10de37e2290c887243911d62e085bf04ae075490180931b3a47fc28888ab08ea1a6c99085208a3317042df8a631c4631ac0ea80931b3a47fc288831911561a6c23ac12b08e90fee1fd858e894b048482840718e1204c403843fb812a101c25283fa843f12e442b801710d6087c355885d10aa02a428c883318e221923a6cd71001e2c7407485c10b7e01942b48567152606bc455884b04d60d8c05280a902ee221c34d812b2439163e04a85690ace176447144758e3a25ea135c0e90036009404f829506c611d442581ae845f08f4295823904d608bc12b85af01b21d347588f1d01ce4aac6fa88c30412011c141806d0d9a1dbc3dd84370876102c27389bd01520d94328858f0aea49ac796474d84d608bc00785690ace16bc06c803923ee1d4c3a5874d0e0a1db43dd843708162b7441f8cb515820254574823d047220fc7578cb50b5e47dc3a5876d086e102c3a487190a563acc5528049262a1fc400b81d9026217641848c41035e0ac415e8ebf1d56494c72b4ac1847a08e47578cb50b8216fc29585690ace16bc75a85790b1e19440c18ac095bb08bc06c85af001e47dc3a5876d086e102c3a687bb0ea61c1401c823d047209ac2b48567148e0f3c62c8df30b7e17040c18add012a2ba620384a307f606bc252871695bb08e411e8df318b214ac2d78df90af2163c3288ac186c60d941419357002e22ac549c68b0b1223ec28d4a47948e003a546c0e71bb52a2e63b840d0eb9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc0618f41046e3ec40af869b11960b1438e832f0a31030e6ce91ff0a120c62046ce391fd208641eb8fcf011a099c5678a9115762b5429e82370186091a010c0d9004205140ed81f500e203647f98f53046e3f1c0b082e7845e3fb20fac07100923fcc7d08f530062084c11b806d0d92403c1ed8b4d159e2a4455d8ad50562105420981f5048d076e06c83d703b6216406c80711fbe3d4c01982371f8e1c1c754869b02ee183c1b283631ee60a0c153830d01e63fec3e7901283b70f5c9b28049043e3e8410986cb15b20bbc55d4145804203647238e031ca6051411b8e2b03b64ddc0b08273845e39020edc525042a48ec3dc8705107637620a2ce530a7e00841c183d71c66216429181451c06036411b85211c5602543838dd90d3605dc307822106ca0d8c705840105060a9c18685750df639520a2ce531c36023601c82150dc5008607480e101b2075404991ff004202340a2803f0b1e193c0ac80b500e20b9c7e34145a3fe08741eb826716d60fc432781590e1a0764892408d9b3a14248ff8093043a075406c831916d6099c1eb803f0bb205147d080718a4a087a010d1ff1b3a142404e809303aa03a407080d90a4200fc010858f0c9e056471582e7016900860ea8e1b0bb20512003c00f01ce1adc35986890d021a0c66682570b5e001c0388a55004200fc06c82390a5608f40188f3f1e3e0fec10b8eb303a6057c34d808d07e23c420afc0d902ee49e41b2827305060104365408d83a603a434d85d71195008652a83d70472099c10b8f3e800f16bc0078257199a1a0c34086890d661adc073807101d2038406c81db05ae057c3a68161011a012411c852b043e00c47a28e6b1e9610340108007086e076409886110ed50236531808d1049058601f840524f241ac34d85130e0d023629f851f007e08e4004840502c2129c6ed4009870637e4046857900111d3638b871f847214ac11e821f1e4d1c5e11c823d1be51b3e11c8f4a82bf16bc0078257199a1acc35b80e70d061a2403881db02be0f5c06c93650d9d1c1e0cf88ed013e02942c743f1833e0afc1f846cf809208e411e92ab043e099c7998f2703b20e5c1728749026239ac308c71906160c2462082a105623d549298f0a82bf0f5c5318a5f01b208e411e92ab1c02044c0af84070119076e03880d903b50b8e42b801710d64bc417188528c1f05dc18a83628baf048437b937c83b708e429585d7043e3c6410981da8baf08e49bb8e01042a076e1ed826680e303a4070807103b647fc049821d03aa03a407080d9047a175c307821704ce0f5c01f858f02b20e74470460f9b3a14248ff8faf0c9e0c4c93d8f6b1d3a3ba414488c28baf0b5c6ce8509012608740ea8e371c3e193c93d858f1bc6029c253c20b14190b9e1ce870c83b7367428491ff0126075407480e101b2076c173803f0b1e056494c421f8062087a173c23d013a08741eb84a704ce085c17385d724f6193c7d48a111f69175e7768a111dc90b9e7dd8ef324f6193a0edc23d1b3a14248ff809d0126075407480e101b2076c01f82e70b1e1a6c32781631c463884016840d00821d743d9458f8e3a197c18441db847a027410e83d70b1e099c0ed820b0bae49ec3278e231c421c7c70e45d7950e462a038cd9d0a1247fc049821d03aa036418c926104ce0f5c01f85d9028a01c47658f871c22145e295839580620fea133cacf15222aec56a826715b50c660ff839525e901c66ce850923fe024c0ea80d90a5608f4038803f0bb207fc930851724761ec43aa81450bae00c418c45d7813a175c7098c771bb9175e0ea8e15028b05143eb4517813a0b9c02485d70a2d17660ea92f5072a213a2ebc031009207fc930936105b200847c6451783aa3e4c7dd82130c9e4d8438e82d885cf02740ea8e291c7e39143278a8b0e3a4a6c6f5407187ae175c0388031042e0c62038c23d043a01c417392f5063e09b418984f5138a145c7134071969a07fc707926100e1175e11e809d0b1e129c2eb92f506260e5476e45d7969a07fc768458f9c6238fc4a58e4488371c6492943fb84221b3a1f8c3090396232a1bec2a521010c6628f87b6861f265c57582fb157d0a160b3836284d70e749be4267a2e641c41be421f842e1eda0afcbb716122e1c5de8acd082a104c1058246825f08dc7154113a15a0e5a07bc40522d502366fc840d1bed01c64e282832451003e09783f1001e04bc58e83cf0cfa044c2d780d900e201a4046407188160ecc07b815f086e1dd43b686d30e9647dc7738fdd0412011c03840f79c8e183c719408d825e02341ef8b1d074e03dc25c84ef10ae005c433885f08360cc43b491ba81ef003c09783fb011b04bc33e806901b2044c097867d1ae2023407b82670b1e08dc10f80d9022604bc33e808d1ae203dc13385d9014e028430880d9001e044c097867d0bb20f3c298857d04d601042eb828484d703a4007812f079e044c2b383c9005a370c18788870fae4d52133c0a7014202a406c800f022604bc33e80e90b8216fc07082570ad2159c0ea8d9d23fe1444455871702c60c640b4831f005a01041dd804d12f60ac41338ee71f560824265875e84cf14c48fb857d246e1d247628ef903b22d2a07bc0d9001e044c097867d079e02340748d710ace03dc2ec888b04d600441e491e326fa099c308c74d1fb9099e2be82671da5) (ReplayFast.packedGroup 6 0x218400442e386a228d41a68a4085c30cd41a58a4a85b3027c05283730e3a00b403780fd05a90b4e1848281055109ce4828ac484cf0d941b1825784da22d2123c6ab16a5081600d83c883b70e240ed82eb05e627620edc1db147d049e093890883b70bf417c89a682c3417455e40c386e201ba02dc26f09f5008616c805a801f25fc4d189910056266a003c0210262003c07480e704ae001c5ae85af01b2081427780c3007e076c0b08b6b048e1d7c04f8886848f2dac7158fc71dbe14941334161840a0084098800f01ce095c0038b5d0b5e03640b082190e2e082c28f8246841708f411c8f2683b71acc2e1868d0bf9030e10284ef004204c400780e901c2039c12b800716ba16bc06c93650416027c052865f02b247fc0ed82190e2e030c123c21104cd082e0079365040a008409880e704ae001c5ae85af01b2091c105827316d61d7c7158fc704ce3b7a139c2470416003c9b28205004204c40738257000e2d742d780d902c2086438b82730ff628c2139c75f04ce20fc7d442678a822522105c00f26ca0814010813103e6039c0898257000e2d742d780d90ca21acc08885c31b3a09c418282b10416076e5b581db0c7a15044a4812e8417086438b820b00e61b24366900f0f7633848d74247804208be073814a840b008407480e7040a051a105c2391d75081610581610042003c0738007033e017c6bb85c30d021acc102814a8417008407480e723c507ce34486990b85058601080e901c2039c12b8007012636744be850902bf051c02f812307910086007815f06160a0c18482b10042039c12b800716ba16bc0b081f30416076c31e8c83201e1bf44bb41f396d60a0c7298ded025e14942a08c410542158472a8e0b1bb2106c3d8416182be0c24158802104ae001c5ae85af02c207cc28f820b0432087e10885412032320a10cc239047a3aba105c00f02be0c2c18480210226095c0038b5d26de23040cf805f1aee170c34086b3040b1c1c47680a9111507ce0b0800f02be0c2c141802104ae001c5ae80d9118645620b0c00f02be0c2c18482d70042039c0898257000e2d7438b833126de230408a805f1aee170c34e86810d661adc3838857002e0b848aa881082bf008400780e70226095c0038b5d0b5e036493081f302be1f5c8bc82d300be35dc2e186b70e1205820afd37702be4d520fac52507f507ce0078257000e2d7408981f305c61f5c2eb82d283e7003c0738257000e2d7401085af01b24ddc9a1851f072a4d520edcf53046e3f1a097c12f1c05057e0af8fa082c33fe477e8e5102bf14941ca41459e1a08e47bd4021801e03a407080e70226095c0038b5d0b5e03649018d9d23fe04440a2805f0042193c0ac83090fae49843af8f791d923dec28b8e0c828b051400782571b3a1424070809312fa480c0ea80e901ce044c0038b5d0792057c0b0802106110586007825723fe480c07381d5012605146ce850901c225f400383c902be1a6c18f80e90c9e218c089811116ba03648bc92610fae1d7c7ab8ec91ef6230c706415f825600fc1ee4145801e095c6ce811323fe030435b920302221424070809312fa087407480e7000e2d741e2805f00420c24930826682271a0c68640fb81f6117a035d15b1b6d017628483c880430e1c004c2d31ed20b52003c00f04ae16bc00385c30b3a039c07080e9001200847f48e3925de3d0434c80d90062149410b823707f63ec477581d326c60044020801b00ba07cc470923708123f3a010c00f01ce002400385c304ae4bbc2cd8ccd0b5e0364010816100d6044c03882e71fe5044e1398e4680d7036403580711ea5008600780e70012001c2e1825701d203842ce859b199a16bc06c83d710b2008403892ef26ca044c34c80d91fe63f7c11b8fc7028a15449b18129003611ac0f988c702d208bc8528fec828b01245b5923680434bbc9b2811301b2394c719853f0a4208dc04a906b214a38ac05480a70042231c6f681690409044e06c806b043e3d4a004c00f000e170c12b92ef01d20384073859d0d321a342d7800914aa4e24089855126c604a40088041003611ac0e9851f01b208e411e8031042e3c7c036931502be07cc3668f2b0ca247e43dd85cf1e71044e00780070b86095c97780092712039c52a85af01b2147c11c803107f63aca004c00f01ce001c2e1825725de03a4070859d0b361a6466685af01b205142a893630252006c23581130a3e14fc03881d30d32036438b8a6303e6231c0b490a50011044e2d7800f04ae333400385c30b36039c0a2869901d24d8c235801b0022154409492ef01c2167406c88250d9e1c7c089840924f1044e0e9869901b208e4018871f1e66044c0f9840d118e3d140b490a4828b4bbc06c81450a3e14fc0ed816100e203645318009847200220edc1450a7e036403892ef14be076c010c0390041076e11c8a8c828b4bbc06c86cf22b205140b0823915163d120b0c40520d505169779159104a0364061c239107e3cca046c0390a82008610586e2800f333400782570b5e1a0c34086890d661adc07380070042023471c8fe901d2038406c80310a4a085c1fd8eeb03a60fc434d80c307ae00fc0a28f4102be08dc7d84145a3fe193c0ac875f1f61030e1338acf15222aec56a8237093502360108f8905c638e47f48f89043203a407080d9006214941fd8eeb011a)) (q (ReplayFast.packedGroup 6 0xd1420a811b0e7e273439087d50bd606341a9829f15e2098c8264115941a077c13080d91c2e155408a8995251e26f208aca0d04c20b742aa81150236273473e818d84b2090425c86bd19de0a5c2e28f770bba19ac332881500f2228430a86568237273473e8cef052e17147bb932704f203e434d4115837e096413080c9031a045408d8f9f12aa1bac09684a6823743ac504411582361b9c7cf90eb022a3e6a0c6cb07031a28b41c6c0a915c90b7657f899d15fa2b143538345082a06f439f87d505ba2aac1a98aef22f21bc423343538b2e0a748e242d1960606fc58283530cf1045635686bd1b9642047ce82d10b8a16d408a838c8dcf17bc14e8af50dce0e7457346eb8bde0a2c14e8ab10dd6439a08dc6ad037e1af4503811b1f3e42047ce85c50fa625f208dc5ef05160a74558811b15e9281e5038b0693a7274c5834a0d941a29060358554941b28d40ed8a0c946b28fc5508487131928365068a19899636da508cda7160528368758a11141a2c0c583858d1f460a747404a0d890e267c4d185ef1419284657e88bb160228362c68fa28caf096412084b904c21af47ce82391e2e4304113865706be3e440548efe94133e748ad8582940f16347ce4a01812627fe126931093b33c4c11c8f9493a716348ea49bd873a3e0238ac2130e29269e5a3858d1691195e424865c8aab076c32b8555134d195e0ec865703b626f23ced0c700ce121c4af464f9c3204dc73f45558c9e2a64327936b15b2264c56a86a9037e15549c78ad10f3a0b744e9464f83b60fcc4de91c90c9e116423c92610ae24edc66b90f70a6617042df86630a31274e9518aa6939b415c7cf493f800e24fa31dc58d235219ec1bd455595b22a642f5863b157511e681e900708ee11e42aa929a938f090412c483992da08e411e82091d5a20e4764496d92da20e49bb49c59f3a08e411e8f1710723dda4dec6bd07ae43442fb49a7a6d63e7c9b58e7d053a2a624becaad0b1a2ac24b6ce0d047a386a4aacf7705323e7a4a5c63d04fd160e9468ae281370dd407d845f0cfe00b42c1809a86ab127422f4347868e2e4c1aa8a568f271e4c47fc37504b323fc12c494985123d72490c0e70101242e5a89020869319fc07e434786920d1c53845fd869e17f2014c0291de9242614c9334920b09b4455868b10c2089c98286728f27039c3b5879323651ec63d88ed690ab139c42a46898d121cea47fc00704b523d651e8b43163221cc5a4431585760c5403748ef8b164082471cb4f265100261368c7b00112366003913704b1235e4e9848113b112560ab849491a70ed4467c3ed0a35232e21688a291931dac05848c782fa05dc03748b59cde2d723f5c69111d118f607c863c8b0711cc1e9438f94a21faa13dca97071e2a8207ec45f196212748e940c3a64e177407e80f9018609ea1ffc3ff0aff15fc2c1486390c641cc4b6842d17e922b65978b3708562cd223fcaa1153a10ac55141db83b611fc45682fb25e522b674d8ac891530d5c1a58b1e88a3114422f463f8c7e2b82452c91d13ea10c44f941a983521462450c373119122665ae83d2912f48c422f488f86b61ae241fc88f133e20fc563488f9506286243bd2d70cfd215642a8a0690d3185430b886107da0f22433c2af11ea0aaa431c96b17e610bc604485f8d1a09c4476485da5f62ef2363c50b0d8d0ce619c8ab690af0d3c5b248558856228a3dac4590f69214e4248426909f29ec539842b14f120fe17d8b02865f0cbc579483d94f6157453e432b84da0cac3458008906f218434c483388be12ac22a482598222e744398c0490330ee48d2428790320a5c1438e7490333d841448e908203117c156810111321152408c34b17951fee2a9902289c3027c27044f98aae13e2231c03708c51eb627788768c8f14443d642758c8e09d230fc5dd0c3d141e151889683cf141c0f347f9800e2012082c1e302091fde1a5905a8fc712149d2463b838a18ea3eec21125151f3e97888368f8b40845ae47b98f7210b45fb848713d91ee648e848712dd1ede4a888a117351ece49a8ae08f631504447479382fe05e4207478185fa25523bad04d03f6179a3b7c29705323a0a3b5c01320b11da66ac906104cd166e00388050b351d8e155920b08bd0fd604b83f48ebb117c25b84548e9b24848f5471fa4523f52371c013119d1b3637186cc85a30b440e982cc8e0f23fc2b746fb85f20bdc50046e393fe0bdc17e8bac8d9b2b1457f82fb1339128626984a108bd1a66978884e8d13300c8dc8b7a8c9f234c99588188c872b848b78abc8c7b03f4037461395aa1e4c55d427584ea0ca2308ca1f15b60d3c55d45fd836e0dea2ecd2df0fe50dee352837a8baf14442c2897b00f1173e095847a866f0cdc5bc459b8fe6242a2a8d2bb139914fe0df89ce8a4328dc589834f1659147e30b91a28a33184c03c45179dae082471144fb8ad2146a271c09f014a00b2253c36509c60d82175c2eb05f228fa24dc64312e111ae6f48217107910de21b8215042638a221bcf79042e383220dcdd30412396a20ac6ab06f1104e34588ee880300fc20487c487f71f8c1b243f3996a081c65a820918b90fc609392d5005a0fcc28d43d79f36085c70b428590a20a12082ccb502090f160bb869a878322a46a7439592f619140d7432f8782273417c89e886330cac11287f885cf) (ReplayFast.packedGroup 6 0xbc421b82a904da09bc1a9825b234a0184271826084b7041c8e483dd04de0e8412d4353a19a12041a983c588b211e21a9c98706ae282a178c1770432041c0ef843923920bc41ee42198fae04ea0efc21903bd04be38b812e843308640bb926100d50b1603c84030c31086609d88ff020e1f5c130825904a20aac16382c504da0f145444177820e01ac09d8177043214cc86788f326820834621846d0fad0866299856b0a92433c15282cf0fad083610c820d0e2d05de0bb86c70ae204ec08387d722f21d841a982f10eb90d4e8bc886705e20d4a0bbc107027605dc157425b8fae098412c81f9058a03a43494177820e432c47987970556143c0be817704b61f5c127814c8a1f041c47f82ab0fae0b1c442886685bb42ac1249240827701ac09d82dd09bf10dc11e820088ff1d6c2b842dd85ba14cc2b8856b0a9611741ea42dd8276077e15781068277077c09d806b020e0b7422e820107ba279c2c685ff13d50b7603581df02760b7493086f108fe080216ec1df020e0aac03592610de20b748e4845708f10b7601f839d24f209641308251049e03a41ed814d200d077e08381df11e6310c16e818483bf137c0ef8533068b4ba425341df80d6137c2b881df022a23fc08382ab04b2098425385ab04e20f54943860f10aa0d1422f44dfa196041c867853305561b1c2b881df09be041c0c183d510ce401a26fc8ff020e0d6c12c8261049e03a431e8281058e2212253c25904c2038412a41df8276045403585350ae24ba486781df250e0e7463e8c8c88ff0f744f489e70aba4d0a1f9c8b507b50e26104821886934a5c5ce42d18342095209dc06b05a204ea1a2c4730d350b460838135047a08e43e590a111e60d1416882dd8a661a1c2b5429f8c7a0a020efc3a1073a1b820d6c09301690456366811500d6498410081ad142628542ae82390de23c620d6c06b022a04ee100926104721bc48504139827604e40ef4115822a14cc0d685710ad6152c16e83d4835b04542ff8106822b01ac1a48a13142a0a7c50b858d022a18941098e54822b0d24509829f142e163416e86c7020e06b43a7878b0916118408a89f286a7117c15584b524610d2636688f3020e0d1609a82d10472061485042dd8ae201ac29a90cf26820e7484242d1826a08e462190a0853f041c157829f020e0d6c2b886c711e623fc1ea854b05a20b748bc876285bb11e423890cb11090b4647f810705a2098412c82710192310c12a42d196ba42bc83c902104c2025407480fb06910a7e2b883a1073a14d42b58549219e4ba41e588e704c20964064921d04aa024c33a42019f42085c70d41df842a375a0dcc58d17cd06b670d8fa3255e3e0a0b7c7c5215d045633f898b055501ae08a806b26d504560d6811503be28644d0862514221c249b589a3037205bc6db41b991ce23cc29988190fad05be1ce858d0d5a395426684b31fc225fc4cd81b922320d5c3a3816e83bf286408a81ad14224dac0838283134616346db839d24523e0a08ac1ad1422121c0ef813b0272286408a8b0683bf06b42438a111432274a0d6c99d1b6e132c57e8b010b1a04d609a91d4822b16346ec410783b606b470b8115020e08042aa410783b60a7c0d68107022a001c2aa85f703be245c4d98f9d1f2208e42168f17135a447464c429f835a041c08a898d03b6077e2e085bf1f3a08f40ef8f76835b076c0d642999f26085c70a41ad835a041c08a855504c60a6414f81d913550a7e131829f05a210b40ec850f04f226b2168d2871f2a0e7411c83d509123c4a14fc00703b2245a14cc1d91365098e0038709122a267413c86a9132e10b405e8f95047a2f2c4c841ad820e28fc0ec89a0820f076c2aa8115020e06b470b820187ba0f6c7cd8217007e08041ce8a9a8403044c7ce823d04723ddc78b8489012639f434c890f0b8906b60ed8263020e04542aa83db11fa0fcc930847916ba401c1008489049e11cc238904d21421fd411b81ad086e231c1b24263820e29020c6c2991ee9041e0ed818d19de156408a80071c2e17042df8f9d138a08f403c8f770c0a077c0838a3f00ce1ccc49e41078b7e17042ac81070e662a5a0efce7d19de0a742e28f9f034a19bc87b41079cfa33bc51f829d0b8a041c7cf81a5145a133c87b418d83b604542aa8569000e201447e818d07e6077c24381d9128a019c2e085bf166a25b41ce80790a320f54238845f0996372a0efc18d03b228fa0c6c115031a001c47e8555146a077c2438ae1099622ec1314279800e201488e859f0766109c09383d5019e0e840164263800e15a42ac8805073a0f5413183730c2e23c482692d3077209fc32581ae84c72c0434f800712722aac8eb87db0e8a16ec56241df92762bfc2168aeb1b6e0ecc8a2418d9c2a04dc73d411583b6045208dc2131c9d045608d818d0aaa04548ad89aa822b0454131811b031a045428781df099626aa0efc9b521d6196c4db8fa3268214bc23c90cf087a112c29a89b11f06137c4838e80831b046c51f8115071206345a384870d7a077c1eb418d823628fc08a855d071206343278f9a831b04541c4818d04c71af40efd0cf0bed063608a811b147e121c0c684cb1669063651f84870712269c8ea411b83b204560ed855504b2045451f8aa1131a2a5c27287e308fe4e8454f4115941a098416e81151606267c56382d10d52))) (q (q (ReplayFast.packedGroup 6 0x1c89080e109821a14950818306c60d4c1eb83d486a710241a943d78a9615ac2998867030a36121e2c01705e312fc93a40af8296005c261801705e21304057800706464df426f875f0b063dea057c017098602ba1c4c63d04f902be1788017000e15c4890868506460d4c1ea80af0a96076c2b58533055d0d4e01f8063016a032604984a6815f005c47f82f10646001c2b891210d6a1a14479855907aa152c2b58b0f0a66005c12c80c9039e4c2c00384ab20ca10944ad801709560d9c157845f087a11cc037829502d602bc1598135028a0d4432d40af863e3d6c51c8825162a2cec59992ff015d0c8e25f801685e3005c26182f085e71adc89b42f1802e0b2e25f80b2858f238c2534279824646949dd820284d707e412c422392662b3c2168ad4802f052c00b420d85d62e441798b1282ef08a412a415d8c1a09620a6c42701a644d208dc0a70ba5041e0d8851a80c714d48674017829a005c6778107023609ac07080e902ba00fc03181d304b21f5c197825103f607e41ed87a3215e197463e879523f1018e0838017029a046c135815d007e038467782590fae09048bc876109724df405084050dee1a6401690210d061a2c031839d044505761ee832e8237046c1418e171f363e742338977034a1bfc76786bf0a8232247c8414d82ba053429a92e9219e239c4798017020e00fc10684a7012620dc3eb414d82ba15c4479801719de041c141826b01b2038407483d50a9615ac2998177055209e48038b5d21960aac163814d110a183a13cc2791ca23bf44008fdc84f308e475c88c31bfd09ae0ae8260843316ac13c420d91e615646778f9d138a119c587823d188606c44478f7682370f5c10a811a82bb08340ae81a5002e0cbc233420d843205740838259049e06940038805002e33bc23382a90fae4cc40fc83dd007e49f43d1806f041a1c7210cc15d04b2093c2d081a5000e201400b8cef0b8215a42b384670fae1b3410c82a9266209ac01f867d24fa110403782cb0e3a06bc455884b06c6028c49a82d39fe208e47a442a98a3a08f411c8f2484d7086400b810702ba069414192290c5908660ae8017034a119c38a8a0282bb16bc00b815d04320964120826b000e20142e093b719ae14d428d854906460cbc4e2427981aa0952135c32f1c2e3b3c7cd85250fb9098e48a893b05f624c210cc15d002e041c141832f0bee48a47c0415d820e0a0c00b815d04d60f7400b81070506057400385bf043219f4402803f04b21f5c3b080d104aa024c016871d00c5096e1ce80b28433159c2b485bf0b82041c141801702ba001c4028cef07aa09643eb9179120a41e412a8b5120420f240f8817f02f200020aece170bee00c40038f9d04724d5c78b870301261d441cb88071f01045622f847116c5005e00b811502ba4724384926107ba001c403820d80360f6c6bb83fc82bb005c08a815d041a11e401f88ff000e201408382190ee207e43d1933108b60aba10cc107002e001c22d82af0556482c1ac84090165083601f8007020e49849b5839f073a201c934808f041a49d4157420d800e20142fc87f304aa09620aec10702ba11e447f8115002e08343b88617025a093c10c82af0a72231c3ba811110cd08660838439259204542ff83dd26d6259c21b420d820e05740d28479022a005c003900707b24dac22c82af112a09643eb901f026a0a644ef89e5085a246a0aec11524c20f749b5413ba67e2ef208ac1150a66005c00388050b8223fc2df8265027647242b3851b020e057410683e1100a01848578b5d01aa40842bf8869058e0b2c05988c70551083680393b107aa006c40341a5849209620aec1150a66005c00388050b8223fc2df8265027647242b3851b0e12041c9439341034a1f5c0ae820d054a0b340d3867304b1057600388452182057412c41a582761c2400b9341022a14cc00388050b8223fc2df82652392159c08381a504324ddc1c482a5059e22544744219a392024c860880707aa487426681f10792077e8108258834b4d042e085bf04ca25ec41c81ae8277005c08a8533000e201409d93b70ade1d9c2a5845908ed04ee08a813b25461f5a09dc115078a096408a8533002e001c40285c111fe16fc13285670a3609e408385ff22f2077c09d8135034904ee9bb928702761ee44f9806712d5077e003822703be13340c18c5305a5077e0418363002a0b4a0d2c263134104d609a8239214104ee9a084071072162208ac13b022a47249db87d7207a4c6c12d917882bb408446586cc8277005c2df85c111fe001c083813b022a47240d2815d00f2077c10c9179234a40f412dcd5f10e1086615782ab062e1d8a0efd36b0a6a434441c934082bb472440287670c2e14d40ae41a5a6ee05de0c28c4282bb47249b581070f3a0abc22f8763087a112c0c1835b13c6260c4f588732401045609d80170b7e170447f8007100a0454083413b802e16fc2e088ff000e041c28893b70276030403c81110b0a057415787630306219a0aec39d100e02cc629815d011e0abc155825926620534140413ba76e144428085090b7e170400381070d1604ec2cd8093100e0f542448941276e024c4038511020e175c3b0867f243904ee1578139800e225208ac5690ace146c0d282aa80d70d3419a89ca802f086408381df0bfe05dc03580170276045447f92610272) (ReplayFast.packedGroup 6 0x6041508363045601d403b82850106226a115c4cb06c60dc42b4856708be201489f909d07aa226c18d81f1080e024c013895b08e206ba0c0c00f060202dc08085690ace20140c08db904560f3c03a807723460fc40168093082508ae007830108be04042b48567100a06042c0909d03360f5423882ad241645b419081ae83a317042bf4181816e156c156410187ba07cc12c846700ee168439991b2816f003c22f830125a2201405b82a101ae15a40808db908960f64269884b11fe09640d7847107aa119c3a34101801e117c05b80d70ad2159c18092d1100a040403a807703021acc12c83750b42221447d897a8303114438d845306c608ac28d4101801e117c05b80d70ad2159c18092d1100a066c1ea81010d66212c2df826882032014228839509a5035e968811307ba07cc12c8143028201dc2d0888506a502de007845f25a2201403585670ad2035c22584d30d6602da06bc00f08be01ac18092d1100a06040a1814100ea01dc15684190c8e4834390810106a6035a0c0c00f08be0c040cd83d5055a262c2ec849f035d01ae968939307ba07cc12c89710941003e30985690f260f5400784cd0986133c0c092750f260f541dd830926fe04b41b982ad057209b431c844d049604bc154806b0bde1b5c10487b280d70d04035806705a21d849b94181896e117c1848373100a48c4156835902f60604000895b1aee074420f82b38b8201320e8c16f0b9e408419d400f8c261e4c1ea83090ad2159c402800f054202cc265836303a24b4c1e083b90c96089c15941d1801e02cc15086130f260f541848569100a43940f884070cfe256c0b785cf0a22111a007c61306120dcc3c983d50ad2159c141845f26d20ab44c582bd057609b42f38111016612fc2ad84b303a24dfc1dd829502d601bc1d48973049604bc36b82a90412003c91485d48c27184c1ee47638c92070c4ea4761866a0d3455c475d84723c7236dc50903f6477411986da8e8f01d403b87468943050c0a0807706a71284229835284772dac409823b1461173e3f582d5034e04a43c6895a889f008c22785ce85c722a417141c38386227a1bdc34d06f51d6e1a6916282072014016810301591d464978a9d085a2a823a3c02d0e67008c1fa84d48e4728ec51e842d12491c8622f84b50c8e262c22a426984d20b1238dc22109a51c560a180690c591bfe1cc83088bc7004400e867283530a4c2f181a88df701d444346eb92d612044b446e78382477c06d46bd92b60f5235acdd3042e3a422f4c42d09022fba14cc29904260854722410390a2040a2c0c29325c508d62f4823482ef1a949d340cd819a05da129c58104a51a7e402800711bd1a56402800711a11a4e1b887ee8d0f074c3ca42d983920b62209c6910825175e2c085d686330c641964679842e1c6a33ac5ab07de19ce1db85da8cb727fc03c441988be262c906920b019e10640164657896a115221fc43f00f1193e477821884a7094c967462d828201dc362428f851e1dbc391450f80ee01d401642938d06143a0c6c18d05263e5a13dc1db146a09ea0c6c18d1f2d189e3ad83dc8c33070c493428f85220a3c1498e948b5b16b423b4615a0f242bc12a45ef9d163ee4711813708da17ba309c473061117be7118fbf0bde3b5a308cb3509022cc22fdc0550c4d17de7dc8fbb0c423efa069d02116ba034a2fac8490e1517be29784988ab7262c43b4337866e0c1207fc0ff0059035e40283f501ae156a2f1c5e308ed178615e831700f1176e067842687df00b406783ee8bb3154c2f04235900a08d400c45d59d0a04dc70e45d38dca04322e2c767234516ee2f7881a86874084431433790c21472069c4230842034c9b1430d91660cdc42b830d068622ca2cbcb8f17d60d3c536456197d62f9c2158bce8abb24cc56b843115a9033e067887c8aab39241048ef68a8340045df452197fa2f545fd451d91220c12237cee3041238ba19cc78508dd0cde19b8b9285a32c0419c8ac484eb13bc13a8327102a0b4228cc27d023a051a287c68b0d221a5428c44df8c1a401c10c447386021e4a236c9090bb5119e87f900707a50b2e37d8ba505fa0b2a226c17f02f20ea221fc585064224dc1b542e185c24d4452c443994d610b453342f1808e150417844378c22184a201c1c3236902de05b867087ef218489e4097812e10fa167c2391cd108161fb820484c70b3c13143fd93ee26944e789850d5602ec40843e1979e25942168be687b3001c40285d8868f0d1c29043d7a406281462143c58baa2e321a9c0d100dd0d063f4834d12ae0cd44a642b3880e166a0a2c2b3047a0512191c52924aa0e5a035c06b13b60d044e042f1a1661582177c5f50bf6146a08ac45f08e60452167c2cf05ee1e02167c91905f2248a165c6fb13a10836226845e8403083455d8a9905de2b620c2c3ed0e1504d600384c3059502be56b858d15b5005e0a580af002e096417882f304c2060c191930b09820d8c95091210d0a03841a98135206247a427f8867030a080c12a4135802e0964179826122421a0c26080af059e0cbc2338135086608044c942cf84c2036412c82410de20c4c16792610fae160c6324353802e09641a982f304c10d4e00b82592242038426083dd07b61a149508183007e117420480b50126219c6c242f1802e0d4c2b8800705e10d4e00b8259078a)) (q (ReplayFast.packedGroup 6 0x96229fc39d001d14b637987db257114760db8d4c8a33418c07380ea8a171e4c0a1902c845308a48e844f98cfa003a176cb51013a0bb444044f58b160bb45a84211808e084491b44e1847a1d72167c2cf1d451296204927488ab0ae430f438781261b820ffc7010f7a1c0c01a829d0b961dfc6794025804a07fa1b9c1bd06e5026e3fc8386803f007c22a405980b232b2035c06b09ce026a066c5a5019912860e284e71302013430c449f8b422412238c1c911d51156008867288a714a481987f088a32c9c5908573085a24fa08fc11f1fed113e01880351ba9113622686a90d562e32226cbe50d622e42225c5250a623f5a223c4470d5e1a946084447973a1a845d041d183a223ca211ca25245204c4141830a875f006400b4003a0361d54024840d00060eba149c44f0d161a442c48292883f1fac8a5425584c209642d08254883b092c12c42538842094c211441981ce005a1f8c0e707b90f662da808c85fb0a3c51f429f8406142c14f42f787b20bdc17e8b6e87b3272417c89c083ff146c40a80cc820b1a2c341810503fd0f5e0d386c5007644fa1e0c07d0f6e0be43d943bb809a0c2a1dcc04d0df10ea616b8016874b11cc85d41038a960f2c2b640ff879e00ec9ca406f80aa074c01d8cc501ce05040a180eb020603fc03740eb8dbe1daa071c0e301d50e7e2029030841f00ec93e86e301ca083a1cac6830a390e3e18592bf0611041e334866304ca041a1c4c6ab0c550e1e1ce859f07660f4c21092d50ad2159c46743718192188a1abc35706e1003e003800e86eb0134130437385ee0dfa1b8c3b3083a2234213435787661a143488e6086a7019400b435197c6283c5c743418d7a0f7218dc31b00f10cfe8d6865a867701343c943378b2a44c219ac335173606f44f94335838a14fa199c081002d0cb6146925e864b0ef42c041ff858207fa190d2b314dd031e1c780c7149d0c6e2c2823085c73a8414e8ff485a30d2c98b40c587760312163ced5260638720cdc19b176a0d5c53042b394de2e445ef802b17d90a065c78a6d17ba00ac5f542518576026403740c78856031c526833514b5031e19f834b16d10316095932080bb031c065805d0189083650f8155156507ce9678db3070d072e48584de8347068c19283d682bf14c4841411f84723d3a07ec2511161026604c831f1a3e252a026c0e7023e039c25280e7009a005a064c35105c5013607081cb0192083447f83dd000e0f542a5906901f6013427791e3028e057c0f98259169e408463e80fc841b03240e591e3028e013427781f3000e0c141418571041a10cc38691248477262485a870c83e70284053865e809b039c026801680d31b6434f404d81c2039c11d80930122008c06481cb23c601a40f982a71332013422f41f38476024406481cb012607cc1fd4269964e2c4c5a28a36847703240e591e300d2051c84e811d060a0a9c22f8999009a075444380a701fa08ec0e581d5110e029c00386f1004e09a41ee83d50a96057a134c0070ae210cc5b58acc84770d6c486865710e908be43383648457001c2b842298a5a413a106c5ff0e420ab20f9c1470242191c28c41c39f5638ac3c18ede809b23b442f866d096a0132064c0c9045d066e1a6834b151d032607380c8830323fc0374165938e12e2064c0c9023f072c0a387ad09c2096208ac8ff118d035e47f88e08193039c01f80d70a6a032206bc11508ba072c073909d227e13d40a384ef007e221c04980d7023e478c0f981cb09de00fc44380930142051c89f909d09ea066c1d284ff0a0635641c48a3304762a6206bc1cb09de00fc44380930142051c89f909d23c60ab408f81cb09ea035c0f9903081af047400384ff0a06356414080d70659045600381150386072c0738147213a060401f885f041a02840b2865e841b001c81884ff1ab2129a0c0c1cb03aa00fc0c041c381ce0e7c1d081c30193072c00388e7219e4ba406488868387072c0a3811f227e427427a91e3038607ce00383db200e0b1a0e1c3a1039607540c0c093110d05ee3678ff2822b072c08a416583a6129a08ac3050242059206bc68d094d026e32481c280d719243b181bb12a5003e007880508be01ac35984cb096a0604267867106160c141b981f306be096406b85a1035e23ec450861708aa089c40b406b801e0c2c22f8805060a0dcc090806b26fe185c8d281f304b2026c1b2903b118e01dc9dc409b900a435c2c0820d0fe60eec22f844b25a204c421e800f05ae08ac08a809b0b8206bc45585850fea0ccc51988d5147e23d40bd918f0e4610b458b82471621026e86b8581041a36e422f939307ba01dc0a193b9005a026c114859a82f724f44a3894310e62492035c00f06160c14090837308be20140f9825900d60d941b0817b096e231c918824b049e34f419b406b801e0c2c182812106e6117c1158269131648c42ad9041057a06bc0354269801e09642d0830506e6201413485c111f6439433f80b284d30c141b9830b08be044c1ee83d300d6147403b8143215e13e407d8674845740ec2668714816f02dc50d41f38ad214e20afc15f07a9060642593928203411415e82ec816f184451f400f801e02dc26684b702021c540e3845f227e42740cd83d5031600046bb82b28203003c05b81c7099a0f740f9862c816f003c1808805016e132c08085670ad2) (ReplayFast.packedGroup 6 0x29fc2c98c4e885f01344c2800714f629f43e38745261229621bdc04d13090b7e16f8985009a24ac0e083738b1a1d6a16fc1bd05f616341bd40bd86ae29cc16f8a7b000e4b44495898514b202f43528a7d05f6288403386e685bf296406f89850b1a06f41a684ab22c229da093c37314b1037e52c804d12560b7c03281271442290c9bf8a7301be0be453e42df94fa296446686ab009a24ac0e0837f0e861e842178a790872423c53d4127809a24ac402806500ee288416f80df14e6466c1d98691024e176a21cd2d114f2052c89f82d714b21f94026892b024610b48948a72885f4b441ba40df817a10bc06f8a7c885f102c06c842f085a0ffe9688a788757065445e43078c4200d414e864122e21c0427b87bd0e5109a6592826902ae28da177c4b707fd0b261508840854b44fc3c64251800e20141f741a98a2206a20ebc0932365038e1518251018503062ee82a503ae498c94280c1009a0c1c07141d783ae177415283ab05920af494280c101c7038c00b41d784b2075c423427d8abe005a060c261088a19ac0eb827d075603042ce82ee875f10e4494427d899e1994335844503e2439408985dd054a09f418981d70a6616fc0d78471075e1faa222c5dd054a133c872827e845b092c1164443803a0c4220dc0e10835062600388050fe500be88088d709060622002c005005d100e00286f4832700140c943e9800a1eba1f1c0050f550eae335866500f10e4e87f8912831f16f443c8b93129e487c201879b031e464a14dcbe712be29ac8338b8c832331f4831407f869a0f1203dc53304ca146a002c7ff000a20b403f83ab026e01ea002c00500ae00ec1d58cbd00f50016002880280f7136c26b924923ed001600284dd09b620d43ff88290a52064401d80e707260a6c3a481310eaa0eb4020807a8323001441a882d0a5215cc3aa874925b201fa002c19107c600141d5c83508ba0642002c4dd09b2136c1d58445088600141f443ab89ba136c3bc90150eae1d3c1d583ad09e233921f4c00b09e648cc1d643e388b6208a14dc4dd09b6135c24587870f161d543a78576832320a44058191106a00fc20483e3104637143bd87770eca1f2403f829b10420e1c0c1882b07d247e441343e38322115c41a4191901620a429384d9032219dc01c857b10460e6c3a4901b07c608f44138821080e12740c18a7720b6156a2bdc0391ac115de67283ac83ff14bc0ff457389ba136c9e445638586005a2adc4dd172a135c5cd84db172e0d5c5c3453d80ee1a3a29dd13f084d128e34684a30e1514b6008801b0df514765db8b871786256405e86a5069a2f2a28cc12320c113860e480a5055a108c01644bd8d5614ec28e4499a722081c10a8ef2885f24ac539842f14f5123647f86dc853f23fc14f41d191fe0742075c8ff01d50f5e47f83d6820f23fc08340e391fe038a037c8ff00dd0cfe47f833e84a323fc128431591fe0c520f9c8ff03e5026647f809881fb23fc07e447191fe178221fc8ff087d118e47f8638858b23fc162445391fe252a1ffc8ff07fd03ee47f80fa884723fc31e441b91fe11c220bc8ff0bad103e47f88ae87eb23fc343436d91fe1a6a000c8ff00010dae47f8416865b23fc207431b91fe0fd2188c8ff06d50a5647f829484cb23fc13241b191fe06c20d7c8ff035d067647f819c826723fc099411191fe044203cc8ff00f10bb6218911a856f2174003930084a723fc0759336848704dc2294229837e06cc53c42118cbe083a0dac1b5036e273c0268950812f23fc04b8978841f23fc0e386c083eb0484830414d91fe083a082c03d0979040e46985f4813b183404e825281ff167c306814c81bb10149e140bb881249a2031c0612155015605d8e9300aa3a1403182391cca00fc93440bb80aa102474240559d2602ec6e980dd00aa08e464c8e6481bb396c06e8e871d2647dc3a487550f22102c7458c771d1203fc81482391cc903fe06e8e871cb647dc3a487551d1631dc7448545009e0ec423083910206156c07f410381ba3a1c72d91f70e921d54747890108b23a3207fce9304720bb473240dd9d16396c74980dd07b23a4206ec0bb1ba6018c07f40bb80660194749852902063a4435a82391cca48243a487530e961d5480786d30d7e3a3c1148e870912396c046821118a228942da80bb212606ec8ab80dc8207040c0318260820700cc0328e930b7e170400b83970ea61b4c11c8e6500e2396c20d842280e323fc85582490036041418d406d8a6a040a031ce8b056e039c03183dd01b2039c6e980631d0a15f472d854d01ce0134003801720d21df2031c2b701ce374c01880d900e20f2c743804900c6396c20d854500da1b243aa8cab18ee0c42031c06300e3039c6e9803101b23a4c74885b503ea01c472d8e870472090a031c00700c50c46205886f1d110ade07380071d2608ac74885b50d6a2b5a121c4891cc908de47f8518845347f491684850ac505562958498822f08f411b8e6c817f13849af4087800e01344cf402f8a4e1734017822920864d6432a86530e921d4c3a586e5010d00de01b8228810f118c24681b30e320cb40aa84690b9a03cc01b83810fda02fc188857b0f4e021c296853d0ff9021e02180870d7502fe305836d022e03cc01b83810e621cd439787270faa064c3d782b7257202fc29e85b10aee090c2cc456d8396)))) (q (q (q (ReplayFast.packedGroup 6 0x6660cc83d6820f14cc08341e58b521b6a0a6c0e7029902660ca8098838b09b4166418786ca0d8c18b82aa82ef0fac06940b9a426005a04dc09b030e2bfa04dcac915ca026c05c8b07145a00ac2598af88173132c572409b95ca026c2688b0681370794581800712760bb42168aeb15b22b9456481c509ce05dc3a180b901361e84384842885db2b2426787c3160d07962d7838d04c102e656c886b101a071c418814900ca01dc03a82d7041e2b2405c86b10dcd061e25f8ae481bf032c07383b3225647e41ea40d581be27d40f289f907fe27cc4e7833501aa019c8a69131069e247439e8741222e1efc3e08c8d13ba039c2c6881f06e62cac4ca8017138618d433d89f1187605a42ac83dd07b64c741db83b516d6096424982030742088418c40d583ca27e406f89f50b1a0ffc4f980d5043a273c17682452375035606f89f503ca27e42c683ff066a273c06f89f501aa27b4649859305da448a06ac3ff066a273c4f981e513f2037c4fa80d5134a0d340c3817713861cf43df8b2b13e2060c90240d581aa16ac10c830f0392029404f80610f110c3e06f826085db07941a689f883cb277426080df13ea273c4f981e5123a229426783fd00ce0d2c176830f274248720f2c9f301be27d44e786af03ca019c91087430f4210bc90e84031926449a217c1e500ce27cc4e784218696430a201c0e71a8a4e841d986910b4616b422b83d483cb100c2ff81e48807273c26489f7103a07941ae82710806032c2f1809f09c1100e4f980df13ea27b4330899483cb26ac0ec899481bf4df41ff89f3139e283c1ff89f3139e43743a187a113ba1ac406f8007123a070490e84eb0a1a1ee206fc3ff139e27cc003891d26fa277406f89ed085a1f9206fc9cf13e64df450789f713e626542ac89cf243a037c9d083091376269400b806503c90ffe4e789f70d5612ac4f884c3068a019a0e6c30b060a073487943b98dd625ba1cfc023012613521c3c475047a463a188c52f0a563fda17ec0a30d1d0bbe2b384fa853f14543c6428d86220aaa11bc5bf00f508d65f38a0f172504ce30281130ab212f2072c54121de4c0200dc01b00220394073927d0265077e2048386800b0a34002415da6d60aa2082c45d06760574082855f046a17ec11b81df08120ada11bc05508da17dc1dc41fd857207f211ac39d046e05720efc50b0d6e12ea0aec55f08ba0a7a082c105079a0572082c2fd020a169c1d185350d0a1a4401e829f1952039c075825305de1a5a082c1df240e140408284210f12419425b823483bf10140ef42fd8a6e0e7c34b8d0a853f0abc17e41fd80ea050c0fe824f091a059c14f43f59f7608547ba42fd8c460bf21dcc7b11f750dee0a584ef00761a3a1b8c39d08cd059e03a807702cd0dbe3898be886d712842de8a5c86a7193c12484de865b0e7411141d386a6385c7ce80e7100a00ec11c8f170126075c11e81d31eed067e1b580071ab640ac0cb819f065a005a1b5d02b06af12ec00b434582ae1fda187c9cf13ea247461989ec836342540d8406d800e01b217dc0e706590bde4b1896512be253c1b7892885bf027c38e81148597167c9cc426ba4d2095212dc28f055e0dc451f40d78d86035c12d80e101d20f441e5826b09de0ab415783b90846138c8e7827f809a0c22135c18301ad06b612c82410972163a06bc6c3073a00fc12d80e901ae06b400383d10a6a005c815834484b71b0c1ce803f24d203441e888071172005c04782ad22fe0952068c6c304b609ac40286c307a200fc12c80d1022a09842b3801724f6163c049825484d71b0c011880681bb00fc06e4263800e15aa114c63f02c103de07b85350cfa08a2116d0e501061352114cbd3084108468fd8703001623120ddc1bb1cc6024c0ea8e81047a39e41a98dd10076039c91381d381ca49f4099836b123e08420ddc2391d0102561898c430126243c288822d04fe4a142298015024a0db444e40618aae01841fa405d880a00fc04a80610aae074c8fc80b1083603a402e83f480d7001c40285f90c021fca017c2d7037608a42e081db0fae45e4003826305062014261806b0d9a096419980170ace01941e7855f093e1834135802f0e12228c46586b105ee263c88f8d2484d71b3413582cb085a081c778426b8d9a1c7c216830e8453001c2b4833283771f5c12c81f900960ea209fc179014a027c38e836c824f004400d826b0d31037e4f7937f027502f68c9840280cf29f406f8127000e24ac09f8985037602f453a84851442019c89986e90e7e353452c413f827e29641148a7901be283a114d2d1024d04fe09380bd14ea29f424083fe824f02f453a8a7d14f6049c2408a79098229fc52c84ab05be18dc53b412794fa288441e8a7b01be02f453a86090c621f6c3a28a5901be20bc1fc837b1255037e52c88cd14f902f65328a7d024e24ac05e8a7914b2037c4c282fb090e4e7c27284b10e7e10b453d87d514e608a4521880f0ab204fa114c3b320f6069c114413f824e24ac05e8a7914b229f406f898509ca10b453983b3273e1cfc374813f00ca0f6a114c617137d049e003812704521a146a2884f017b130405e8a7e8453448453e804d130a29e42438229271e01344c28a7d0f4a1d149cf8a58824f29f40038a7b0d4e01344c2835714f249fc3d28745024e28821abc42f000e29ec1ab84c114e6) (ReplayFast.packedGroup 6 0x21407684bb009e0302076c0151fb60a7474b40c1810a00540608fd501da3dfc5408f2f001e17042df80e7063602049db8143214643841198305135e1742027c08501ce2a047978015018203b47bf831b08e6013c04093b7028605048708233030205641be89110e1a3e92027c107010a16fc5408f2f0b8200547ed80c101da3dfc0388ee30b5e039c18d8fd90a5e0f3c0888fcd0aea105c1c1804f0a8a11841d887590eae1eec54a87a8820f005406080ed1efe28fc007810682230754870823302ce1e4a083c08501ce2a047978015018203b47bf831b01024edc0a090e1046612341cc837d1222066c7d240ed95023cbc10381a51dc5030604d80151fb603040428fd901da08f47d240ed95023cbc073831b1faa00547ed852f0f2610748d68e97097604c42468641053a07fc8fd81af1fa603cc2ef8a851ecd021600a8fdb010a14242a5854d1f9a3b8c23780ed0482461c80786fd0c823a5a042ce2f1fb200547ed81070b7e170408880851dc6005c023825904823a5c320829d0dfa403c0f782b1061204c40aa408595020212088ce2f15023cbc109846f00e23dfa083ca811e5e15ac28082dd08de38bc2b585011fb22a0479782dd1dc6011c00a823d1f4a310c130831301b22ec49b041038b1a021a076ca811b3a3cba072c899211103067bf86251fa902de0769038810b0694797407b8c660c94424818480f3116423d406b849a10fa02fc4e300be118a01ac03f0161005601a801500020146028801680c70514029c01b00950146003876b0096014c0288463236500d60008356802b01344028001002a052c01d8ca90dc61a3c0f84025923e109a00cc60b00c50056000814b00ee0f3c1e88075123e013440281310a6600542e085bf0ace099403d8575004a35649d890ab04f2083c01a802d010a006420f83350b36030408888ab0c8a43dc4b992310506015405f8387137203d47d984ed1f5900d602690e4804b16fc02688050b8209940008533006a00943478082804b009412c40358002247c0268254802b000425d814a800300041ba80b7006a0a9c03584b30a6615bc2a3854908ba434403c845901ca0a8c1418001009a04c416b82590b8206c413a81d703460dcc11d9195027a0154081801480d701e422c80e5000200d418082a3054e0a0c02688050ace01ac2fc845d05de09642e087df039625cc08384170c2a0c5c1ea410780aa04c423c90f1079e070c08180151f4d040e29489b921da03cc7af40e5899a02de05b8001009a02ca05bc001006a01e405b84b70602071c1c984c3009a096432782b70a3902de18081c707260134009819904d501e62ff803480c70e246e48d4c806b000402688050a660c1401a85dd0a0e0af40c48111020d00d600083050242013440285330e0e159c01a8dcb046d00d633780010a660c14090870725a2159c2d7804d100a0b5c10285c1046e16fc42580792546133c26582c108ba094c2ba86510262427485a82e100aa00d40e18323129202da00ac5d51c3a055476a4001800223cc131400198820c2c151800101ca159c12c84ef0fbe08da000c30b03e6039462084ef000214cc081854d074a433c003830905820e742fc84bf07aa0bbc0318059035e0744207864502de0054960410384c607cc072839d0a120c2c0f990690f26144428482a301ca310427780010a66001c1ea82590612353c83c810304aa256c008808284c70c2c0f980e5188213bc2998793073a17e41778626840b372c3f383b483e707cc00080b283e707cc2a5853304c507ce22e80e50f260f52072c5330ade15242a5845908ee03948e484bf214d03960008571000e02cc299856f276e31042778547020e12cc25f800105ae17ac2ac800705ce0acc1c582f680030c2c299828300024edc2b790d1124215242a581f3000e133422c84c3096e117423b91c920ca0394232871e83e715c4000c533000212ec22e8626800300049518308800305fc2b382a709de08dc28884c3099a0a8c22e817905f60f54102800106820b140d3907903e6487415442c58b7e17042518463035e158c16243b589de08da08bc11700a90e2e31793390fb22e3452b87a107150e863cf9076873f48a41c6c23d0a2d0df61ad849a85cf287c5698abb00562b6a14dc2e70611059e0b3848c846f170411b418f8e1a0a6c0c787e514ad0dce0268a1f15762b6c0158ad3095a10dc802822286df044c23e433986de258a108c52b026e08449ab433588261fac4bd410981da0422043c261158e0cd4515833915fa021c2104339897e2b8a19ac0a915c5021e043848701350c760de83391a990c665f38487274a2e4a18bc09923650c3e62182a882d705ac1b642d185a2213a176c04d000e2392081c10310a503f687481a507f60d7c130831d0b8203f418241338bd604ca0dac401036a23b2102c50904090b361ea80d707b5062e9db90d1169a0fdc19741478c52026a009c1c7212201dc0c58147059a00fc0268805101a060c89f8013096e0bb430085f906820f541ee862709461fec0d742ed912e0ab2166c04d100a14b2155c3010ad9049e09387ce84a3167c128425381ce094a0ccc04d03310a4e073905e83bf004c1cf41b5807e077a060c0c106f903ae0d981b48133039c075401f8342026200ec01d003d005600a8292818b004406241f383e6060211dc3310475)) (q (ReplayFast.packedGroup 6 0x2340038805123e14f484884cf096e04d4003800511b2096412a869d06a6089410e807d0f6e0f044ba86eb06f217a43444019803602540e38131050605b409a800700ca15641e7891f000a424483d84cd099e12dc03e87b707821ecc5d781d303760ee42f4810d0382236c5ad8c0d180640d410d8019069a45840f485270bda13f204ac00700761334464408d998a07d404684cd155102366628007100a069401d82fd010349d40a2401b800e00ec00d86e3029a0dec05640718b22372a014c2b70009006e0038080800b00a4002801b1fe608f47dd817b1402170c04682e300e2013c0d280932452042c8c5408d834a0a9c04a839480e300140148ff3047a049c7dd4005800e00141c3809300e2102401a407180360014046801508da0e1c2e085bf00e202dc1cf804e816f013c7fb933d0e6e3a8a046c005070e006c003831700a70964125879302f21232002c01b000a026408540058036096400a8007089e014c08f82cf000a03f4815854d049e013c0af811503e2080c64882b1073601be3a4871908d23c2411c8f6e800b01bc0a7800480df001c068804e800b006c02985bf059e005408f85c1000a0a8418282bd08e206bc3338360800b00148214053803600540038053001e01ba002ce73089e0cc400387490ea61c1404681e1016e155444a8719070200147048de71c761734234857903d21e9a002c209000a3b0a046cff7267a0e12037c08d097e01ba046c00724e901be00d82d7000e060c265818e80a720140a0401b803602e4003806f002a014c1c3818d002e075c15784c304f5014e00d805280df006c01481131f26005c003803b01c9006e0468131017200a4003806f1fe605ec7c9852b1d420a4400b8093100a00ec00d81d7005a05b4084406f800e20140a3809300dd051e05c89d9002a047c1698625013502e605c814700a7014c00b41478172051c00a816f0e9a153402c8149023e276404280070262356408a81f104060ac416790430ea61d3c39585d30f16005408f82d30c4a123c43c82fe82df052405c801700a6001c0b3c91f04a9052605c8007100a005c01d80530126197c44e8148828f00a40bd81a5093102e601480b91fe608f41fa40b9802e02341c3800703ae00bc7ca823d1ee902361c38093000e2014037c01700761a3c0eb402984b200a411e806f009e02340f1812702a9023612c806f009e00a411e82410a4a16bc0468ed7020a1f74711408d80de013c00382590b42077c403825900de013c01f80070b4208b40be927d03be021401482390a4a16bc0a6844f011a060412582cf1d6e37ec05c82d2811b20142c7865f066501be014823d04b216bc0a3824900de023476b406f84b2051c049824b049201bc014823d022a05b42ac825905e6149400388050b5e47dc04687531cba1c1441d8ecd0b1e02ac01d918b1bce153c321414780de05b4014823904b216bc1c382cf23ee02343a98eb70e0a093c41d811513b20afc1828309050604c42e9406f805208f411c855904b216842c880070b5e47dc04687530e0a05541b2828310b625dc8e18147034221b4307825513b201bc6fd4155870e092476b41478ab209642d085912726001c10a81470492075c8c54147870e23b44ec4127800e1292072c1db0fae1dac09340299fe200a4042804f0136188422e8ff6805300a410a81471fe100a67ca80390a4a15642d780e51dea00a46c840e587221564003880502aa0394662908903fa093c03741558ab20e442d78e4707ba055433c8fe482ab12244388139070d02e609b82f0804b080419785af0d2a2d3416b80250022059c0c5825925a213fc00383c50c1a2e1c05c91790c2e05520b3c007004a00441978b4d04024a442d7869505ae044c89e825905e607ec1e29021170e0fb495a851a804b2d34197820105ae00940908007034a44f40e28113276e08cc3718016804b0b5c1c3814d002d00465a682d702ce0cbc026820102de06148ce859f178200940089399002d0096026919d0b3e0624012912f078e154c89e4189a522013440291790c2e034c1f6851f077a146c0aac601055e132c0aa418582ce0cbc026816f169a080416b82f915aa088c5668185209a0efc13782510076052a0c2c18505d2005a0c2c185156618348778a9107d61c3c56941858242095c96481c5022644bc07f416f86720be42ae416782ce0be425f8acc82cf12fc5e04159901a052203fc07f07c1055600b85570ed242ea0a7c391029e14a429180151fe5050e2c68b00820f42142418c008183057c00a9364810b096402780c1010903b604c922681830cec07680c10676157c014823d020a053404c88068183157c24c824902f608544ec4085809e030404240ed849203b2060c259020e462c12480c1047204f68968ff2820f013c12c8107002a090425c813d000e4cf411c823d0a2e14140a0c0d7007e024c185889d110d04f613080d70775041e29a8107219d044615c84431921041e124810681fb001c0cf824f01ae045407e4107800e03b6252838681833d2c10b8dfa816f37541048e5c810b09f414c404f95023cbc0278085034a4de2042ca811e5e021414180b71f4a02547b382891d2d02de14b8e96810b3f640428e2f00623a5c1088fd4810b02147d2823d1fb102165408f2f01ce3a5c0eb816d012600ec027844b03aa006c05b802c809f) (ReplayFast.packedGroup 6 0x38741c085311c5a1c5c04980411bbe00e41cb874900aa0a743a987050c820124372901b201e318471380ef006e13dc2e585c70b920964120800b1b12043c0d9800d02a6022405e400d8af20f9c1f28157082202f2005c00d001603c41f381f7092e1c9415a4037872e1d2c3b6874f0f7a1d4c3728749203615e41c087a7006e17c40f586070a86163432a865307c60fa43cc86d50f1e013c00680f101ea125c1f3404f8702362408786bb067a06cc04480db0875012638c80f308d217340f49164808f012402180451c3a00e47118e2b0752383402380011c5a14c463084ef0e2e015c2db85b30b1a0e5c3a7804f0f7a013407080e911f2381c2118055053a17cc2e385c907c608ac47983d500be1cec621806724420c7c1c7834880af011470e8e231c560ea47068043009200e402383970e961db402780d9009a10ec71384e72715013e059825d09860d0a024ce2b0086011470e8039075238340238001000e003c9db87170166367481084c30051011e0008e2d1c56011c2c3812e808f41946af84911c4a172c1cb87490eee112402a4045807e38ac38b80bb0086388c715801501ae38b438b8093007e001c204916b016a0f2c02a84c3013a0a744564043808a04bc021803f017501167118007000638ac2da80411462021a021ce2b1c3a000c71183d91bbe01060d28716806700540894031943e026c55d8247156500960039272804325945e184b317860704012837f0e861ce45f685af0d2a001c5f0803117ce008411a87e511ee0f8409183bf006629c4685859f0a7644fc03d878d07460f7c24a843d213e04cc22f4033a076001c00280ab05960f82018cbc3098e0d14538402197da0c644f54011977e00845f1803117d61a8c0088bdd099a29b40ab87f7171d00c62658bbe804312fc5df401189562e3c00884b70ee500460088be30062445a008c961171e00845f584c1002100864b0804d13ce12dc010401180360bb45c7801106a100c62599002804306f435286510b2e0b6c3a187a114da00c4328802080632f8c19e8be8804312ac140401f8036039c1ed82b68037106416b800701b2007c020852b00a60a0c12c801b009200c40f086fd0e06403c3688073047a08e40219229009e026c0108415037a139401984090b050086010801b00a60a0c914804f073a2af2021c24102aa314400140338e761cb43a186ef06b60d7401991472216289c2578a2880672adc2628ab4804300cc12c805305060104295841905ae0084026800701b2230c00d8abb13261b2c1b481bd07f208f40578043008a1d0c0aa835d03260d6c106403384b2039c00f80492316092401940418082011c77a4041883201041418ea3052e3ef414e8ff705123dbc2ee928508aa03e41b6404780820a0c75182891ede0a747fb801f1fe6039c7238031027a036402380e1056203a406140419d46039c7238031003e04f47f9852503c21c0c36880d91fe204dc039401f8832000400f80d700a5007e02780410037106416b801b003d014e1dd84188083106407480e100020c4402680d9009248a491b8cf5050601042368e7303ce0c0c15c8315057a0b641af402f874241dc1d980e720ca1444289813f06ce00bc00a88328093039c00b8dd5009a0124711805318823922029c0491c46391c010804d0c821c043de858d11f222fc7044049847a391a023d0bd190500ce5318e46805f21941ee40218042001c0268087107e007e042804d005e27641858387054e007a017c259049202141c88007097611fc8c54021800e021c026883f0037039c12c80850a061404026801b002a007c16e9287267a0c2c13f838d188626a40739287012602141c8800712220d6c1b6812505860cfc41986b8803f01341c389d9023e0c2c13f82a1059e0ac40379042803702141c8804d0532462c29c824918820e1a001c01f003600ec0018fc70416020c02980188037007c7e3802f1f52006c010402f9f8e3eec001801b0416280404980dd0b8600d435b825920420cb200fc2610007000c082801b1f8e14ac105801f0006041471480d90d964c0c0248edd09123eba001c003005d008601092288007000c026803301a9000e7d480d900063b740738e29008e3f1c172803380aa04dc7e0402f81ce38a2001c0e71c523f1c032840707e221c47dd8fa91c5200cc1cb874b0eda1d243aa80d91f5e01241728003081610d41d684831f81000e7dd8fa901b238a402482e500660e5c3a5876d0e921d5469d80a7015244247da840d000610d453383ad011602240df811901790086105801f850601541438291053a007c7bc8fc90bba0084933836c80430a447bc829d1f920764141802121c249cc6e540219402024c010823100e2097a010c0e3012614ac12082491dba11740bf8fa921ca46cc99389fd1c52008469587cc8043461c7d782b104ee07bc6bd80471c51006e5188fc7034a082a00cc019005e00840fa801a805f00bc00d81c7000e20140ac402f800e00ec05880930101006e00d81d3099a006409a89fb1b6d006e26682f50033006c046801922f2001c402851900ae15a41e7802f04b20f0c2e080150b7e018c0d482ef044e0a3202bc007100a006428c876b0076362c095805706dd006600d808d000e201404a801902ce01dc0e3880d012d006604a8019038e424455481d28033006400d8095038e))) (q (q (ReplayFast.packedGroup 6 0x22e0c1802c804305942874007800e0082044c007075d021e003861c80ff001c03f4035800e00d2042c00707c1020e003836a8103001c06e407d82ca083a03dc007078901ce003825480e3001c989406f800e1d42036c1650b8901a60b285da80cb05941f7406382ca033a030c00721c9017e003822280af001c3d94055800e07c2029c0070dc5013e003840e809b001c3f04049800e49a2023c165110d011600385bc8073001c4ae4037800e020a017c1650e3900b600380b2804f001c130401f800e24f200dc165005900464968007803e130c00380a9003d001e00d8027000e4c5c0178011003e072400d802700d200dc07383db000e4c5c070809f014a013406a84cf1dfe0184029804516d611ac1a68106806f038400f81c90832000401b806d01f6017a01bc41901ce000416683ba805f006c0138069003e03840528419009a0b7c0178037009e000406b8302805f009c00f80a5003601a404f80e1022a04ac01c804d01aa106416b8007074e0c7440440278022222c00f81c9013e106405280cb009a09645a790210c1a007403084e3027e0864211830303960d6427a401f800e00bc479841900020134185801f0612010c621802704e21df42534027800e00bc4798419009a0c2c184801f0002010c06b80c10506009c07380d912e6002c02a877d058e4654121830e808709b4156402f803e009c029804906da096400f84ef009a1064184830b005e006c003804700860b4413687df02c6046c0fc92b50535011e5a7865d23f2011a024c259003e13bc02684190612009c017801b01ce001c37b82bf057628c4024821905a1012600f802f0036001c27a902105a1007e20c804d06120c2c150801f0092015c12c40498996007e0248419009a0c2c150827106b612d40748367003e0a540b5401f84b24c2c20c804d061200bc00382bf025a129c0ef864f046607941e488f3003d012601784d306c600bc00386b9083201340248308808700bc021404f81ce0f540084027805e006c0038027009e3bfc5668ae715c2026c02680d508322af418587e304e2351456f404f899600bc0138b01145e2b2c42684b315f5009e3288011009e009c031404f800e040a013c007010e006c20c82d7005e013c10e804d130219443af80650856024c350806f143a2afc95280e1004e0fac561406f88320b5c12290dc80cb19445628143048a1f42027c0110ca200bc20c82d7009a26040278ac514520d3c3e887430dde27840b88ab702a2055c57b864d11da4812027c04f04b1018e003802f08320b5c00d804d1dfe037c114404f8036001c043842b009a00bc4c0865108320b5c073875f00de01942c6855907b60f7403191f906ee013c8108743060e4b9c511406f800e021c00d842b0d421944017841905ae05845078a1d157e41bc10c817715850196328875f009a00bc4c08007010e106416b863b04e6037c55f406384e60ecc55f405381ce0102023c0e707ba0042020c00b042e000a017c4c1005d00460038041002100be20c804d000e011c198805305420a9c184825906c6015c0178067088e03ac1b380d70d8e20cc096836d02a205a482d834917424a945cc4057848212e407080a70dee0db4142886d10f500be20c802f01ce011c0298007256e448402b8626805f010401740578d0206d2024c22102d2024c19f82c306d900be02480470832013425f84ab00ae448434e86810d0a0c2401781b508320134184833101ce0134003930b068204b41b6815120b62ecc4eb834912062eaa017cca1084a15940174057800e0042023c4bf000e011c2558067173a30440158c04808f015c20c82d7008e0124954834f0e861bbc07381730016013406a81370b1a3f0a02bc049008e1a8425f84ab01d645dc5cc4047808e012625f8066808f011c25f8ba0808f12fc1a58419036e0b5c99687430dde05c40ab84ab180d010602084bf008e12ac0204047970e1abc1b4804708320b5c02680491786015c06a8bbb176e06f41fc86370b261cec39e91a907c61efc1a686590c362f0202bc047000e10ca024c047000e015c219804880af011c5e1404f8c06492a024c04108321e7c65080cb170e011c0e782d70092013c05280610c9e0962027c04d269a29a43869160809305b41a7802b0bfa0acc569867b1085011e260804180360104023842b0036001c20c8b8905ae01344538a0e808f006c02082b7099601045e4859308320b5c003801b1712013497e81bd268e1d043e0873d0e221abc0dc85b9000e006c20c8b890ac20d3402692fd037a0adc07380a922c22f6c11f821d0442002c10b8ad48083216420c82d7009a010405480488083011c3568041009e2e1c026898109d21e6c3768a570966132c5c5870d17a1013e02685508083106416b804d0082012609d93448083106405080a7008e032c16b804900820fac0ee868d141e013c5a28151095203a40ce404988320b5c0238049141e013e02683208093106416b804d109a278c507848717bd011e20c82d7009a2ef44f28b8d015202841fc86af14d61d0c377804717b600ac2658be6808f10645de80a914d62e3402689e501960fac0138175269e2c9c0f69204808b027c07380c50835010e00d8007018d01060658a528073006c0038520806f02a400f400d89561792005c043008a388c71583a91c1a000402384071c42) (ReplayFast.packedGroup 5 0xc2c06b8309004a002c9db8001057a09bc0d785e523322662005c001055a0c2a004c0170006000401286b725a240b40ca8197276e0c24185832b055a0af400681ae8007005c00481a500460ae400d939307ba004c01280290652000c261830d008200c2001d393002e00240d280230572004c00d83dd00520ca401289670016000c10b815c8053069415f939302260014012833104b2023408a88d905e623b434e813902a21e3403d905b0111002601180170036044c1ee801305ae009418580090116096416488c10b420bcc0ef91c9005e11ac05588b68013005c009830b00460ac400d93652726044c1ee8025001216bc46c89670d6e000c518936b008d008e00b80130611006e011808b0036007402584c3002600d401e808f00e601240208017006a024401e808b004a0c2415c832712e9008e1ce801b8096130c00b8013004600fc0128029080a028c0028113009a006c184825900fe017c0fc8129118228c2014c04b0986005c0098023007e022c46e80290efa018c01e80728047056c011803f06120c2c0d6826f00b6116c15681150226023412c404d80c61e32025c03f006e005c0098071009a023c46c80730d6e013a024c0570009004e00b804b0092004c016404b897e456c00b8033000a44fc0254051805600e2025c025080e12cc3c68039010a01ec01580888093009444180c9002e220c02881cd213a44fc0248025001600149c9805d00c2117c025859f0e16101c6d5405d881247e498f4051804a0d92025c003042e017a024c8830092456c0164049802e073444183050242009416b81ab02260d1c00580030092468c10b88b68093009408987e700aa01e41e340478016087c76d403d807e012200fc027003e12fc58a401f96322c4c002801f085a10c458b801d1635004e01e8013038e011c89f804507ba0204049845707e601ca022c027008a000406b80970079011601e8001008a157c0078026808b409c182403d804e00ce01984c3099a00a41808259096e0d4a019c4cd060a048426180290a2a118a008c04509420044041402180a215a413e801700ea0f3c13c91a300da00cc12c80cd1b72008200ec03d0b3e007402e807700d2019408e804b0a2a01f2025c59f00960172034c05d0b3e064202ec03d02960174030c09707b9017601e913f01021e32025cc7d244d00f62cf8c7d0096017401e83dd0032489a01ec05d0b3e025401e8019079a01840344095802e0176025879307b60f742cf801d06160c24089859f18fa00fc00d802f04de0b5402e80d2809702542cf801d0096005a04bc015001d025600a825909f21102008c1c1002102360d3824f1181)) (q (ReplayFast.packedGroup 4 0x9448f83ab00ba0f4c12d87b500e5000e000809900061334831400381da00060018007002e00040078003002e000406b830b008a00b40018017000e000429f40078016022c25f800b0012001c09c8870800f009400380170016022c00180090a9a40ac00280ff00b20454006400b8012001412c81350b42069400580170006153402c85c120560ae464881110dfe0152005c01700060004156801700060aa40978001004a4e6c519811710fe114409b80f301ee26e405f40098012022c25f800901161334004808b004a001c002800d00160962006c07b09660144044400b82724082004c005002e000c012800900160114006801b000e0aac00b8003004a0014004800b008a003418680010026006c008802300522e1a011c0170006000416b83770e861bbc01180670053101c14f4023805627845ba83550549006e012808500f60224449808680270c3407b805f010a01ec0448451010e206c1458336801b005c00180090016011400685bf0b820c140808025068e005c0018001000e0acc17385bb04d10036004800b002e000c0228001001a00142e08cd7060244fc156825900e600b402a806b12f6048c00984070f19004e03d8089202200ac4448038801b00240128007889a001c5c9400b802e0c2c18480030002010c00180170002) (q (ReplayFast.packedGroup 2 0x400380050006006409a801d0076005401b828f055e007c03782eb028900260038003004a00040108567003200ec2df80150b82489c01b8091030e08bc3498362800f00040018019000e00940898293244e023c016803b006e01cc1338370800f00040018019052600040018019007600dc9c98135003a) (ReplayFast.packedGroup 0 0x9c000800300a6489c0008003124200cc00c40038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29881 : (runProg 6 (evenMask 217) (s29881,get4 s29881 0) p29881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h70 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u6 := (R u70 Z247 70)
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
  have good : Claims4 f s29881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4008 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R Z5034 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z5806 u38 38),Z1923,Z1923⟩,⟨(R u106 Z3011 106),Z6790,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z192 u84 84),Z4370,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1287,Z5166,Z1287,Z1287⟩,⟨Z2248,(R Z6108 u74 74),Z2248,Z2248⟩,⟨(R u127 Z3248 127),(R (R Z7116 u74 74) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4704 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1423,(R Z5309 u84 84),Z1423,Z1423⟩,⟨(R u113 Z2526 113),Z6416,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,(R Z7397 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u110 Z713 110),(R Z4910 u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5696 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6604 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3706,(R Z7647 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1026 22),(R (R Z5064 u38 38) u84 84),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2024 u104 104),(R Z5833 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3085,Z6831,Z3085,Z3085⟩⟩,⟨⟨(R u70 Z277 70),Z4492,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1315,(R Z5231 u84 84),Z1315,Z1315⟩,⟨(R u110 Z2328 110),(R Z6147 u74 74),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3266 63),(R (R Z7155 u74 74) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4747,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,(R Z5543 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z6472,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3566,Z7436,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4935 u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1753 106),(R (R Z5724 u38 38) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2841 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,(R Z7685 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,⟨Z1129,Z5114,Z1129,Z1129⟩,⟨Z2096,Z5890,Z2096,Z2096⟩,⟨(R u127 Z3152 127),(R Z6861 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4552 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1376,(R (R Z5262 u84 84) u96 96),Z1376,Z1376⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6260,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3324,Z7321,Z3324,Z3324⟩⟩,⟨⟨Z599,Z4820,Z599,Z599⟩,⟨(R u22 Z1509 22),Z5573,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2598 49),Z6532,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,(R Z7459 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z766 15),(R Z4991 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1812,(R (R (R Z5759 u36 36) u38 38) u124 124),Z1812,Z1812⟩,⟨(R u88 Z2903 88),(R Z6703 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3829,(R Z7724 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4230 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5146 u96 96) u124 124),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2189,Z5985,Z2189,Z2189⟩,⟨(R Z3203 u46 46),(R Z7067 u74 74),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4616 u38 38) u124 124),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1400,(R (R Z5281 u38 38) u84 84),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6311,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,Z7352,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R Z4865 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5641 u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2670 u36 36),Z6567,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3661,Z7585,Z3661,Z3661⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5015 u36 36),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1886,(R Z5782 u36 36),Z1886,Z1886⟩,⟨(R u113 Z2953 113),Z6769,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3873,(R Z7768 u118 118),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4044 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z973 18),(R Z5045 u124 124),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u110 (R u70 Z1968 70) 110),(R Z5811 u38 38),(R u110 (R u70 Z1968 70) 110),(R u110 (R u70 Z1968 70) 110)⟩,⟨(R u63 Z3024 63),(R Z6811 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4422,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z1296 18),(R Z5181 u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6122 u74 74),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3252 127),(R Z7120 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z480,(R Z4714 u124 124),Z480,Z480⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5464 u36 36) u38 38),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2530 113),(R Z6432 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z7416 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z729 15),Z4917,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5709 u36 36) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2750 u118 118),Z6619,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3726,(R Z7658 u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1065,(R Z5069 u84 84),Z1065,Z1065⟩,⟨Z2029,Z5853,Z2029,Z2029⟩,⟨Z3091,Z6836,Z3091,Z3091⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4518 u38 38) u96 96),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z5238 u38 38) u84 84),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2347,(R Z6160 u74 74),Z2347,Z2347⟩,⟨(R u63 Z3270 63),(R (R Z7170 u74 74) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4758 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R Z5548 u36 36),Z1495,Z1495⟩,⟨(R u49 Z2547 49),(R Z6488 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3578,(R Z7442 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z752 79),(R Z4969 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,(R (R Z5741 u96 96) u124 124),Z1783,Z1783⟩,⟨(R u127 Z2850 127),(R Z6656 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,Z7694,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),(R Z5128 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),Z5915,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6868 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4560 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1383,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1383,Z1383⟩,⟨(R u110 Z2390 110),(R Z6276 u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4838 u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1513,Z5583,Z1513,Z1513⟩,⟨(R u113 Z2622 113),(R Z6543 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,(R (R Z7469 u104 104) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z786 79),(R Z5000 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R Z5764 u36 36),Z1817,Z1817⟩,⟨(R u49 Z2917 49),(R Z6710 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3842,Z7731,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z162,(R Z4242 u84 84),Z162,Z162⟩,⟨(R Z1260 u17 17),(R Z5152 u36 36),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨(R u110 Z3215 110),(R (R Z7075 u74 74) u104 104),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4636,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1404,(R Z5286 u84 84),Z1404,Z1404⟩,⟨(R Z2477 u46 46),(R Z6322 u104 104),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3434,Z7367,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z660 79),(R Z4870 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2685,(R Z6576 u104 104),Z2685,Z2685⟩,⟨Z3686,Z7596,Z3686,Z3686⟩⟩,⟨⟨Z926,(R (R Z5019 u36 36) u124 124),Z926,Z926⟩,⟨Z1897,(R (R Z5786 u36 36) u124 124),Z1897,Z1897⟩,⟨Z2961,(R Z6774 u108 108),Z2961,Z2961⟩,⟨Z3878,(R Z7794 u118 118),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4054 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5049 u124 124),Z980,Z980⟩,⟨Z1981,(R Z5815 u38 38),Z1981,Z1981⟩,⟨(R u127 Z3057 127),Z6820,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4450,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u18 Z1302 18),(R (R Z5212 u36 36) u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2295,(R Z6130 u74 74),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7125 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4726,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1471,Z5524,Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6448,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3528,Z7425,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4926 u84 84) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1712,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1712,Z1712⟩,⟨Z2806,Z6627,Z2806,Z2806⟩,⟨Z3737,(R (R Z7668 u104 104) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4118,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1072 u86 86),(R Z5092 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2050,Z5859,Z2050,Z2050⟩,⟨Z3096,Z6845,Z3096,Z3096⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4532 u96 96),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1341,(R Z5246 u84 84),Z1341,Z1341⟩,⟨(R u110 Z2378 110),(R Z6167 u74 74),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3274 63),Z7297,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z565,(R (R Z4773 u84 84) u96 96),Z565,Z565⟩,⟨Z1500,(R Z5553 u38 38),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6496,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3593,(R Z7448 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z757 79),Z4974,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R (R Z5750 u96 96) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2860,Z6672,Z2860,Z2860⟩,⟨Z3793,(R Z7703 u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4194 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),Z5135,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2115 106),Z5942,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3177,(R (R Z6876 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),(R Z4578 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,(R (R Z5271 u36 36) u84 84),Z1390,Z1390⟩,⟨(R u110 Z2394 110),(R Z6288 u118 118),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R Z4850 u38 38) u96 96),Z618,Z618⟩,⟨(R u22 Z1517 22),(R (R Z5606 u96 96) u124 124),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2633 113),Z6548,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R (R Z7481 u108 108) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R Z810 u96 96),(R Z5004 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1860,(R Z5774 u36 36),Z1860,Z1860⟩,⟨(R u49 Z2929 49),(R Z6736 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3854,(R Z7746 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4322,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1265,(R Z5156 u36 36),Z1265,Z1265⟩,⟨Z2229,(R Z6011 u108 108),Z2229,Z2229⟩,⟨(R Z3225 u118 118),(R Z7097 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z4676,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1408,(R Z5300 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2509 49),(R Z6332 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R (R Z7378 u104 104) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z4877,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5662 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2698 u84 84) u124 124),Z6591,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3692,(R Z7617 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R Z939 u17 17),(R Z5024 u38 38),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1905,(R Z5791 u38 38),Z1905,Z1905⟩,⟨(R Z2989 u42 42),Z6781,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3882,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4082 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R Z5054 u124 124),Z990,Z990⟩,⟨Z1990,(R Z5826 u124 124),Z1990,Z1990⟩,⟨(R Z3068 u124 124),Z6826,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4470 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1306 18),(R (R Z5225 u36 36) u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2319 u46 46),(R Z6139 u74 74),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3261 127),(R (R Z7135 u74 74) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4740 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,(R Z5538 u96 96),Z1481,Z1481⟩,⟨(R u113 Z2539 113),Z6460,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,Z7431,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z744 79),(R Z4931 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5720 u38 38) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2829,(R (R Z6635 u104 104) u108 108),Z2829,Z2829⟩,⟨Z3758,(R Z7673 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4142,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5106 u38 38),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2055 u36 36),(R Z5864 u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3128 63),(R Z6854 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,(R Z4542 u96 96),Z300,Z300⟩,⟨Z1369,(R Z5257 u84 84),Z1369,Z1369⟩,⟨(R u110 Z2382 110),Z6244,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7302 u108 108),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z581,(R Z4780 u84 84),Z581,Z581⟩,⟨Z1504,(R (R Z5557 u38 38) u124 124),Z1504,Z1504⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6516 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3613,Z7453,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z762 15),(R Z4980 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,(R (R Z5755 u36 36) u38 38),Z1799,Z1799⟩,⟨(R Z2881 u24 24),(R (R Z6683 u108 108) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3800,(R (R Z7713 u104 104) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4214 u36 36) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5139 u38 38) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5970,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3199,(R Z7055 u74 74),Z3199,Z3199⟩⟩,⟨⟨Z353,(R Z4606 u38 38),Z353,Z353⟩,⟨Z1395,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6300,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z7347,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4859 u36 36) u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1532,(R (R Z5615 u36 36) u124 124),Z1532,Z1532⟩,⟨Z2647,(R Z6562 u118 118),Z2647,Z2647⟩,⟨Z3645,(R Z7573 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R (R Z5010 u96 96) u124 124),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R Z1868 u108 108),(R Z5778 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2943 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3863,(R (R Z7752 u104 104) u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z185,Z4350,Z185,Z185⟩,⟨Z1282,(R Z5161 u38 38),Z1282,Z1282⟩,⟨(R Z2237 u108 108),(R Z6022 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7107 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R Z5305 u84 84) u124 124),Z1412,Z1412⟩,⟨(R u49 Z2516 49),Z6408,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3465,(R Z7386 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u110 (R u70 Z706 70) 110),(R Z4892 u124 124),(R u110 (R u70 Z706 70) 110),(R u110 (R u70 Z706 70) 110)⟩,⟨(R Z1628 u24 24),(R Z5671 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6596 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3699,Z7640,Z3699,Z3699⟩⟩,⟨⟨Z960,(R Z5028 u38 38),Z960,Z960⟩,⟨Z1917,(R Z5802 u38 38),Z1917,Z1917⟩,⟨(R u106 Z3001 106),Z6785,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3927,(R (R Z7846 u108 108) u118 118),Z3927,Z3927⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4014 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z5042,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u110 Z1955 110),(R Z5807 u38 38),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z3013 u124 124),(R Z6791 u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4378 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1288,Z5168,Z1288,Z1288⟩,⟨Z2249,(R Z6110 u74 74),Z2249,Z2249⟩,⟨(R u127 Z3249 127),(R Z7117 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4706,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5310 u84 84) u124 124),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2527 113),Z6420,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z7411,Z3495,Z3495⟩⟩,⟨⟨(R u110 (R u70 Z717 70) 110),(R Z4911 u36 36),(R u110 (R u70 Z717 70) 110),(R u110 (R u70 Z717 70) 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5700 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6608,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,(R Z7650 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1027 22),(R Z5065 u84 84),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2025 u104 104),Z5834,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3086,(R Z6832 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u70 Z282 70),Z4498,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1318,(R Z5232 u84 84),Z1318,Z1318⟩,⟨(R u110 Z2329 110),(R Z6148 u74 74),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3267 63),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4749 u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,(R Z5545 u36 36),Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R Z6474 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,(R Z7437 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R Z4936 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1755 106),(R Z5726 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 Z2846 127),(R Z6651 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7687 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4168,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z5118 u38 38),Z1148,Z1148⟩,⟨(R Z2104 u42 42),Z5902,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z6864 u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4554 u36 36) u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1377,(R (R Z5263 u84 84) u96 96),Z1377,Z1377⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6264,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3326,(R Z7325 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z608,Z4821,Z608,Z608⟩,⟨Z1510,Z5577,Z1510,Z1510⟩,⟨(R u49 Z2607 49),Z6536,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3618,(R Z7463 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z767 15),(R Z4993 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1813,(R (R Z5760 u36 36) u38 38),Z1813,Z1813⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6704 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3830,(R (R Z7725 u108 108) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,(R Z4232 u84 84),Z139,Z139⟩,⟨Z1235,(R Z5147 u96 96),Z1235,Z1235⟩,⟨Z2191,Z5988,Z2191,Z2191⟩,⟨(R u110 Z3209 110),(R Z7070 u74 74),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u88 Z385 88),Z4626,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1401,(R (R Z5282 u38 38) u84 84),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6314,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,(R Z7355 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4866 u36 36) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5648 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2671 u36 36),Z6568,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3663,(R Z7586 u118 118),Z3663,Z3663⟩⟩,⟨⟨Z917,(R Z5016 u36 36),Z917,Z917⟩,⟨(R Z1892 u38 38),(R Z5783 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),Z6770,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3874,(R Z7774 u118 118),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z974 18),Z5046,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1977,(R (R Z5812 u38 38) u124 124),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z6816 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4426 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z1297 18),Z5183,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6124 u74 74),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3253 127),(R (R Z7121 u74 74) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4716 u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z5467 u36 36),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2531 113),Z6440,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,Z7420,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R Z4919 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5712 u36 36) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u22 Z2762 22),Z6620,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3729,(R Z7662 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1069,(R Z5070 u84 84),Z1069,Z1069⟩,⟨Z2038,(R Z5855 u124 124),Z2038,Z2038⟩,⟨Z3093,(R Z6837 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4520 u38 38) u96 96),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5243 u84 84),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z6162 u74 74) u118 118),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3271 63),Z7294,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4759 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5549 u36 36) u124 124),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6490,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3587,Z7444,Z3587,Z3587⟩⟩,⟨⟨(R u79 Z753 79),(R Z4970 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R Z5744 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2852 127),Z6663,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3771,(R Z7695 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4182 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1158 88),(R Z5129 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),Z5918,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3165 127),(R Z6869 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4568 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1387,(R (R Z5267 u84 84) u96 96),Z1387,Z1387⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6283,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3352,Z7334,Z3352,Z3352⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4839 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u22 Z1514 22),(R Z5586 u124 124),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2623 113),(R Z6544 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3633,(R Z7471 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z789 79),Z5001,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1847,(R Z5765 u36 36),Z1847,Z1847⟩,⟨(R u49 Z2920 49),(R Z6711 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3843,(R Z7732 u118 118),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4246 u84 84) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1261 u17 17),(R Z5153 u36 36),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2198,(R Z6002 u104 104),Z2198,Z2198⟩,⟨Z3216,(R Z7079 u74 74),Z3216,Z3216⟩⟩,⟨⟨(R u88 Z396 88),(R Z4642 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1405,(R (R Z5290 u84 84) u124 124),Z1405,Z1405⟩,⟨(R Z2478 u46 46),(R Z6323 u104 104),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3437,(R Z7368 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z669,(R Z4872 u38 38),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5659 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6580,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3689,Z7602,Z3689,Z3689⟩⟩,⟨⟨Z927,(R Z5020 u36 36),Z927,Z927⟩,⟨Z1899,(R Z5787 u36 36),Z1899,Z1899⟩,⟨Z2965,Z6776,Z2965,Z2965⟩,⟨Z3879,(R (R Z7810 u108 108) u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z984 18),Z5051,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1983,Z5823,Z1983,Z1983⟩,⟨(R u127 Z3061 127),Z6821,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4454,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u18 Z1303 18),(R (R Z5213 u38 38) u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2313,(R Z6131 u74 74),Z2313,Z2313⟩,⟨(R u127 Z3258 127),(R (R Z7126 u74 74) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4732 u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1478,(R (R Z5532 u36 36) u96 96),Z1478,Z1478⟩,⟨(R u113 Z2536 113),Z6452,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3531,(R Z7427 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4927 u36 36) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5716 u36 36) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3739,(R Z7670 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4122 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),Z5103,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5860 u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3097,(R Z6846 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4536 u96 96),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1343,(R (R Z5248 u36 36) u84 84),Z1343,Z1343⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z6168 u74 74),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3292 127),Z7298,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z569,(R (R Z4774 u36 36) u84 84),Z569,Z569⟩,⟨Z1501,(R Z5554 u38 38),Z1501,Z1501⟩,⟨(R u113 Z2569 113),Z6500,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3594,Z7450,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z759 15),Z4975,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,(R Z5751 u96 96),Z1796,Z1796⟩,⟨Z2862,(R Z6679 u108 108),Z2862,Z2862⟩,⟨Z3794,Z7706,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4202 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R Z5136 u124 124),Z1171,Z1171⟩,⟨(R u106 Z2116 106),(R Z5958 u74 74),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3182,(R Z6881 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4582 u36 36) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,(R (R Z5272 u36 36) u84 84),Z1392,Z1392⟩,⟨(R u110 Z2398 110),Z6291,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3359,(R Z7341 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z620 15),(R Z4855 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u22 Z1518 22),(R (R Z5608 u36 36) u38 38),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2634 113),(R Z6551 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R Z7486 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5006 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5775 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2930 49),(R Z6737 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3858,(R Z7748 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4326 u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1267,(R Z5157 u38 38),Z1267,Z1267⟩,⟨Z2230,(R Z6012 u108 108),Z2230,Z2230⟩,⟨(R u63 Z3232 63),(R (R Z7100 u74 74) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4678,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R (R Z5301 u84 84) u124 124),Z1409,Z1409⟩,⟨(R u49 Z2511 49),Z6340,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7380 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),(R Z4881 u124 124),(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5664 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2699 u84 84) u124 124),Z6592,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3694,(R Z7630 u118 118),Z3694,Z3694⟩⟩,⟨⟨(R Z940 u17 17),(R Z5025 u38 38),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1907,(R Z5792 u38 38),Z1907,Z1907⟩,⟨(R Z2990 u42 42),Z6782,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3885,(R (R Z7830 u104 104) u118 118),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4084 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),(R Z5056 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2003,Z5827,Z2003,Z2003⟩,⟨Z3073,(R Z6827 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z238 65),(R Z4472 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,(R (R Z5226 u38 38) u84 84),Z1307,Z1307⟩,⟨Z2321,(R Z6140 u74 74),Z2321,Z2321⟩,⟨(R u127 Z3263 127),(R Z7136 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4741 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R Z5539 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2540 113),Z6464,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3555,(R Z7432 u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z745 79),(R Z4932 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5721 u38 38) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2834 127),(R (R Z6636 u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,(R Z7679 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4146 u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 Z1085 22),Z5107,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5869 u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3136 63),(R Z6856 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4544 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1370,Z1370⟩,⟨(R u110 Z2383 110),Z6248,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3317,Z7304,Z3317,Z3317⟩⟩,⟨⟨Z585,(R (R Z4782 u84 84) u124 124),Z585,Z585⟩,⟨Z1506,(R Z5558 u38 38),Z1506,Z1506⟩,⟨Z2594,Z6521,Z2594,Z2594⟩,⟨Z3614,(R Z7454 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z763 15),(R Z4982 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1800,(R (R Z5756 u36 36) u38 38),Z1800,Z1800⟩,⟨(R Z2883 u24 24),(R (R Z6684 u108 108) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3813,(R Z7715 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4216 u36 36) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5140 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2170 106),Z5980,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3200 u46 46),(R Z7057 u74 74),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4607 u38 38),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1396,(R (R Z5276 u36 36) u84 84),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6304,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7348 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z645 79),(R Z4860 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1533,(R Z5621 u38 38),Z1533,Z1533⟩,⟨Z2654,(R Z6563 u118 118),Z2654,Z2654⟩,⟨Z3647,Z7577,Z3647,Z3647⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5011 u96 96),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5779 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2946 113),Z6764,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,(R Z7753 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4354,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1283,(R Z5162 u38 38),Z1283,Z1283⟩,⟨(R Z2238 u108 108),(R Z6023 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z7111 u74 74) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4694,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z5306 u84 84),Z1413,Z1413⟩,⟨(R u49 Z2518 49),Z6410,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,(R Z7389 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u110 Z707 110),(R Z4899 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1629,(R Z5676 u38 38),Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z6599,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3701,(R Z7641 u118 118),Z3701,Z3701⟩⟩,⟨⟨Z961,Z5030,Z961,Z961⟩,⟨Z1919,(R Z5803 u38 38),Z1919,Z1919⟩,⟨(R u106 Z3008 106),(R Z6786 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨(R Z3982 u84 84),(R Z7852 u118 118),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z5043,Z969,Z969⟩,⟨(R u70 Z1957 70),(R Z5808 u38 38),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z3018,Z6792,Z3018,Z3018⟩⟩,⟨⟨Z194,(R Z4384 u36 36),Z194,Z194⟩,⟨(R u18 Z1290 18),(R Z5170 u124 124),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2252,(R Z6112 u74 74),Z2252,Z2252⟩,⟨(R u127 Z3250 127),(R Z7118 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z465,Z4710,Z465,Z465⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5311 u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2528 113),(R Z6424 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,Z7412,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),(R Z4912 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5703 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6611 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3722,(R Z7655 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4102,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1063,(R Z5067 u84 84),Z1063,Z1063⟩,⟨(R Z2027 u104 104),(R Z5835 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3087,Z6833,Z3087,Z3087⟩⟩,⟨⟨(R u70 Z284 70),Z4502,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1321,(R (R Z5236 u84 84) u96 96),Z1321,Z1321⟩,⟨(R u110 Z2330 110),(R (R Z6152 u74 74) u108 108),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3268 63),(R (R Z7157 u74 74) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4754,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z5546 u36 36),Z1493,Z1493⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6476 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3574,(R Z7439 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z750 79),(R Z4957 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1761,(R (R Z5730 u96 96) u124 124),Z1761,Z1761⟩,⟨(R u127 Z2847 127),(R Z6652 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,(R Z7690 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4174,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),(R Z5125 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),Z5907,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3162 127),(R Z6866 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4556 u36 36) u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R (R Z5264 u84 84) u96 96),Z1381,Z1381⟩,⟨(R u110 Z2388 110),(R Z6268 u104 104),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3327,(R Z7330 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z612 u74 74),Z4822,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u22 Z1511 22),(R Z5579 u124 124),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z7465,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z768 15),Z4996,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1814,(R Z5762 u36 36),Z1814,Z1814⟩,⟨Z2912,Z6707,Z2912,Z2912⟩,⟨Z3831,(R Z7726 u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z141,(R Z4234 u84 84),Z141,Z141⟩,⟨(R Z1256 u17 17),(R (R Z5148 u36 36) u38 38),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2192,Z5990,Z2192,Z2192⟩,⟨Z3210,(R Z7071 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u70 Z390 70),Z4630,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1402,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6316,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,Z7359,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R Z4867 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5653 u36 36) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2673 u36 36),Z6572,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3665,Z7587,Z3665,Z3665⟩⟩,⟨⟨Z922,(R Z5017 u36 36),Z922,Z922⟩,⟨(R Z1894 u38 38),(R (R Z5784 u36 36) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),Z6771,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3875,(R (R Z7780 u104 104) u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4050,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,Z5047,Z978,Z978⟩,⟨Z1978,(R Z5813 u38 38),Z1978,Z1978⟩,⟨(R u63 Z3037 63),Z6818,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4428 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R Z5190 u124 124),Z1298,Z1298⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6127 u74 74),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3254 127),(R Z7122 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4718,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1447,(R Z5469 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6442 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3510,Z7423,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z731 15),(R Z4923 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5713 u36 36) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u22 Z2768 22),(R Z6622 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3732,Z7664,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4112,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R Z5071 u84 84) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,Z5857,Z2039,Z2039⟩,⟨Z3094,Z6838,Z3094,Z3094⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4522 u96 96),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5244 u84 84),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u110 Z2376 110),(R (R Z6163 u74 74) u118 118),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3272 63),Z7295,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4764,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R Z5550 u36 36),Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6492,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,Z7445,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),Z4971,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R (R Z5748 u96 96) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2855,Z6664,Z2855,Z2855⟩,⟨Z3773,Z7699,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4184 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1159 88),Z5130,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2112 106),Z5930,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3166 127),(R Z6872 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4574 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1388,Z1388⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6284,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3353,(R Z7336 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z616 u108 108),Z4848,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u22 Z1515 22),(R (R Z5598 u36 36) u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2624 113),Z6546,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3635,(R (R Z7472 u104 104) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5002 u36 36) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1848,(R (R Z5766 u36 36) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2921 49),(R Z6712 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3847,(R Z7734 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4250 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1262,(R Z5154 u36 36),Z1262,Z1262⟩,⟨Z2204,(R Z6003 u104 104),Z2204,Z2204⟩,⟨(R u110 Z3219 110),(R (R Z7080 u74 74) u118 118),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z406,(R Z4644 u124 124),Z406,Z406⟩,⟨Z1406,(R Z5298 u84 84),Z1406,Z1406⟩,⟨Z2479,Z6328,Z2479,Z2479⟩,⟨Z3452,Z7374,Z3452,Z3452⟩⟩,⟨⟨Z671,(R Z4873 u38 38),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5660 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2696 u84 84),(R Z6583 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3690,(R Z7603 u118 118),Z3690,Z3690⟩⟩,⟨⟨Z934,(R Z5021 u38 38),Z934,Z934⟩,⟨Z1900,(R (R Z5788 u36 36) u124 124),Z1900,Z1900⟩,⟨Z2966,(R Z6777 u118 118),Z2966,Z2966⟩,⟨Z3880,(R Z7815 u118 118),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4078 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z985 18),(R Z5052 u124 124),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1984,Z5824,Z1984,Z1984⟩,⟨(R u127 Z3062 127),(R Z6822 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4462 u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1304,(R Z5222 u84 84),Z1304,Z1304⟩,⟨(R Z2317 u46 46),(R Z6132 u74 74),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3259 127),(R Z7127 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R Z4734 u84 84),Z512,Z512⟩,⟨Z1479,(R (R Z5533 u38 38) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2537 113),Z6454,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,Z7428,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4928 u38 38) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5717 u38 38) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2815 63),(R Z6631 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3741,(R (R Z7671 u104 104) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4130,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1075,(R Z5104 u96 96),Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),Z5861,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3124,(R Z6851 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4538 u96 96),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1364,(R (R Z5249 u38 38) u84 84),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6234,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3293 127),Z7299,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z579,(R (R Z4775 u38 38) u84 84),Z579,Z579⟩,⟨(R u22 Z1502 22),(R Z5555 u38 38),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2570 113),(R Z6507 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3595,(R Z7451 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),Z4976,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,(R (R Z5752 u96 96) u124 124),Z1797,Z1797⟩,⟨Z2871,(R Z6680 u108 108),Z2871,Z2871⟩,⟨Z3797,Z7709,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4206 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨Z2135,(R Z5960 u74 74),Z2135,Z2135⟩,⟨Z3188,(R Z6883 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4584 u36 36) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R (R Z5273 u36 36) u84 84),Z1393,Z1393⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3392,Z7343,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4857 u96 96) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,(R Z5611 u36 36),Z1519,Z1519⟩,⟨(R u113 Z2635 113),(R Z6552 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,Z7487,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5008 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5776 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2932 49),(R (R Z6741 u74 74) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R (R Z7749 u104 104) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z176,(R Z4328 u96 96),Z176,Z176⟩,⟨Z1268,(R Z5159 u38 38),Z1268,Z1268⟩,⟨Z2235,Z6019,Z2235,Z2235⟩,⟨(R u63 Z3233 63),(R Z7104 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4680,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R Z5302 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2514 49),Z6346,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R (R Z7381 u104 104) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z4890,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5667 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6594 u118 118),Z2700,Z2700⟩,⟨Z3696,(R Z7636 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R Z941 u17 17),(R Z5026 u38 38),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1911,(R Z5793 u38 38),Z1911,Z1911⟩,⟨(R u106 Z2997 106),Z6783,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3886,(R Z7831 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4086 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5062 u84 84) u96 96),Z1023,Z1023⟩,⟨Z2015,Z5828,Z2015,Z2015⟩,⟨Z3074,Z6829,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z239 65),(R Z4478 u38 38),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1308 18),(R Z5227 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u110 Z2326 110),(R (R Z6143 u74 74) u104 104),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3264,(R Z7142 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z539 79),(R Z4742 u38 38),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1483,(R (R Z5540 u96 96) u124 124),Z1483,Z1483⟩,⟨Z2541,(R Z6468 u104 104),Z2541,Z2541⟩,⟨Z3560,Z7434,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),(R Z4933 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1749 106),(R (R Z5722 u38 38) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u127 Z2837 127),(R Z6644 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R (R Z7680 u108 108) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4148 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z5111,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2083,(R Z5871 u124 124),Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R Z6858 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4548 u96 96) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1371,Z1371⟩,⟨(R u110 Z2384 110),Z6252,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3318,(R Z7305 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z588,(R Z4815 u96 96),Z588,Z588⟩,⟨Z1507,Z5560,Z1507,Z1507⟩,⟨(R u49 Z2595 49),Z6523,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3615,(R Z7456 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z764 15),Z4985,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R (R Z5757 u36 36) u38 38),Z1808,Z1808⟩,⟨(R Z2884 u24 24),(R Z6687 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3820,(R (R Z7716 u104 104) u118 118),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4218 u38 38) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5144 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5982,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3201 u46 46),(R (R Z7061 u74 74) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4608 u38 38),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1398,(R (R Z5277 u38 38) u84 84),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6308,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,Z7350,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z646 79),(R Z4863 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1545,(R (R Z5623 u38 38) u124 124),Z1545,Z1545⟩,⟨Z2665,(R Z6564 u118 118),Z2665,Z2665⟩,⟨Z3649,Z7578,Z3649,Z3649⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R (R Z5012 u36 36) u38 38),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5780 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2947 113),Z6767,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,(R (R Z7761 u108 108) u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4356,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1285,(R (R Z5163 u38 38) u124 124),Z1285,Z1285⟩,⟨(R Z2240 u108 108),Z6027,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z7113 u74 74) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4696,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z5307 u84 84),Z1414,Z1414⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6411,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3488,(R (R Z7390 u108 108) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u70 Z711 70),(R Z4901 u124 124),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1630 u24 24),(R Z5679 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,Z7642,Z3703,Z3703⟩⟩,⟨⟨(R Z964 u84 84),Z5031,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,(R Z5804 u38 38),Z1920,Z1920⟩,⟨Z3009,Z6787,Z3009,Z3009⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4036,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z972 18),Z5044,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u110 (R u70 Z1959 70) 110),(R Z5810 u38 38),(R u110 (R u70 Z1959 70) 110),(R u110 (R u70 Z1959 70) 110)⟩,⟨(R u63 Z3023 63),Z6807,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4400,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z1293 18),Z5179,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2261,(R Z6120 u74 74),Z2261,Z2261⟩,⟨(R u127 Z3251 127),(R Z7119 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z471,Z4712,Z471,Z471⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5312 u84 84) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u113 Z2529 113),Z6428,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z7413,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),Z4915,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6612 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3725,Z7657,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,(R Z5068 u84 84),Z1064,Z1064⟩,⟨(R Z2028 u104 104),(R Z5837 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3088,(R Z6834 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u70 Z286 70),Z4510,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1327,(R (R Z5237 u36 36) u84 84),Z1327,Z1327⟩,⟨Z2341,(R Z6159 u74 74),Z2341,Z2341⟩,⟨(R u63 Z3269 63),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4757 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z5547 u36 36),Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6484,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,Z7441,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),(R Z4968 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5739 u96 96),Z1765,Z1765⟩,⟨(R u127 Z2849 127),(R Z6655 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R Z7692 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R Z5127 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),Z5914,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4558 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R (R Z5265 u84 84) u96 96),Z1382,Z1382⟩,⟨(R u110 Z2389 110),Z6272,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3328,Z7331,Z3328,Z3328⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4825,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1512,Z5581,Z1512,Z1512⟩,⟨(R u113 Z2621 113),Z6540,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,(R Z7466 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z785 79),Z4998,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1815,(R Z5763 u36 36),Z1815,Z1815⟩,⟨(R u49 Z2914 49),Z6708,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3832,(R Z7730 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z158,(R Z4238 u84 84),Z158,Z158⟩,⟨(R Z1259 u17 17),(R Z5149 u36 36),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2193,Z5992,Z2193,Z2193⟩,⟨(R u110 Z3213 110),(R Z7072 u74 74),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4634,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1403,(R (R Z5284 u38 38) u84 84),Z1403,Z1403⟩,⟨Z2454,Z6318,Z2454,Z2454⟩,⟨Z3432,(R Z7360 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),(R Z4868 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R (R Z5654 u38 38) u96 96),Z1553,Z1553⟩,⟨Z2679,(R Z6575 u104 104),Z2679,Z2679⟩,⟨Z3670,(R Z7590 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z924,(R Z5018 u36 36),Z924,Z924⟩,⟨(R Z1896 u38 38),(R Z5785 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),(R Z6772 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3876,(R (R Z7789 u108 108) u118 118),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4052,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z979,Z5048,Z979,Z979⟩,⟨Z1980,(R (R Z5814 u38 38) u124 124),Z1980,Z1980⟩,⟨(R u127 Z3056 127),Z6819,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4438,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u18 Z1299 18),(R Z5192 u124 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6128 u74 74),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3255 127),(R (R Z7123 u74 74) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4720,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1470,(R Z5510 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z6444 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3527,Z7424,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z732 15),(R Z4924 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5714 u36 36) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),(R Z6624 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3735,(R Z7665 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),(R Z5072 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,(R Z5858 u124 124),Z2040,Z2040⟩,⟨Z3095,(R Z6841 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u70 Z295 70),(R Z4524 u96 96),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z5245 u84 84) u124 124),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u110 Z2377 110),(R (R Z6164 u74 74) u118 118),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3273 63),Z7296,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z562,(R Z4770 u84 84),Z562,Z562⟩,⟨Z1499,(R Z5551 u38 38),Z1499,Z1499⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6495,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3591,(R Z7446 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z755 79),Z4973,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5749 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2859,(R Z6668 u118 118),Z2859,Z2859⟩,⟨Z3774,Z7702,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),Z5134,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),(R Z5934 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3175,(R Z6875 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),(R Z4576 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,(R (R Z5269 u36 36) u84 84),Z1389,Z1389⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6286 u118 118),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3355,(R Z7338 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4849 u36 36) u96 96),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1516,(R (R Z5599 u38 38) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R Z7473 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5003 u38 38) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1854,(R Z5767 u36 36),Z1854,Z1854⟩,⟨(R u49 Z2926 49),(R Z6733 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3848,(R Z7739 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4314,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1264,(R (R Z5155 u36 36) u124 124),Z1264,Z1264⟩,⟨Z2214,Z6008,Z2214,Z2214⟩,⟨(R u110 Z3222 110),(R Z7096 u74 74),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u1 Z408 1),Z4646,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R Z5299 u84 84),Z1407,Z1407⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6330 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3456,(R Z7375 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4874 u38 38) u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5661 u96 96) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6584 u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3691,(R (R Z7616 u104 104) u118 118),Z3691,Z3691⟩⟩,⟨⟨(R Z938 u17 17),(R Z5023 u38 38),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1901,(R Z5790 u38 38),Z1901,Z1901⟩,⟨Z2978,Z6780,Z2978,Z2978⟩,⟨Z3881,(R (R Z7821 u104 104) u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z986 18),Z5053,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1989,Z5825,Z1989,Z1989⟩,⟨(R u127 Z3063 127),(R Z6824 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4466,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1305 18),(R (R Z5224 u84 84) u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2318 u46 46),(R Z6136 u74 74),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3260 127),(R (R Z7130 u74 74) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4737,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R Z5534 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2538 113),Z6456,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,(R Z7429 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z743 79),(R Z4929 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5719 u38 38) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R Z6632 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R Z7672 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5105 u36 36),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5862 u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3127 63),Z6853,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4540 u96 96),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1366,(R Z5254 u84 84),Z1366,Z1366⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6236,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3298 127),(R Z7300 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z580,(R Z4778 u84 84),Z580,Z580⟩,⟨Z1503,(R Z5556 u38 38),Z1503,Z1503⟩,⟨(R u113 Z2575 113),Z6512,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3596,Z7452,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z761 15),Z4978,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,(R (R Z5753 u36 36) u38 38),Z1798,Z1798⟩,⟨Z2873,(R (R Z6682 u108 108) u118 118),Z2873,Z2873⟩,⟨Z3799,(R Z7710 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4210 u84 84) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1218 88),(R (R Z5138 u36 36) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5968,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3195,(R Z7053 u74 74),Z3195,Z3195⟩⟩,⟨⟨Z349,(R Z4590 u38 38),Z349,Z349⟩,⟨Z1394,(R (R Z5274 u36 36) u84 84),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6298,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z7346 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),(R Z4858 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1520 22),(R Z5613 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2636 113),Z6560,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,Z7567,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5009 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1867 u104 104),(R (R Z5777 u36 36) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6745 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,(R Z7751 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z182,(R Z4334 u38 38),Z182,Z182⟩,⟨Z1273,(R Z5160 u38 38),Z1273,Z1273⟩,⟨(R Z2236 u108 108),Z6020,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3235 63),(R Z7106 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4688 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z5303 u84 84),Z1411,Z1411⟩,⟨(R u49 Z2515 49),Z6404,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z7382 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u70 Z705 70),Z4891,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1627 u24 24),(R Z5668 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),(R Z6595 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3697,(R Z7638 u108 108),Z3697,Z3697⟩⟩,⟨⟨(R Z943 u17 17),(R (R Z5027 u38 38) u124 124),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1913,(R (R Z5794 u38 38) u124 124),Z1913,Z1913⟩,⟨Z2998,Z6784,Z2998,Z2998⟩,⟨Z3923,(R (R Z7832 u104 104) u118 118),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4088 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1025 22),(R (R Z5063 u36 36) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2016,(R Z5830 u124 124),Z2016,Z2016⟩,⟨Z3079,Z6830,Z3079,Z3079⟩⟩,⟨⟨(R u70 Z275 70),Z4482,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1311,(R Z5229 u84 84),Z1311,Z1311⟩,⟨(R u110 Z2327 110),(R (R Z6144 u74 74) u104 104),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3265 63),(R (R Z7143 u74 74) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4745,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,(R Z5541 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6470,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3561,Z7435,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z747 79),(R Z4934 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1752 106),(R (R (R Z5723 u38 38) u96 96) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2840 127),(R (R Z6646 u104 104) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R Z7681 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4154 u38 38),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R Z5113 u124 124),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨Z2095,Z5874,Z2095,Z2095⟩,⟨(R u127 Z3151 127),Z6860,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4550 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1375,(R (R Z5260 u84 84) u96 96),Z1375,Z1375⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6256,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3320,Z7306,Z3320,Z3320⟩⟩,⟨⟨Z590,(R Z4816 u36 36),Z590,Z590⟩,⟨(R u22 Z1508 22),Z5562,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2597 49),(R Z6528 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,Z7458,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z765 15),(R Z4989 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1809,(R (R Z5758 u36 36) u38 38),Z1809,Z1809⟩,⟨(R u88 Z2892 88),(R Z6688 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3823,(R Z7717 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4222 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5145 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5984,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R Z3202 u46 46),(R (R Z7066 u74 74) u118 118),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4610 u38 38),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1399,(R (R Z5279 u38 38) u84 84),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6310,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3413,(R Z7351 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z647 79),(R Z4864 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5639,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2668 u36 36),Z6566,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R Z5013 u36 36),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1871,(R (R Z5781 u36 36) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2952 113),Z6768,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,(R Z7766 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4366,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1286,(R Z5164 u38 38),Z1286,Z1286⟩,⟨Z2241,Z6028,Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R Z7115 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4698,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1417,(R (R Z5308 u84 84) u124 124),Z1417,Z1417⟩,⟨(R u113 Z2525 113),Z6412,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R Z7395 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u110 (R u70 Z712 70) 110),(R Z4904 u84 84),(R u110 (R u70 Z712 70) 110),(R u110 (R u70 Z712 70) 110)⟩,⟨(R Z1631 u24 24),Z5694,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6603 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,(R Z7645 u104 104),Z3704,Z3704⟩⟩,⟨⟨(R Z965 u84 84),Z5032,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1922,(R (R Z5805 u38 38) u124 124),Z1922,Z1922⟩,⟨(R u106 Z3010 106),(R Z6788 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4006 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29881 ok29881)
