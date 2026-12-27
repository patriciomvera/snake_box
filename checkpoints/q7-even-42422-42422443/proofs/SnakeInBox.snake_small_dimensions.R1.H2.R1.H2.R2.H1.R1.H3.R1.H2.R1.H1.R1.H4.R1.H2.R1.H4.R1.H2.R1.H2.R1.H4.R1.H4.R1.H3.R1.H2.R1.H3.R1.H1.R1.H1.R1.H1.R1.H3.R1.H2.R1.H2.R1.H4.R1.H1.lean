import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s31099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 8707628905994274553894) (lf 57349)) (node (lf 57727112241161) (lf 1135043458626453624) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755211) (lf 136347495596072) (lf 6241755211) (lf 6241755211)) (node (lf 7449960495) (lf 990902981514461258) (lf 7449960495) (lf 7449960495))) (node (node (lf 900799099506311300) (lf 878301992559493136) (lf 9002839868166017318962) (lf 900799099506311300)) (node (lf 33538661834773) (lf 8043699229632225706000) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 7600923349557583544374) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 8117369107938839773192) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 1062964968028782652) (lf 46732801155093)) (node (lf 136351858475188) (lf 981894675969933336) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733439131) (lf 963883575726997582) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 882796790993436684) (lf 1056879) (lf 1056879))) (node (node (lf 120957017759898) (lf 927841589735833654) (lf 1098999263142936668) (lf 120957017759898)) (node (lf 97926681115943859833552900) (lf 8043699236229295472668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1004413778718703654) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 120953259130892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3473761) (lf 7453367402570055188518) (lf 1204363)) (node (lf 352269) (lf 702640712344371216) (lf 352269) (lf 352269)) (node (lf 130305886871749) (lf 927837186387722286) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 666607512983797768) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143932939) (lf 1116999919636250640) (lf 101162049568824) (lf 42333143932939)) (node (lf 134702591025301) (lf 918820090991050776) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 9298059835337991585850) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 945830694041911304) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838659603) (lf 109962102112296) (lf 1062957271447289924) (lf 5838659603)) (node (lf 4362575931) (lf 138546787287064) (lf 4362575931) (lf 4362575931)) (node (lf 8389369947) (lf 122604673794056) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 882803388063301644) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 107214866645050) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 1116988373152940072) (lf 1646665) (lf 1646665)) (node (lf 827461) (lf 1004403883919212594) (lf 827461) (lf 827461)) (node (lf 3408175) (lf 6789203541226405904404) (lf 3408175) (lf 3408175)))) (node (node (node (lf 565253) (lf 3309941) (lf 7748434245155675324458) (lf 565253)) (node (lf 16040452267) (lf 7600842263873569800208) (lf 16040452267) (lf 16040452267)) (node (lf 130856783569038) (lf 9297996781644673400884) (lf 130856783569038) (lf 130856783569038)) (node (lf 66528306045013) (lf 6567707497755597504520) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222791) (lf 109962102112280) (lf 909828286778523704) (lf 11745222791)) (node (lf 100617327796375) (lf 918829986595848216) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 9150512907644345892928) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255332443) (lf 1062924286098456584) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 819750800632234030) (lf 8707854102468317904964) (lf 1269787)) (node (lf 8389107765) (lf 1134992876326158364) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556701) (lf 12818284556) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 118753161871372) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 981891934036115520) (lf 270353) (lf 270353)) (node (lf 5973286921) (lf 900822184887795752) (lf 5973286921) (lf 5973286921)) (node (lf 13282128667113555558440) (lf 1004421476508172344) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 990873288056471572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541666164743) (lf 3383707) (lf 1098971775351881770) (lf 22541666164743)) (node (lf 11289920815357093109778) (lf 9297996761853464100880) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102158438020456222141603906) (lf 7896125296833490157620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513076) (lf 7969741112153366380552) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570453523) (lf 783715955829489692) (lf 972885277557686332) (lf 5570453523)) (node (lf 66524279136281) (lf 963870381587218456) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564376776) (lf 1117002666804412488) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658419804) (lf 1062924286098735112) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944730714125) (lf 837768497676632116) (lf 8707836091368343273546) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 9150422815860589019164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 761889) (lf 1004403881905946644) (lf 761889) (lf 761889)) (node (lf 3375377) (lf 134148203790348) (lf 3375377) (lf 3375377))) (node (node (lf 30239321546759) (lf 1135019269370642508) (lf 30239321546759) (lf 30239321546759)) (node (lf 58829979607051) (lf 109956800512040) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250155) (lf 1004413780731969604) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 909808495569223700) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 7231952430489609371686) (lf 155655)) (node (lf 1400875) (lf 864770297587499024) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1135026961187029032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 1099000918181838922) (lf 1958095) (lf 1958095))) (node (node (lf 1138699) (lf 900809545336029200) (lf 990889780730888242) (lf 1138699)) (node (lf 64324987412501) (lf 7896134284241535614992) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076869) (lf 918834385179476022) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528440393833) (lf 7231952413996934955016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371454885892) (lf 1134996726765027356) (lf 1062968266563715132) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 112155823800344) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1117010363385823316) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899582) (lf 1062940778772611084) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 270359) (lf 981884785264377910) (lf 270359) (lf 270359)) (node (lf 125907840311429) (lf 8043708243428550230044) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 1062954526560845862) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 134148204068876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3162467) (lf 91266445000742) (lf 1597587)) (node (lf 7315218445) (lf 810727101253877776) (lf 7315218445) (lf 7315218445)) (node (lf 120960038027460) (lf 1135002771931168814) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 828737101985054728) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000833945388945089052676) (lf 107212852920344) (lf 7453367412465659838520) (lf 81000833945388945089052676)) (node (lf 134152566751380) (lf 98959536488472) (lf 134152566751380) (lf 134152566751380)) (node (lf 12618104419557713788950) (lf 9298086856935755857978) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956283577) (lf 1098953083654209544) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 113260637044776) (lf 8117477227315245695044) (lf 12282159239)) (node (lf 33539064504349) (lf 1135043453861691416) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 1004421473286946824) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 101159767834636) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 981891933633462330) (lf 1564815) (lf 1564815)) (node (lf 5973286983) (lf 900818886352863272) (lf 5973286983) (lf 5973286983)) (node (lf 134156258156740) (lf 1004418177570586674) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162419) (lf 7969795161945964691476) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 7969822195638356869162) (lf 2617319431)) (node (lf 131403384971407) (lf 7527082309176361648144) (lf 131403384971407) (lf 131403384971407)) (node (lf 647241) (lf 864790090139303988) (lf 647241) (lf 647241)) (node (lf 112434676557187077582389300) (lf 666607516339306504) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 113260637044760) (lf 9002956965054864048184) (lf 1187857)) (node (lf 9076653869361651826838) (lf 900818886352863256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 1135012667535818816) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599019) (lf 909801898499457032) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 864786796906020910) (lf 9003074065242245660740) (lf 85232590957988797898440714)) (node (lf 516155) (lf 7084360458003596869660) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 14965850124) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 134148203708428) (lf 3285391) (lf 3285391))) (node (node (lf 12953329809) (lf 927851485340483656) (lf 12953329809) (lf 12953329809)) (node (lf 14497161412) (lf 1116994970222805032) (lf 14497161412) (lf 14497161412)) (node (lf 1925227) (lf 122608700391484) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 882786895523250196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 95668450910254) (lf 8707746001783609655338) (lf 40133852274697)) (node (lf 133603213615283) (lf 864770298930003984) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410953375891) (lf 927840484922605620) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748852) (lf 9002758780282980319240) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 1098986069003108412) (lf 14161191059)) (node (lf 31339638497305) (lf 102260219002904) (lf 31339638497305) (lf 31339638497305)) (node (lf 16644776136) (lf 927853679062138956) (lf 16644776136) (lf 16644776136)) (node (lf 114852675792886373586534460) (lf 828743699054886924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 963869287243235380) (lf 1062960569982451786) (lf 51131384569877)) (node (lf 565315) (lf 7600923335263932383260) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1004413777510744084) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 111057654333452) (lf 3178773) (lf 3178773))) (node (node (lf 127005875364007) (lf 981897981551394894) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 1135017065582231592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389501035) (lf 107764958167108) (lf 8389501035) (lf 8389501035)) (node (lf 3162443) (lf 945837292588253204) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 8707691956389057855526) (lf 1138821)) (node (lf 7181131819) (lf 1116971880478343184) (lf 7181131819) (lf 7181131819)) (node (lf 5167947789) (lf 810743596075876398) (lf 5167947789) (lf 5167947789)) (node (lf 16040911055) (lf 1099000918718709842) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 927831143100301328) (lf 9002983983354093436978) (lf 5033517067)) (node (lf 64325255864341) (lf 963849490866536464) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 963870381587464246) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621122617) (lf 7969822176946659196936) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 810733704834072708) (lf 98966985670696) (lf 1098999263142838332) (lf 810733704834072708)) (node (lf 102816351084699) (lf 1135019264605519896) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 9298276023513268551766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 909820588183601164) (lf 2105567) (lf 2105567))) (node (node (lf 10551816850932691550222) (lf 864793393975787578) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1026930679425286276) (lf 1116978477548601372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 105014769451050) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 7231871355800711905300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 945847188192903206) (lf 1409359877)) (node (lf 7315365901) (lf 918813493921382416) (lf 7315365901) (lf 7315365901)) (node (lf 1695823) (lf 819754093865517108) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 909801896485683208) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 107214061027352) (lf 8707746009480191049784) (lf 5301723147)) (node (lf 93696104730989123407855654) (lf 109955994943512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 900825484228100160) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315284664) (lf 8117450172732132589576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 117660831105064) (lf 7969939303522319876164) (lf 31337759285257)) (node (lf 68723570860061) (lf 837755296490520604) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241820749) (lf 1099000913752653832) (lf 6241820749) (lf 6241820749)) (node (lf 8658034753) (lf 990893079265738764) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 1135014320964337722) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964745) (lf 963869282075574312) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 828743699994705940) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 9002839863767970807850) (lf 4765048839)) (node (lf 1433745) (lf 9150395787665754980368) (lf 1433745) (lf 1433745)) (node (lf 630801) (lf 7600959377255090946100) (lf 630801) (lf 630801)) (node (lf 139104933028083) (lf 666607518621007880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 117658683621400) (lf 990893080071340088) (lf 9731956873)) (node (lf 31339772813353) (lf 963869282075574296) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 8043699260418551283784) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 8117513223126915891208) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 107214061338670) (lf 118754235842630) (lf 14698127515)) (node (lf 1564859) (lf 7896017197248293535772) (lf 1564859) (lf 1564859)) (node (lf 138553297944732) (lf 122610042732556) (lf 138553297944732) (lf 138553297944732)) (node (lf 3350935) (lf 972885277557686284) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 1117002671837872200) (lf 1466531) (lf 1466531)) (node (lf 118760746287240) (lf 927847081589604392) (lf 118760746287240) (lf 118760746287240)) (node (lf 7181262891) (lf 122609640030268) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 882786897804951572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 878287698908119056) (lf 8707773023381373927466) (lf 79791760605864921497911300)) (node (lf 8929043885775664726162) (lf 7600959357463881646096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 963869282075836468) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 7231889363602151653384) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 900809546141335580) (lf 129749620408380) (lf 14161240211)) (node (lf 66524816023593) (lf 927847081589604376) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278171) (lf 9298086866831360507980) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653533) (lf 972858889278226444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 1116991674574110772) (lf 990907373722501202) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 9298023790048298139676) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 990907372917112844) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981531652258) (lf 117660831105108) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221707) (lf 1117004865827602472) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127639757) (lf 122609103093830) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178833) (lf 990873288862040084) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 972868784883204134) (lf 1138823)) (node (lf 1053937981793255562) (lf 6862891436130552741904) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468997) (lf 7527172397661583638574) (lf 59929625468997) (lf 59929625468997)) (node (lf 2105581) (lf 1099000919121363032) (lf 2105581) (lf 2105581))) (node (node (lf 13624369291) (lf 963877532305375248) (lf 909828284765143096) (lf 13624369291)) (node (lf 7852171285) (lf 9298140877041540218896) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045589) (lf 864793388674187322) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024345) (lf 9002839845076273135624) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 98966516703364) (lf 102265520603176) (lf 945863679390826564) (lf 98966516703364)) (node (lf 1126004372998078634) (lf 1135020364117164056) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956382669815962) (lf 122609640030271) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 93465468026892) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 918841538850160698) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 810743593928343592) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 105014769532970) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 9002758786880050085908) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3285391) (lf 1062940778773151782) (lf 106501)) (node (lf 11142328850567594852366) (lf 981863889644093456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302181903) (lf 7379535397975390371892) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056519836713138) (lf 1062924286097981448) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 107214597963800) (lf 101162049650744) (lf 9731956871)) (node (lf 101717107957911) (lf 117653515862040) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568621101206) (lf 918839882737614912) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153058410180837560) (lf 909801896486158344) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84628054252200188107210772) (lf 136352529055784) (lf 8117540277710028996676) (lf 84628054252200188107210772)) (node (lf 4362575901) (lf 927827290380107804) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 122606955347980) (lf 6241755165) (lf 6241755165)) (node (lf 17249050817) (lf 107756703416332) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797329) (lf 927847087293972544) (lf 2214797329) (lf 2214797329)) (node (lf 4899512329) (lf 900819985864507432) (lf 4899512329) (lf 4899512329)) (node (lf 66527500754985) (lf 1004410481391730744) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522871) (lf 882786895388966932) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 972870983906459690) (lf 11208351879)) (node (lf 32439284441139) (lf 819734302656217104) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 9150485879449511854132) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 6789149491433807593480) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1812111379) (lf 138549404860440) (lf 1098979471933636664) (lf 1812111379)) (node (lf 35737953558553) (lf 864791188308672536) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 8043708267617806041160) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 8707836055084459556872) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 1135002774548742190) (lf 7969939306820854759498) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 7527091322972686172188) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827031) (lf 129755190755340) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 1098986069003108364) (lf 3326217) (lf 3326217))) (node (node (lf 827445) (lf 112163272949836) (lf 827445) (lf 827445)) (node (lf 58829979623499) (lf 1116998268757737512) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726059) (lf 14966128700) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 1098959680724058132) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110510650499207) (lf 878297594512916496) (lf 1062942977796407338) (lf 110510650499207)) (node (lf 3825639475) (lf 9298059812248247402512) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610195) (lf 9150566944242804670516) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130743) (lf 8707628889501600137224) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074131) (lf 918841536836894748) (lf 111057654333500) (lf 46730922074131)) (node (lf 136901614297269) (lf 918844280247222296) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191374874) (lf 1135019264605585484) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153060609606975708) (lf 1098959680723648524) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 837769597188259894) (lf 8707854113463434182744) (lf 121506840682645)) (node (lf 97926681115943860034904130) (lf 9298059818845317169180) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1004403883113906214) (lf 1925351) (lf 1925351)) (node (lf 3326235) (lf 990910671452045324) (lf 3326235) (lf 3326235))) (node (node (lf 3825541159) (lf 981902379597906006) (lf 3825541159) (lf 3825541159)) (node (lf 8634058123378647646346) (lf 1117005965339246632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127590605) (lf 134148203790399) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342673) (lf 1098959680724336660) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 6789203551122010554406) (lf 90117)) (node (lf 3825541129) (lf 702640708586242064) (lf 3825541129) (lf 3825541129)) (node (lf 7315497035) (lf 138546787287080) (lf 7315497035) (lf 7315497035)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 109960357789828) (lf 837759150552727568) (lf 97861232984114) (lf 109960357789828)) (node (lf 64325524299827) (lf 9150503874056812068880) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9150449851752004452406) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 801715507442368520) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 981874339434151964) (lf 1098993765584617532) (lf 46732801187861)) (node (lf 136352328261814) (lf 1117002666804314136) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003542139083) (lf 981897974504915022) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 909818389160312844) (lf 1007735) (lf 1007735))) (node (node (lf 120956816408724) (lf 927848737836482614) (lf 1099008059235991656) (lf 120956816408724)) (node (lf 125907840344261) (lf 9150503880653881835548) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1004418176765280294) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 1062970465587003404) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3490145) (lf 7748515307749944885286) (lf 1335435)) (node (lf 892971) (lf 8043483056850111528976) (lf 892971) (lf 892971)) (node (lf 130306960629963) (lf 963865983540953134) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255332435) (lf 747672307484426248) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946296333) (lf 1134996725959720976) (lf 1062950674377441336) (lf 1946296333)) (node (lf 101167217918100) (lf 85767544340504) (lf 101167217918100) (lf 101167217918100)) (node (lf 65426781003847) (lf 7600977394952135344186) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 990866690986704904) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 109964249595944) (lf 1098986069003124804) (lf 5838921751)) (node (lf 35738222026781) (lf 1117010363385823256) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869853) (lf 1004410478170505224) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 97863514603532) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 963872585778118714) (lf 1826971) (lf 1826971)) (node (lf 4899528773) (lf 819754091852234792) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 122607492366386) (lf 16443613413) (lf 16443613413)) (node (lf 3440943) (lf 801722101559345172) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 9002812842170206535722) (lf 10000343173)) (node (lf 11745419407) (lf 783705505637187600) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 7379562419573154644020) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 6789068426640514777096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706439) (lf 109964249595928) (lf 8707773031077955321912) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 95663149137944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 9298086860234290741312) (lf 5973401673) (lf 5973401673)) (node (lf 8255266907) (lf 1098953083654291464) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959660571) (lf 878301994572759086) (lf 9003002007648207601732) (lf 3959660571)) (node (lf 68723570810909) (lf 7527055294175667142684) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 14965768204) (lf 68725718491165) (lf 68725718491165)) (node (lf 3187075) (lf 120952453562380) (lf 3187075) (lf 3187075))) (node (node (lf 532513) (lf 1116999922857476160) (lf 532513) (lf 532513)) (node (lf 7047028745) (lf 918836583665713192) (lf 7047028745) (lf 7047028745)) (node (lf 108807751456828358694338600) (lf 1004423675531460664) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 81370840268820) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852209159) (lf 3408255) (lf 882798990151155754) (lf 40133852209159)) (node (lf 102816619602099) (lf 7379562399781945344016) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 8043699249423435006004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863540) (lf 8117315064743311228936) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 990899676335603772) (lf 10134659219)) (node (lf 35737953542185) (lf 1116992771199516696) (lf 35737953542185) (lf 35737953542185)) (node (lf 16644776150) (lf 1135017065582329928) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658419772) (lf 1098953083654569992) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18143888187405) (lf 900827139937992756) (lf 9002983996548232970314) (lf 18143888187405)) (node (lf 12953526433) (lf 9297996768450533867548) (lf 12953526433) (lf 12953526433)) (node (lf 1585337443753328672) (lf 122605479100436) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3440913) (lf 945866977925742604) (lf 3440913) (lf 3440913))) (node (node (lf 56628540153895) (lf 113262784577614) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 963880277192015912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 9002920916466635718676) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 7969822193439333613606) (lf 155659)) (node (lf 3959808043) (lf 918813493921251344) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 1135043453861691432) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958063) (lf 1004421478253002834) (lf 1958063) (lf 1958063))) (node (node (lf 2885787659) (lf 900827137522073616) (lf 97863514685490) (lf 2885787659)) (node (lf 4094107701) (lf 8043708236831480463376) (lf 4094107701) (lf 4094107701)) (node (lf 64327672078421) (lf 9150503894947532996662) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393785) (lf 828737102924939272) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 83418980840616371656237060) (lf 1135014318951071772) (lf 1098997064119550012) (lf 83418980840616371656237060)) (node (lf 67624059232307) (lf 963882476215304216) (lf 67624059232307) (lf 67624059232307)) (node (lf 120410684874907) (lf 1117012562409111636) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 93462515236876) (lf 2105595) (lf 2105595))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 1026932878649893058) (lf 9298086840443081441308) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1597603) (lf 1062972118746890278) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 1099008059235991564) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 1062940778772873254) (lf 7158066364012550996100)) (node (lf 499725) (lf 819734300642836496) (lf 499725) (lf 499725)) (node (lf 129756131049668) (lf 7084369478396991160372) (lf 129756131049668) (lf 129756131049668)) (node (lf 16443662547) (lf 74770817318920) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 10939072536) (lf 7748515317645549535288) (lf 1171471)) (node (lf 134152768102548) (lf 100059182333976) (lf 134152768102548) (lf 134152768102548)) (node (lf 12618104419557713690646) (lf 9298276008120105762874) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905641107641) (lf 882780298453483528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429642887) (lf 113262784528424) (lf 909834883848290372) (lf 14429642887)) (node (lf 68723570860085) (lf 783712100156768284) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 990866690986729480) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056893) (lf 909828284765110284) (lf 1056893) (lf 1056893))) (node (node (lf 1826959) (lf 1116994973108994106) (lf 1826959) (lf 1826959)) (node (lf 7047028807) (lf 918833285130780712) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 1004421476105519154) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 9002812830075578630164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 8117396148228301717546) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 7600869285471334072336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302198289) (lf 7896071253637961613364) (lf 5302198289) (lf 5302198289)) (node (lf 112434528969722038816768052) (lf 7453151213295266594824) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973577) (lf 113262784528408) (lf 8117540271112959230008) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 918833285130780696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 9298276011418640646208) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599003) (lf 8707773004689676255240) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 900827139535339566) (lf 945866977925742662) (lf 10537361555)) (node (lf 516151) (lf 7527082315773431414812) (lf 516151) (lf 516151)) (node (lf 139103053652125) (lf 111063492804620) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293443) (lf 107756837699596) (lf 3293443) (lf 3293443))) (node (node (lf 105563922071696) (lf 927851487487967304) (lf 105563922071696) (lf 105563922071696)) (node (lf 118760746287240) (lf 1135009369000722472) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742795) (lf 12818366524) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 7748515297854340235284) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926016521) (lf 89619861536784) (lf 93465468256298) (lf 40134926016521)) (node (lf 133603213631667) (lf 9150449830861283524624) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 8043708256622689763380) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 6567806576947399835656) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 118753161953340) (lf 12013723795)) (node (lf 66524279119913) (lf 1135009369000722456) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 7896134317226884448332) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 81367887151116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 963877534721294388) (lf 1098989367538286666) (lf 51131384569869)) (node (lf 581699) (lf 864776895999770652) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1004418175557320724) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 1062960569982205964) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427527) (lf 1117005968225271886) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 927853678659469352) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389501005) (lf 1062957277017636932) (lf 8389501005) (lf 8389501005)) (node (lf 3195211) (lf 9002956945263654748180) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 9002839861568947552294) (lf 1204357)) (node (lf 129204361715851) (lf 1134986279256260624) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315628109) (lf 9150395804158429397038) (lf 7315628109) (lf 7315628109)) (node (lf 16040911023) (lf 1004423677678944344) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 927848735286345744) (lf 9003001997752602951730) (lf 11476787339)) (node (lf 4094074901) (lf 981863889644453904) (lf 4094074901) (lf 4094074901)) (node (lf 64327403610133) (lf 7379562422871689527354) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 8117396129536604045320) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 107214463729704) (lf 129749620686908) (lf 85771907383428)) (node (lf 138001260109995) (lf 113255335444504) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 122605479125012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 945849385739436044) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 878307492936286266) (lf 1319067) (lf 1319067)) (node (lf 1026932878448541828) (lf 1134992876326518812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 122606955495466) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 7748380189865518874644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73733) (lf 3211625) (lf 9002956955159259398182) (lf 73733)) (node (lf 1351139265865924620) (lf 927820693310341136) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 5302214727) (lf 7896026217641687826484) (lf 5302214727) (lf 5302214727)) (node (lf 16846315731) (lf 972852292208394248) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 98966985670680) (lf 9002893914660080746552) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 112155286634520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568621101266) (lf 9150485886046581620800) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812229816) (lf 882780300735184904) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 119857706909736) (lf 8117513256112264724548) (lf 48929945329673)) (node (lf 4362575925) (lf 864776894657396764) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 122605478772748) (lf 8389369941) (lf 8389369941)) (node (lf 1056833) (lf 101162049536012) (lf 1056833) (lf 1056833))) (node (node (lf 2214830097) (lf 900827140743299136) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 1116991671687872552) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 101159298105400) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 7748461254658811691028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 882798990016872490) (lf 9597689991)) (node (lf 1581201) (lf 9297969740255699828752) (lf 1581201) (lf 1581201)) (node (lf 598033) (lf 900818887158333492) (lf 598033) (lf 598033)) (node (lf 136905641320629) (lf 8707529810309797806088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805715081) (lf 117660831105048) (lf 8707854095871248138296) (lf 10805715081)) (node (lf 31339772813337) (lf 981883680853491736) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865689) (lf 9150503904843137646664) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250203) (lf 945830695518486536) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 963877534318641198) (lf 1062970465587003462) (lf 12550627475)) (node (lf 1564855) (lf 8043591149838238384156) (lf 1564855) (lf 1564855)) (node (lf 1135028616763637916) (lf 122610311200780) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178761) (lf 990899676335603724) (lf 3178761) (lf 3178761))) (node (node (lf 434217) (lf 1135017068199903304) (lf 434217) (lf 434217)) (node (lf 1663051) (lf 105558753935400) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 122610042732604) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 9002893894868871446548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869319544422404) (lf 89619861667856) (lf 8707836073776157229098) (lf 79791760605869319544422404)) (node (lf 8929061900174174208146) (lf 900799095949033488) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 981883680853753908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 7453250292487068925960) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 134148203790396) (lf 14161436819)) (node (lf 66524816023577) (lf 105558753935384) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978123) (lf 963882476215369804) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664527069) (lf 990873288056143884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663780156267462668) (lf 1116999922052169780) (lf 9003002015344788996178) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 7527172387765978988572) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 860280998456541222) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 115455700910092) (lf 3424537) (lf 3424537))) (node (node (lf 1035923583015338118) (lf 119859854393428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456770) (lf 1135019264605519912) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980484325) (lf 122609640030278) (lf 16980484325) (lf 16980484325)) (node (lf 3211601) (lf 8707854076080038838292) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 990883183661121574) (lf 1204359)) (node (lf 1053944578863022218) (lf 7084252365015470014480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 900815588623450158) (lf 51132458639373) (lf 51132458639373)) (node (lf 17181819116) (lf 1062972122370768988) (lf 17181819116) (lf 17181819116))) (node (node (lf 13624500363) (lf 981874338628845584) (lf 945857082320977976) (lf 13624500363)) (node (lf 101716973740181) (lf 85764591550488) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 9150449853951027707962) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 882780298319200264) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 107214866432040) (lf 972885277557702724) (lf 1237015)) (node (lf 1126004372998078618) (lf 117653516222488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 122604673400840) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 1062942977795899404) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 927843788759089210) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 900815587817930792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 893029) (lf 1004421475568648234) (lf 893029) (lf 893029)) (node (lf 3326247) (lf 765693304540315668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 1098969576328986662) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 1116971880478474256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130856783569098) (lf 7527109350565335220276) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007157) (lf 1098953083653816328) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 102265520603160) (lf 1062950674377523256) (lf 13892722831)) (node (lf 135802102669491) (lf 119852807553048) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 9150503900445091135552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 972852292208869384) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 138549404860456) (lf 972885278631592004) (lf 84628054252196339615170568)) (node (lf 8389140541) (lf 85767544438812) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 122607492284428) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 4698112012) (lf 2105593) (lf 2105593))) (node (node (lf 4362346521) (lf 927848738507571264) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745221) (lf 918834384642424872) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 1004413779926663224) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 81368558567444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 990885382684377130) (lf 11208417415)) (node (lf 32439284424723) (lf 9297978747454954586128) (lf 32439284424723) (lf 32439284424723)) (node (lf 63227757764691) (lf 9298059832039456702516) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205941) (lf 747672308961034248) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 138551552344088) (lf 107756837699644) (lf 3422724115)) (node (lf 66524816023607) (lf 900819985864507416) (lf 66524816023607) (lf 66524816023607)) (node (lf 103972048106303450790821912) (lf 9150512912042392404040) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2072701) (lf 990866691792273416) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1135014320159031342) (lf 8117513259410799607882) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 7084387479601361141788) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827023) (lf 129757338238988) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 118753161953292) (lf 3195149) (lf 3195149))) (node (node (lf 1315106070263562244) (lf 963882483530252364) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 50032947060747) (lf 1135012667535654952) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943819) (lf 129757338239036) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 7748542319452104507412) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110510650499205) (lf 810737552788455440) (lf 1098971775352242218) (lf 110510650499205)) (node (lf 31339638579221) (lf 7600977371862391160848) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 9298140896832749518900) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 9002776794681489833992) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 927831143905607708) (lf 1062960569982206012) (lf 29139004465171)) (node (lf 136902151184567) (lf 927851479636181016) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696388745191309338) (lf 9150548943038434689100) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606910172) (lf 765703198936973324) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 87971467575444) (lf 878304194132918326) (lf 9003002018643323879512) (lf 87971467575444)) (node (lf 97926090784102505085681668) (lf 7600977378459460927516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 105014501015590) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 118754235842572) (lf 3375389) (lf 3375389))) (node (node (lf 2751782921) (lf 1135024766928781398) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 1135020364117164072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135037413930598604) (lf 134155384815686) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162451) (lf 6789167522324991524902) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 801731997163995174) (lf 548869)) (node (lf 7046897705) (lf 79167521751056) (lf 7046897705) (lf 7046897705)) (node (lf 5167996941) (lf 1135024762163740712) (lf 5167996941) (lf 5167996941)) (node (lf 1958123) (lf 1062972121162809418) (lf 1958123) (lf 1958123))) (node (node (lf 109960827576454) (lf 864780748316999696) (lf 909824986230259762) (lf 109960827576454)) (node (lf 3557187605) (lf 9298077826646756917264) (lf 3557187605) (lf 3557187605)) (node (lf 46734814781461) (lf 7527172402059630149686) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 9002812823478508863496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83418980732527781374738436) (lf 981891931620196380) (lf 990910671452045372) (lf 83418980732527781374738436)) (node (lf 136352328261812) (lf 1135017065582231576) (lf 136352328261812) (lf 136352328261812)) (node (lf 121510733373595) (lf 9298140911126400680014) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 972868784883023884) (lf 1007727) (lf 1007727))) (node (node (lf 120957017759892) (lf 107214598209590) (lf 120957017759892) (lf 120957017759892)) (node (lf 112713432342661) (lf 9298077833243826683932) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1004421475300212774) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 1098999263142838284) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3514795) (lf 882796793409601574) (lf 1597579)) (node (lf 4093992973) (lf 9297861653864642740240) (lf 4093992973) (lf 4093992973)) (node (lf 130306960629957) (lf 981880382318870574) (lf 130306960629957) (lf 130306960629957)) (node (lf 7718199347) (lf 765686706262343688) (lf 7718199347) (lf 7718199347))) (node (node (lf 5167521805) (lf 1135014318145765392) (lf 1098979471933276216) (lf 5167521805)) (node (lf 134152768102578) (lf 981870486713761816) (lf 134152768102578) (lf 134152768102578)) (node (lf 47834326425623) (lf 918836584202731578) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 74773770502152) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 112161125400616) (lf 7748542345840383574084) (lf 12282159251)) (node (lf 68723839311931) (lf 1135024762163740696) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294605) (lf 1004413776705437704) (lf 51133398294605) (lf 51133398294605)) (node (lf 1958079) (lf 101159096745996) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 963877535123947578) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 837768490630152232) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1004410480989077554) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 7231925398996240449556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 828755793951522858) (lf 13221568645)) (node (lf 16040452263) (lf 7084360451406527102992) (lf 16040452263) (lf 16040452263)) (node (lf 647245) (lf 7527136372163099492404) (lf 647245) (lf 647245)) (node (lf 68727329169461) (lf 666607515668217864) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 112161125400600) (lf 9002920936257845018680) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 819754091852234776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 981890277923520576) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 7748542312855034740744) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 1062957271447568452) (lf 6107144219)) (node (lf 8389107741) (lf 783712102706954268) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766861) (lf 122608700391436) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 6979813388) (lf 3195139) (lf 3195139))) (node (node (lf 10805813393) (lf 1135012670153392192) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745161) (lf 102260219002920) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757367775272) (lf 105015709335608) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3350935) (lf 1062930883168141332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 7969876238833885413418) (lf 13745036271621)) (node (lf 100617462112403) (lf 7527136352371890192400) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 9150503893848021368884) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498612) (lf 747672311913824264) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10403094675) (lf 878300893853155356) (lf 107759119401020) (lf 10403094675)) (node (lf 35737953542169) (lf 864793387331960856) (lf 35737953542169) (lf 35737953542169)) (node (lf 136354006221000) (lf 8043744296414825070664) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658288700) (lf 9003074032256896827400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 927848737702264884) (lf 8707854105766852788298) (lf 33537050976269)) (node (lf 17248559289) (lf 7379562406379015110684) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 1004410478975811604) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 972888576092618764) (lf 3457297) (lf 3457297))) (node (node (lf 10847144907794660253702) (lf 963883580894396494) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291179273090748661770) (lf 981894675969933352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 1004421477313478724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 7969939277134040809492) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 9518817189505810874372) (lf 3539287) (lf 8117396146029278461990) (lf 9518817189505810874372)) (node (lf 7181033515) (lf 79170474541072) (lf 7181033515) (lf 7181033515)) (node (lf 6241755205) (lf 7379508373079091216430) (lf 6241755205) (lf 6241755205)) (node (lf 16040943823) (lf 1004423677276291154) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 918823943845543952) (lf 1098976173398392882) (lf 5033271307)) (node (lf 3825639445) (lf 9150512881256066826256) (lf 3825639445) (lf 3825639445)) (node (lf 51133264076821) (lf 927841584434233398) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528440295513) (lf 7453313342881852227592) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516339626131) (lf 95668450738216) (lf 120953259130940) (lf 99516339626131)) (node (lf 67624059232299) (lf 981896874993221656) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855771) (lf 1135026961187029076) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 882798990016725004) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 1135007172595253302) (lf 221199) (lf 221199)) (node (lf 918844288368394372) (lf 963856087936303132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8929278100447367282850) (lf 1099000915765919782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 6789149498030877360148) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3260771) (lf 909818391173873702) (lf 1089541)) (node (lf 892989) (lf 864770297587630096) (lf 892989) (lf 892989)) (node (lf 129757137707210) (lf 7379517383576880857140) (lf 129757137707210) (lf 129757137707210)) (node (lf 16443662515) (lf 882780298318807048) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 13086556184) (lf 8117450199120411656248) (lf 3154255887)) (node (lf 1499191) (lf 102258474024984) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 7527172407557188288576) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956054201) (lf 7748515291257270468616) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429905047) (lf 10939433000) (lf 8707773037675025088580) (lf 14429905047)) (node (lf 4094124061) (lf 810733698323644444) (lf 4094124061) (lf 4094124061)) (node (lf 51133398229021) (lf 1004423672310235144) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 945857082320945164) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 1116999922454822970) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899528713) (lf 927840484519739432) (lf 4899528713) (lf 4899528713)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 828743699323617300) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 828755796904312874) (lf 4764852231)) (node (lf 12953444497) (lf 810727103401459728) (lf 12953444497) (lf 12953444497)) (node (lf 647185) (lf 9150449850652492824628) (lf 647185) (lf 647185)) (node (lf 112434676543674628493180980) (lf 7748299118475156291592) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140957193) (lf 10939432984) (lf 972878681561825336) (lf 1140957193)) (node (lf 1515577) (lf 927840484519739416) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 7600977402648716738632) (lf 5973385289) (lf 5973385289)) (node (lf 16980598971) (lf 9002920909869565952008) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 918841538044854318) (lf 1098989367538040902) (lf 10537361547)) (node (lf 516143) (lf 7600869292068403839004) (lf 516143) (lf 516143)) (node (lf 138553297944780) (lf 122609103093772) (lf 138553297944780) (lf 138553297944780)) (node (lf 3318163) (lf 909834881834975244) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 109964249694280) (lf 1368227) (lf 1368227)) (node (lf 13490487432) (lf 900825483422728232) (lf 13490487432) (lf 13490487432)) (node (lf 7449960523) (lf 14965850172) (lf 7449960523) (lf 7449960523)) (node (lf 3506497) (lf 7969876226739257507860) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 107212047581200) (lf 1062942977796128810) (lf 40134926082057)) (node (lf 6863008549520194945170) (lf 9298023783451228373008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 9150512901047276126260) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 6789167505832317108232) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 120952453644348) (lf 14161207443)) (node (lf 66524279119897) (lf 900825483422728216) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 8043708269816829296716) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 882786895388639244) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 981883685752750132) (lf 8117540285406610391122) (lf 85837127537679366701088780)) (node (lf 614467) (lf 8043645193033766928412) (lf 614467) (lf 614467)) (node (lf 13060808272824844976194) (lf 1004421474092253204) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293461) (lf 1098989367538040844) (lf 3293461) (lf 3293461))) (node (node (lf 127005875298439) (lf 1117005970372755534) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813212455051) (lf 112155823800360) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980484331) (lf 1062972120760156228) (lf 16980484331) (lf 16980484331)) (node (lf 3244363) (lf 8117540251321749930004) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 882796790993616934) (lf 1335429)) (node (lf 837765199679471754) (lf 702640709391581200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755149) (lf 819750795330633774) (lf 6241755149) (lf 6241755149)) (node (lf 16040714415) (lf 122610042863704) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 89619862028304) (lf 882806686598266936) (lf 13624270987)) (node (lf 7852236853) (lf 1134986279256752144) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045637) (lf 7527136375461634375738) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 828737105206640648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 98966516703378) (lf 100066497314856) (lf 134148204068924) (lf 98966516703378)) (node (lf 138001260109979) (lf 963883575726948376) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 122607492390962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 972870983906312204) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 900822190994817082) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 9298140883638609985564) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 882810541734133802) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 8117315071340380995604) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 972868785957175334) (lf 4630585349)) (node (lf 1433647) (lf 79170474672144) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 9150404814656219037748) (lf 7449731147) (lf 7449731147)) (node (lf 16846315699) (lf 990866690986311688) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 107214463729688) (lf 945857082321059896) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 113254932480024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878962176150) (lf 9298059838636526469184) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1121531563521802424) (lf 8707745983091911983112) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84626873552489231146975240) (lf 119859854393384) (lf 945863680867319876) (lf 84626873552489231146975240)) (node (lf 35738221977629) (lf 900805692213231644) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820701) (lf 122606686879756) (lf 6241820701) (lf 6241820701)) (node (lf 17249050873) (lf 1062950674377408524) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 918839888039215168) (lf 4362346525) (lf 4362346525)) (node (lf 5973286981) (lf 1135006070465789992) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 105015708975160) (lf 16577781927) (lf 16577781927)) (node (lf 3473719) (lf 8117396136133673811988) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 93463186473002) (lf 10134560903)) (node (lf 12886327440) (lf 7084369458605781860368) (lf 12886327440) (lf 12886327440)) (node (lf 1513252360850833424) (lf 7896107282434980642868) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 139104664576181) (lf 9002677715489687502856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87970662170760) (lf 119859854393368) (lf 9003002001051137835064) (lf 87970662170760)) (node (lf 66524279136309) (lf 1116991671687872536) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 9298077857433082495048) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 9002956938666584981512) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 981891932828155950) (lf 1098999263142838342) (lf 14698111123)) (node (lf 1564847) (lf 9150395794262824747036) (lf 1564847) (lf 1564847)) (node (lf 138553297830044) (lf 12818645004) (lf 138553297830044) (lf 138553297830044)) (node (lf 3211529) (lf 107759119400972) (lf 3211529) (lf 3211529))) (node (node (lf 335877) (lf 927853684363739212) (lf 335877) (lf 335877)) (node (lf 50033081294923) (lf 963875879145439272) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 122610311200828) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 945837291111759892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014209030) (lf 107212047712272) (lf 8707854088174666743850) (lf 79791760605869320014209030)) (node (lf 8929061901273685835922) (lf 8043681215233716191248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076883) (lf 1116991671688134708) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 8117333079141820743688) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 918823944650850332) (lf 972888576092618812) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1116998268757737496) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398212635) (lf 981896874993287244) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131228) (lf 81370839941132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736230924) (lf 1135006073083625524) (lf 1098993765584797778) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 7600959364060951412764) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1004396186532397094) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 1062964968028782604) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981061849222) (lf 136352529055828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 113255335444520) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 122610042732614) (lf 15906676941) (lf 15906676941)) (node (lf 3244369) (lf 9003001981259928535060) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 91266444918822) (lf 1335431)) (node (lf 8633913991695749628042) (lf 7379400270195359711248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468941) (lf 7600977388355065577518) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990771) (lf 1099000919389798492) (lf 1990771) (lf 1990771))) (node (node (lf 909820593553129611) (lf 981891930814890000) (lf 972878680487854136) (lf 909820593553129611)) (node (lf 134702591025331) (lf 837755296490422296) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 9298023806540972556346) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950812216) (lf 74771488800776) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691192343) (lf 105564055535656) (lf 990899676335620164) (lf 3691192343)) (node (lf 1126004372998013082) (lf 119852807913496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869909) (lf 1004384089891045384) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 1098971775351734284) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 927848738104918074) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 918829986595848232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 105014769811498) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 8707628896098669903892) (lf 3391789) (lf 3391789)))) (node (node (node (lf 172037) (lf 3178869) (lf 801734196187250730) (lf 172037)) (node (lf 11745452199) (lf 1134986279256391696) (lf 11745452199) (lf 11745452199)) (node (lf 122059683872910) (lf 7600896326860307644468) (lf 122059683872910) (lf 122059683872910)) (node (lf 68727597867093) (lf 6124985639985762959368) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 107214866432024) (lf 1098979471933358136) (lf 11745222795)) (node (lf 101717107859607) (lf 136347495235608) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 9298077853035035983936) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 990866690986786824) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 138551552344104) (lf 9002983993249698086980) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 963856087935942684) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 105015708942348) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249018049) (lf 111055640952844) (lf 17249018049) (lf 17249018049))) (node (node (lf 270361) (lf 107215269298240) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 1116992771199516712) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 1004418177973239864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 909808493555843092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 747680011046158471) (lf 3539325) (lf 93465468174378) (lf 747680011046158471)) (node (lf 63225878470707) (lf 7084387473004291375120) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026216531) (lf 7600977391653600460852) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461493) (lf 7231871349203642138632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570207763) (lf 89620666974236) (lf 909834881834975292) (lf 5570207763)) (node (lf 31339772715033) (lf 918834384642424856) (lf 31339772715033) (lf 31339772715033)) (node (lf 136903762043081) (lf 9298086864632337252424) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329366109) (lf 8707854069482969071624) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 819754099167117364) (lf 945866979402203210) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 7379535384781250838556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 761945) (lf 134155384815628) (lf 761945) (lf 761945)) (node (lf 3293453) (lf 6979895308) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 981896882039767116) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 918844280247222312) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 134155384815676) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 7969903248337021779988) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79174032212100) (lf 878300893047848976) (lf 828760191998033970) (lf 79174032212100)) (node (lf 64325255864371) (lf 918813494458548240) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 9298276004821570879540) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 6789203534629336137736) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 927848736091652124) (lf 972892974139195452) (lf 29139004497941)) (node (lf 136902151184565) (lf 109956800512024) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733439179) (lf 9298140910026889052236) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054703836) (lf 828753594659684364) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489084564) (lf 900827140072210486) (lf 1062968266563846232) (lf 990879889489084564)) (node (lf 97926681079912863791333380) (lf 918820091528314908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 122606687060006) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 1062968266563715084) (lf 3391773) (lf 3391773))) (node (node (lf 7046766631) (lf 1117012567442522202) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 117653516222504) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1004418179181199434) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 765703200144965670) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 828753594928267302) (lf 90119)) (node (lf 7046766601) (lf 810727101253746704) (lf 7046766601) (lf 7046766601)) (node (lf 51132458688581) (lf 1117012562409111592) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958119) (lf 1098989367538040895) (lf 1958119) (lf 1958119))) (node (node (lf 109960827576452) (lf 878307490117713936) (lf 972875381952970802) (lf 109960827576452)) (node (lf 7852171315) (lf 927820693713305616) (lf 7852171315) (lf 7852171315)) (node (lf 64327135158293) (lf 7600977392753112088630) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 828737102253850632) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 1116999920441557020) (lf 118754235842620) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 927853678659469336) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 981902372551442516) (lf 138003542139035) (lf 138003542139035)) (node (lf 974959) (lf 91266444738572) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 963877534855512118) (lf 270363) (lf 270363)) (node (lf 125907571875973) (lf 7896134290838605381660) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 1004423674323501094) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 129749620686860) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3539297) (lf 9002893904764476096550) (lf 1335443)) (node (lf 7315365931) (lf 783705503087001616) (lf 7315365931) (lf 7315365931)) (node (lf 1062970472097464516) (lf 1116988373153251374) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 801715503818178568) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167620109) (lf 89620666875928) (lf 882806686732550200) (lf 5167620109)) (node (lf 1098979476296319124) (lf 1134992876326060056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104419557713788998) (lf 9298077849736501100602) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956283609) (lf 1062924286098374664) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 112163272884264) (lf 7969903274725300846660) (lf 14429642899)) (node (lf 4094124085) (lf 1135026961187029016) (lf 4094124085) (lf 4094124085)) (node (lf 68725718605909) (lf 1004418174752014344) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 882806686598234124) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 981886984287633466) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 864790088797028392) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1004413779524010034) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 7748434233061047418900) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 7231952432688632627242) (lf 13221666949)) (node (lf 96218744414351) (lf 7379508356586416799760) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231057) (lf 7600923348458071916596) (lf 5302231057) (lf 5302231057)) (node (lf 112434676557187077582389332) (lf 7231790284410349322248) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 112163272884248) (lf 8117513249515194957880) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 864790088797028376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 1116998268757901376) (lf 5973401625) (lf 5973401625)) (node (lf 16980599027) (lf 8117477194329896861704) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 878304193596047406) (lf 1098986069003403332) (lf 6107389979)) (node (lf 532543) (lf 6862999529118679597084) (lf 532543) (lf 532543)) (node (lf 121510733389981) (lf 12818366476) (lf 121510733389981) (lf 121510733389981)) (node (lf 3219847) (lf 129749620326412) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 1135014321366990912) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 981886979388424232) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196222757233557544) (lf 107764957872188) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375425) (lf 1098959680723976212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 882798992432857130) (lf 22541666230281)) (node (lf 133602945179827) (lf 7600923328666862616592) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361377491) (lf 9298077846437966217268) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 8707610875103090622472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 1062957271447273532) (lf 12013707411)) (node (lf 66524816023605) (lf 918836583665713176) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006221000) (lf 9150548940839411433544) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672121417788) (lf 765693303332175884) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 107214463991860) (lf 9003002010946742485066) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 7527136358968959959068) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876647) (lf 122605479182356) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 990902974870536204) (lf 3490065) (lf 3490065))) (node (node (lf 10847144912192706764806) (lf 963883583041880142) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 99740291233316286277107722) (lf 1117002666804314152) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 1004423676336767044) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 8117513229723985657876) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 828753597881057318) (lf 1106053)) (node (lf 3959775243) (lf 963849490866044944) (lf 3959775243) (lf 3959775243)) (node (lf 7315497029) (lf 7527082325669036064814) (lf 7315497029) (lf 7315497029)) (node (lf 16040943791) (lf 1062972121699680338) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033287691) (lf 918841536031588368) (lf 9002956961756329164850) (lf 5033287691)) (node (lf 7852204085) (lf 9298086833846011674640) (lf 7852204085) (lf 7852204085)) (node (lf 64327403610181) (lf 9298086854736732602422) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926621122665) (lf 7748461248061741924360) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516339626117) (lf 107214061027368) (lf 1062970465587003452) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 1117004865827602456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 1135043453861691476) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 93463186325516) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 1135014320695902262) (lf 188431) (lf 188431)) (node (lf 8412634141899923931268) (lf 981870486714220572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 860288695306485802) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 747678906030800916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3309923) (lf 8707773021182350671910) (lf 872488965)) (node (lf 892941) (lf 900799095143464976) (lf 892941) (lf 892941)) (node (lf 129757137707204) (lf 7527091336166825705524) (lf 129757137707204) (lf 129757137707204)) (node (lf 16577880275) (lf 74771488407560) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 95668450738200) (lf 882806689014251576) (lf 5301739535)) (node (lf 31339772796967) (lf 105557411561496) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 7600959383852160712768) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284696) (lf 7969876220142187741192) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 963870385950048390) (lf 13086916648) (lf 9002920942854914785348) (lf 963870385950048390)) (node (lf 8389107771) (lf 819740897712603164) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 1062972116733624328) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056889) (lf 972878680487821324) (lf 1056889) (lf 1056889))) (node (node (lf 1318945) (lf 1135009371618508858) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 98961684070440) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1062972119552196658) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 7231952420594004721684) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 8707691958588081111082) (lf 4764917767)) (node (lf 1581231) (lf 7896017190651223769104) (lf 1581231) (lf 1581231)) (node (lf 630857) (lf 9298023803242437673012) (lf 630857) (lf 630857)) (node (lf 112434676557187076642734132) (lf 8117233999950018412552) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035172900632860393480) (lf 13086916632) (lf 8707836081472738623544) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 98961684070424) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 918844280784126024) (lf 8120901717) (lf 8120901717)) (node (lf 16846315739) (lf 7969939270536971042824) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 95668451049518) (lf 1098993765584617542) (lf 12550643867)) (node (lf 1581247) (lf 810733700471226396) (lf 1581247) (lf 1581247)) (node (lf 121510666272924) (lf 122609640030220) (lf 121510666272924) (lf 121510666272924)) (node (lf 3326211) (lf 945863679390810124) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 14497161352) (lf 918839882200645672) (lf 14497161352) (lf 14497161352)) (node (lf 8255266891) (lf 122609103093820) (lf 8255266891) (lf 8255266891)) (node (lf 3522881) (lf 8117450179329202356244) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 734172510832263184) (lf 909820590197129258) (lf 79791760533807327459983364)) (node (lf 8929061901273753084066) (lf 7527172381168909221904) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 9298086853637220974644) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 765686707470549000) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 6979895356) (lf 12013756563)) (node (lf 35737953443865) (lf 918839882200645656) (lf 35737953443865) (lf 35737953443865)) (node (lf 67626206978131) (lf 9150512914241415659596) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719085) (lf 945837291111350284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 981891933230809140) (lf 9002984000946279481426) (lf 85837127663781805736280084)) (node (lf 680003) (lf 9150449837458353291292) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1004423673115541524) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 972892974139195404) (lf 3326229) (lf 3326229))) (node (node (lf 819750800901554310) (lf 1135020368882270286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 981896874993221672) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 1099000917779185732) (lf 15906726093) (lf 15906726093)) (node (lf 3342667) (lf 9002983966861419020308) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 91264163217446) (lf 1597573)) (node (lf 1053944579064422562) (lf 6641530507245635469328) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315496973) (lf 864786791604420654) (lf 7315496973) (lf 7315496973)) (node (lf 1958125) (lf 1062972122102333528) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 107212048072720) (lf 101159767867448) (lf 11476885643)) (node (lf 64325524299797) (lf 9150548910053085855760) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 7600923351756606799930) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 8707691939896383438856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 98966046916740) (lf 107214597963816) (lf 1099008059235991612) (lf 98966046916740)) (node (lf 855786745484361882) (lf 1117005965339246616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956933029609626) (lf 122609103093823) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 990885382684229644) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 918836589504331834) (lf 1319055) (lf 1319055)) (node (lf 47833655336967) (lf 9298275991627431346204) (lf 47833655336967) (lf 47833655336967)) (node (lf 860261) (lf 1004410480452206634) (lf 860261) (lf 860261)) (node (lf 3162407) (lf 747678908983590932) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 990883184466690086) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 963849490866176016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449731143) (lf 7084387492795500675124) (lf 7449731143) (lf 7449731143)) (node (lf 16309182643) (lf 74773770108936) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 100066497314840) (lf 972878680487936056) (lf 9731956875)) (node (lf 101717107957927) (lf 5637472280) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 7600977398250670227520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 9002893888271801679880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054144109948558278664) (lf 136350381572136) (lf 9002956971651933814852) (lf 84628054144109948558278664)) (node (lf 68723839311925) (lf 918820090991149084) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369933) (lf 105014769303564) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 1098979471933243404) (lf 2105597) (lf 2105597))) (node (node (lf 270365) (lf 918841539252813888) (lf 270365) (lf 270365)) (node (lf 7047028805) (lf 864791188308672552) (lf 7047028805) (lf 7047028805)) (node (lf 135255904018598) (lf 122607895019576) (lf 135255904018598) (lf 135255904018598)) (node (lf 3506487) (lf 9002839851673342902292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 909820588183748650) (lf 11208302727)) (node (lf 1466419) (lf 7527091316375616405520) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8043681235024925491252) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 6272640657369000624136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 136352529055768) (lf 1062950674377801784) (lf 1204243)) (node (lf 35737953558569) (lf 1135006070465789976) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 927851480038883400) (lf 5973286937) (lf 5973286937)) (node (lf 16846119099) (lf 972852293282758664) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 1116988376039227438) (lf 129749620686918) (lf 12550627467)) (node (lf 1581121) (lf 9297969746852769595420) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 14966128652) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 1062957271447273484) (lf 3293449) (lf 3293449))) (node (node (lf 827433) (lf 927853686511222860) (lf 827433) (lf 827433)) (node (lf 58829174317131) (lf 981890277923356712) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726091) (lf 12818645052) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 990873288056553492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014209028) (lf 783715955024183312) (lf 9003001993354556440618) (lf 79791760605869320014209028)) (node (lf 1482805) (lf 9150485859658302554128) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1135006070466052148) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 765686710423339016) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 918820090991370268) (lf 990902974870536252) (lf 1220629)) (node (lf 106115288719541) (lf 1135012667535654936) (lf 106115288719541) (lf 106115288719541)) (node (lf 67626072694859) (lf 1117004865827668044) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975724) (lf 1062930883167813644) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572230805) (lf 1135014320561684532) (lf 990910672257384536) (lf 121506572230805)) (node (lf 1613893) (lf 900805693018800156) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004400584578973734) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 1098993765584617484) (lf 3490073) (lf 3490073))) (node (node (lf 8486322024707295297670) (lf 138551552344148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 981897974504865832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484301) (lf 122610311200838) (lf 16980484301) (lf 16980484301)) (node (lf 3293521) (lf 1062930883168501780) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1098969576328626214) (lf 1597575)) (node (lf 499755) (lf 7526974222785304559632) (lf 499755) (lf 499755)) (node (lf 121509793849541) (lf 918829987132964910) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 1099008066416705644) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957195) (lf 1116982327450206224) (lf 990893079265771576) (lf 1140957195)) (node (lf 134702322573461) (lf 864776894657298456) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 7527172404258653405242) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 909801896486076424) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 107215269134376) (lf 107759119417412) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 136347495596056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 1004393985495842824) (lf 6241869901) (lf 6241869901)) (node (lf 2023647) (lf 97860561813516) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 102265520816186) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 95663149137960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958565) (lf 1099000916034355242) (lf 958565) (lf 958565)) (node (lf 3359023) (lf 9002776801278559600660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 7231925411090868355114) (lf 4630683653)) (node (lf 11745452175) (lf 7527055287578597376016) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998050958) (lf 837768492375031860) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867061) (lf 6272559592575707807752) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 107215269134360) (lf 7969903268128231079992) (lf 13892706443)) (node (lf 135802102669479) (lf 138546786926616) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 927847081992372288) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 74773770584072) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 810743601377476654) (lf 990899677141106756) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 1116978477548240924) (lf 4094074909) (lf 4094074909)) (node (lf 51132995575837) (lf 122607894986764) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105537) (lf 115454224334860) (lf 2105537) (lf 2105537))) (node (node (lf 4362346513) (lf 981890282822516800) (lf 4362346513) (lf 4362346513)) (node (lf 7047159881) (lf 864793387331960872) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757368004680) (lf 972882535221231672) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440955) (lf 972858889278554132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1062942977796046890) (lf 1122313)) (node (lf 11289920813158069854226) (lf 7527109330774125920272) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 50033618214931) (lf 918833285667848244) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 747672309632122888) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570256915) (lf 107212853018652) (lf 945863679390810172) (lf 5570256915)) (node (lf 66524279136297) (lf 100061195714584) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006221000) (lf 963880277192114248) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 9003001974662858768392) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 878301994975412276) (lf 9002956974950468698186) (lf 1286173)) (node (lf 11806492703664705601568) (lf 7527109337371195686940) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1056861) (lf 1004400583371014164) (lf 1056861) (lf 1056861)) (node (lf 3326221) (lf 129749620408332) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 1117004870861127756) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174300683) (lf 927851479636181032) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250187) (lf 122608700407876) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 8117477200926966628372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 819744752043212816) (lf 828760194950823986) (lf 900799099506311300)) (node (lf 4094074931) (lf 7896125277042280857616) (lf 4094074931) (lf 4094074931)) (node (lf 64327672045651) (lf 7379562420672666271798) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 7453286321284087955464) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 107212853379100) (lf 990907372917112892) (lf 46731190542357)) (node (lf 105565532897460) (lf 963880277192015896) (lf 105565532897460) (lf 105565532897460)) (node (lf 138003542139091) (lf 9298276018015710412876) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204256988) (lf 91263491948556) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990879889489084564) (lf 918841538581725238) (lf 1062970465587101788) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 7896125283639350624284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1098997064119549964) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999399) (lf 1135026965952036954) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996997) (lf 119852807913512) (lf 5167996997) (lf 5167996997)) (node (lf 7449960527) (lf 1004421477716131914) (lf 7449960527) (lf 7449960527)) (node (lf 3277139) (lf 765703203097755686) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p31099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e2da86b09067169441952918bda17cc2c6528f82b20452946c1d10d9a1b1c13a528b818202f4015437f86d20dfa944c57d003e07ca943c7330ac549f639984d10a6a03fc93491f124f94a16936861aa45748ac23c8493091e3f2a941c32324fd48ae915848709063f32915cfe5093644c263fcc7f24562ac416c8bb8a4570bbc91550238d96152437c4c7f95da31fc16e8bcc88df0dd42374f93a5063e4c24d9022a507121c2418f90a5030ce493fc535249d49f60da8323028605ba93dc487226549e624d8487226949de0ac80b70359201e397927308b22044409886110ae206c4039203031212a293ac72f099e14d493481b7104e05bc3c0c7d10f01493e0e1924ea4e7051c362927188b213e2937c6cd06310e460228390a4db181c302858ca4d7207c423c849108d49a60db85350ac5499e9339269155e0b6c555526985e60b845db526785ea0b7c1788ad8a4cb499445682f3123d499617a82f1117d498e46f891f24c6246a728cea51c6e059472852638646493a930d26124c605a40b58e20a4c7393c0b28e34a4c3391471581671d45497e02b925d808601f292dc23d042d49663d487d2a4af3f4c89e847b226d49267fa9143090a45ca91ac369007e041c908837e88df18dc2374c8399064922819d23516de0c845b050278ab219fc25c4f999f3240cc2429026a4ab35c470884851bdd494e7e39103090a43a2237c0f308dd270e39b91e1246e163249cc93913860bbc46b52519e7e3bac2428f38a49f1ccc2b191e9234549361b985e30b19492e2be801f03e90c6e1a8831a8727107c1c94c8399060bbc16c8bbc99072f6416e8c829c7b396c71e81651c4549265718abd05ae2bd2923c0e908e1491600b801f00f9490e91b923aa483010c089923f803601f291ec55909c548ee02b81f4a473155c2ac846aa46f16d42d98726a46b0cb419c8c9aa4670dd4074846ea4631b3418d51e18e6e4782917c73906cd48b61ba846ea4572b6c16b8aeca45320d43abc8190ead4646390871f2321489e49588cb05de26ea912c0430105488e164812901053db67b084331ed9448e8918433225d4886056823a863b0d4418e521f86a21b3418e521d829e060290dc5e30136086a90cc5950b85485e309860f0b19136e25084da86f70da41bd43a7874e44ec1d9911a874f0ef41d39150a33f10542088405225130d68cf9217243230ac1798c34a4330b641708c4ca42f467c56a8ac505b62b1a90ac7150e161ada3edc8190fb51db640c876ca4270da420d8167238e4764908c7dd0edf1f143b7520f9da23b7c2418eb0a41b483424c84811da9483676884871dbd482e2bc857b0db148262b885730db1481e081816ea40b1c6c38b871503d20b2c0d2824a83d71c6c38b81eb0495480e2678562a4031ce437d435f8e560d1c0e1833b06bd47fe396835c8b330da4207859906f947f68f787350e4d47ee0998493020d1ea642787a8a3f302ec06a51f781e611ca159c34b05651d563aa87d4a3eb12fc2638b08a3cb0d1c8f251f382a205341fa479f8f8e06a6430879e833306640d480d4a3e320743bec8570ef947be36486c70b1907ce0e681f2a3db1b2c2a486faa3d7051427d44438ab6031422151e98f9a208e4128822a3cf0d2c16b91e583860d828f1c3510daa47863028726a3bf155c1a886d70e4d4776023838ea3b718dc0798270830b189c2c686750cc9060e0c1819303094766144849b01b604228ebc59703b547562d88051073d15fe04b857f0afa15e410e81530055474e03891d18f1e1d564288754a39f057c27586db0aa51ae636687268d6b1ae438686b4a093201443087709e5f41241108f2ea39b3cbc115909c8e931d2441f864ca3971a0c09682c68fd31fa442787d2a39300940088390a38f167401f849b0701471631a86d704e5470e24380dd021147060db81910ac61e0c430881aa37f04243c8876b90721daa425c11f0cda04f434f81198eee209442541158d961452043c11900260452042c087001e0212001c4030005466e1b9919aa36f1e6c088519b8bc6026c1fb47fd8daa0c623cdc0e501c606b23cbd1b70f2d1d362d6874d23691bfe2ad84438c2a110a1c6c37107191bf637e870b0dfd00160e8829f2335000e00280030ff910fe2ad843e8ea31d443cd47e590321f928dec84f0fd11f7e1b883928e871d0c3ef51bb8b5e07928dcc7df236f213c41851af86e246ba3a6c7e50b861d3441a47eb8fc21faa3ffc7490ffd46d60028001236716b41ce4833884a0e4a3a3c74710651eae3a487aa8fc31d1c3f047fd8b960f923f6c7ed10861ff28d8c371072146be2d38392a35b213c3cb482190421d9641d87648257049c095802aa35704a4092802aa3531b2c0a88514a34f155c1f5843ea34b1eec4308852a3470d1c1af51a18536039c13846698146033a331c6690ae6198a8cfd19f23420bb416a8ad8a343467c64182d315e9467e17382cf05ca2b8a8cec4d1099e12fc5914c99864e32628cdc0e70c5a09c28ccc195033a060267dcb0f098e33ea8cbc14d02a20fe28cac7110e1e0dcc22151938b261a54323519182ee05e40d6518d832e067c0c0518b892a11f48645189a31646348c4518f9e3e0a1c7a4518d851e09e4846518b8516462a8c4d18923170a5413f9080a31341f414390a4a30f11dc2448fe6a30b00cc01e80391c41) (ReplayFast.packedGroup 6 0x319263acb5508a23192626d2cf06c12d564e1854b18fa31d45aa825318994c4e3cd811696ab31d44e1854b18fa2d54626c33b18994bbe1a892eea61f010c8f3802aa5633b8c1028e9898eb31d428d930f25614c46304843aa61f094c5aac73f14a21134636860916aa186a870d10b1f7e126c87052c38086499e8f3807c96ab094c528844d18da18249614ad5a3fe158a4e1cb5524ce270c626873315a94c36022838ca5633134958924e97671dcc3e5836095ab31d45aa89c3189a06d49588563104e1f3c8f28ad517654c1e39b85f7260d270e12989c2a53f06dc26880ff253e49a24e1ca5116aa4c344e18c7ca61b1cfc226845118da3194955c609182717dc30d49c381460d144e1853b1e85270e28d824f182602b4226845118da319430492ab00be19a43b08811138610ea955c34501462ecc9558e2aa617010c08b53098ae2160433253078df61c5c30d481390262072982d1a302e24c0e3bf87cca6034b4c1bf52e182864b8297fc14b029a00aa970c33125c12b561778ad4a5fb047409e52fb82a2060297cd02302fe18ac91952f7829e487a94fd29f027d4bd62d38664a5e71c3438a86faa5e319ec39352ef8da20c6c976c6310e4d4bae3018238a5d3071c90e52e78b864b963a3878ea57b0cf495e52e382864b8635f830ea5bf176410b52dd8b4e46c296dc72d25b3468c37392d790721f2296ac20b061d1d6e3a3875aa5671b2c0a892b2a5a71e543ee43d58d8a0f5427d52d186ba4b3e921813ca59b46ac16452c9a59213ea965c6d70a314b26408877a8f031e0442e52c7828e1b141874c799e2a08bc83949c387a60fac4e18c78a58b015c0f952c3884610ea960c5a507154afe08f813ca57b1cb48d152bb82a2145a95cc19f01a94ade35e84faa56b1f1442d52b387d6145a958c4d115a94abe1f592ad82b61b5c28b52ab80ce2b52954c60b0c351d9e3b387cca54f1ccc8d152a5a3e205c293bc0bb234d49c60a18170a4cf14d463a5265888a496e636925781764762921c7770f99488e0a286bd24e14886301823aa4271af427c482d907220b2901c5630dce47fe41c881ca3f720a440d51eb8126026c21f51e780a601540d6474b8e961e1a8f0c191105547663048440a367167494b4c838c12186a4e1c6bd23d524e6395853b0ac5219e079863704e521960e689c2900f19b4403486386a6488a430c1cd2485212e265884a90bf48ac92b4857806247ea42ac72f240519a60d9866890a3155c93b46c98d924782427d265127121260e6925a87270dcc1c94843869a488241fd267190520ee1a391fe904b00fc909481986d646ca40bc73323cd1f4601f91d886c30d1c1b04239869a08e21f4c36d07d10e6e1b5839a873f0dac1cf42b586960ad211dc34d047508de1a6823687cb0db41f242b186960ac21aec34706b90d6e1a3835a86b30d1c1ac437d86d20df21bcc36906f10e061b4838088c70dbc231439d86d60e72230c36f08c11e0e3e887828f9f1f443e747b98fa21ee20c8c82503211dfe412877e8f8b209440b4767904a1d9a3bbc8250eed05263e28148801b1f1400647958f8a1e523afc7c50ebd1d663e287588f5f1f143d7474b90321d2a3fbc8190fed1d7640c875c8f4b20ec3d248039092200a404c849101120e642b88549027215c40947bd90ae1ef23cec8570f3920a643088288e9f21843a7481190c22042402c86110091eee43087ba8f6321843d8482f907220fa407c839101d1fd642187f48fe721443f94789909e1e223a0c84f0e811fee42787fa8e13219c384482d90c61c22415c8650e1120a642f87088adb20b42b6478b905615b23c4c8290ad91e1e417856c83231e240c847838f1606423bcc78703211d3e3c1819082931de40a4400d8e9e00323a5c74b00191d163a2800c8e831d040065295808e1f7a187c349061d0f8e1b683e287cf0db41f3446586de11928c3c491230d4a3e0e7929490670dc441952878aae4a3a937c1c3250d49361a8926e87230dc41c841158aae0452917c34f245d48ee0e6923aa497073c926523186a248c2923c375248d07ae39991e4818303040f551f386e647ca8fbc63723ed471e1b491c6a38b07448e251d586d647528eec37123b91ff61a887fca35315248d4424b86aa092a10ac1cf042908660e78218842f073c10b438f86e20e3a288c5570a210e2e1b8838a87f70dcc1fd43f586e60fd21f9c37307e546860e891a0887b156c21e443b8ab610ea220c55b08810b161a982c485930d4c16442cb86a60b2a235c37508d50c7e1a8831e86330d4418c431786a20c5a0fac1cd03e907c60e681f083ef07340fb421b839e086a136c1d104d909c60e8827088e70dd4239446d86ea11b20f7c1cd03dd12ee2ac84ba8973156425c44b78ab212da161c35305850b1e1a982c684eb074413a426f83a209ba139c1d104e508760e7821c87ef0dcc1fb43f986e60fe2238c37508e112ce2ac84b2896b156425a4367869e0d9a8d3c609234d14662ab85188a2b155c28a45138aae144a28bc5570a2d465e1b99196a4730dd491c521b839e486a2c5c58b2495476e0e891daa3970d4c8e552a3808e46ba950c139253f207c3b9c8490ee51e163c28190a53b14cc927529b8f6e202e412880a8f6721243d95299829e05ea94bc64b06fe1f6c4204f9981b648d27c9cf931f314a5611f80930431)) (q (ReplayFast.packedGroup 6 0x3e2c2438857845a3d2241ec58f090e1dae117822b222d16f627483970e761c9a2c7c5bd045e163a2f4c54d02a215521edc54d0aaa0ec60a88518872f13a433b84e080c70ec4031839707b616f677b822d1dd50f6e1ed858f84563f121cbce53045e3882031c5710b1e00b4008806310ae187c06e836f05320e5c71c85bd08ca13ac1fc8e2f1c6216b42e584ed0ada38d4417876b0c9a470c36d815f0aa516f614c88010ffe1fec3ca883d23ae193432585b90bd215b21cbc2990c3e0e5c40087fb0ede1e5441e91c323ae192c2de80a7199d0e5e117861f01ba118c23284eb07f23b0476584a1011a3b649ed8397080a333a42bc61f01ba163c7bc8299040e076c3c687930f221fec3b6882f08c6119442b91c30c9a192c24f84eb02be059c36d868709ca154c1179178a30716b41d9804b07391fae2d683b30fd53de630f80dd0532081c0ed878d0f261e443fd876d105e118c232885723861934325849f09d6057c36d852f0d0e154c2728f789fef16bc990406380c638ec10383c317c1018e06e858f005a0dbc1178ee5040e018c149911680c73b9403181da87b7105c1e18cce81430adc13840638f261db408380a100c62f82050c0a117d90ec67fb83b107b6460c1178f8887b70f6c8be822f1ef50f6e06e85710b1e00b400883db1dc23e1c14c93d910021dbc3ca81072386076c05393dea7b3187c06e802d0022119427583f922ae45a4025808d27b50f6e30f80dd0ae2163c1178e3727ba4f6c9f0846509d60fe47ae8f6907b64f629f0c29910021fec3b78795107a041c0ed864d0bd64f7e0368ccea7bb012c7ae53db8532187c06e836f0e82003441e880108c6192c24f868709c93fde7fb822f1de94f661d68cce87630ec47ae822f22ad0ec69ed83b127b14f6e57e813327b33b841178e36a6a7197437b53278d064d4a716c039006638b23a5c29f264d078e2cf862103b6097c3d4878c83c307840f1874aa60b06d498253d781c218942324d599ab235029eac6f327a7168c3334d59843e08b469b93871ab14f460998072a79f175c2fd484d8f9e21329e6c4fd07e94f2e0748112a79315c42c0865ea78f15cc2c085faa78b1a5432553c389da0f9a9e0c3b706f94efe3c793bd8e8e0f0c9da47eb80961faa9ddc5ad075617029dcc071276f48a42e0480d8f0620349ae538d88660f923f5c4330739000e21980030fd646d26b9cd7326e206649c653b58b5a17029d9c7eb07c94ec6315922ca5a7076c969837c8eab00d41bf875500e14ebe3f28786a75b15e42fd4de98b2e16846f453ab85560a941a883532753039c13a53a7823204e29d2c5a30de6197a9bbd37717453e6624d8f98a73f01049cf81daa747012c03953a1801e006c08b539f8f1e1d1c90c5301a602076a9cec04b026201ca9cdc5e3013608729a4c033050e475a972d2e50b8133ee67d934916154e662e883e499f7127c2628cfaa72f003c3ef53938b260a249c952e78b2e4b9c8eb4a97952e131c5085395816a06429c9c6211af502863c687930e821db40508108a7231f7c00781eea71f16943ef538d86aa0d3c12a5303a60605ba6bdc6930926192a6b9cd731af54e2e315865ea71303cc31b82749b1301141c74d73845a087c6c48d73270f0d441aa92dea5374a6c9af53858b4a10941c55383876616b4025839ea703169c1c85219874a16b490c537f81d2045a9bec5a726f70f1c1c85379905e1e429bbd37705ae0b74563537795520b645d3537586a60d3c17f53738e260d4c390834f05fe1ac29b8c35306aa4dbe02b81eea6bb132c9ae536d866e20ea9b5c3490d7e20a29b4c7b10f8d4bb631a92eca6cf1afc3735365838a06029b1c15b0dae1452932c72b24c902de05b80b900551d9e334876706c14d8634082caa6bf19c409182b4a5c70d1410592e2a6bb047c33684a88f7f1ecc3df535b84ae4d6631d82a8a6af14ec60153558b420dfa3dcc7b9104d344626c84c71a214d0e25e84d509b213142598afea54b06dc0a28523254a158a673c2e1023a19bc15a44cda6862c7c2668b029647339c26b8b22a6a704b425d53518a422a9a9a7c1bd0279339e9a78ce709b22bfa9a7c4c5098e2c0a591c4d509862c8a9a6c66d0d394d2e0a5817aa693136467d40ed81e203b40d653478a6e14e428f8b94a68b135c2688ce0a68713542678afca683010c089533f8a6e14e42988b92951b11442228a8ca67b0d440a781aca677030c8ec5339829e0c7299bc15107de145a99ac53309a2493a999c615018a1102998c32104164b1a98bc277262e4622997c047022d4a9e0e1820b06421b140a392a7061e1ef43e449c393860df2996c5d904314cae3cf8238a567070c9534cdb8a8a4aca53bccdb151a112453b4cdb88a6113466d4a71888a11442278a70a653053c91853278c5a1992992c1230ce206443db82b2a647168c33053218092079a98fc18b061d4c7635e86e6a6371ddc3db53198e2a471416352cf8a6606f4967531781ce09b298ac12d09714b3e26892658ac647fc372525b86ea0dcc2894c7d87e2056428b4c7596aa04f262cc78102e12d563b9877894a3067c28b49c38b8625ce3a387d492e3294492d89c3038a2d544b9897108923164632c183231a060463280d498db13449374a5194a2270c5aa844d18da18248c6844098cb010c03c92fe96ab31d45288b5524ca) (ReplayFast.packedGroup 6 0x156c5c48e0d283734b4a0d8df6971306ac0cd937d01aa4ff42ad8a2309da349c6f980cd086614745434a238356066c9be80d50aae288c05185351525288e0d5819b26fa03540d185570ab6288c0c0844d1711288e0cd81a30aae06045115423a7fa06ac0cd81a30aae35bc6b4817d1ad613b4a118b8f08fa11d46b28d6d26fa347406a80cd1445508e6b7816b1ac550863a385be9b5f00146d7541f88464fa2384c1bd0e1150760cd81a30aae4a8c9fa541b819a10cc5448a869bb312842198d009aaf37646ab47098f0610dc2af8708a83301442d8839ca82f155c2ad843309da2e22544c5590aae156c5448459151550560268740a827047c0de84c70e565046950856290970bd442547498e921f629d6c56f2759503e0668433151550360cd81a30aae03dc0b3817d09da12045c7540b884a50262d29294a80f10241c054058aae2e4c2918d0ca807155c2ad93fb8136178c1fd53f7883e02ca9f7c0cd144102ce2ab855b07ea0fcc00885710fbd02c605880b30e814f9696b86e2a7c715642ab93f0a77b106c1c04b2781ce045a552caa50a4614ec593532b8336068c0c052eb816a4baa6ecc22b1bb1479639991e5252f02d4301932a9c2b4fa430d464f89aa38541e18d28820f0ddc6ab859527ca4fbc6a881070c9e4fdc9fd93e30d0e1a6c69f804106fe4a5c68d93bd1a914a5e15081a70e3e010c18094030596015c94b54038b461d2a9f1d3ef1aa2041c9fd837727ee355c9f2859527c620d43ed804106fd4fee23b94011a9d4fde6ab81fd040e34d468d805700864a5e1e480828c9f041c9f78d511aae4f942ca87110e3e3574357848f0d26193c13b93f700824a5a9fbc5590aae187430f8d4f01d211ca327c971052a350a083d3ef1aa2355c9f285950e221c7c699803f09220dfc3ee87d90ede20bc0838d5d0d5e1a4c3278971052e350a327c693280e09dc3278109068a350a083cd331aae4fbc6a88491020e1a1c01f93e50b2a0dfc3ea87471a9216b42df41079a6600fc9f285951aa212441bf87d50e8e1f743b7810727c6081469f93f7280e00fc38c81a304ee0a740848d43063605a46a98345065a1bcc65541079a6600fc9f285951aa212441bf87dd0ede501c9fb827709b2041a9fbcd43280634ca9f7cd5727ca16546a193ef27f64fdc699803f27fe0dfc3ea874727c61a1ca0254078ab2155c06b80dd01b6353c69d863708e5501601f93ff06fe1f743b794031aba0a5c5d754038b46198c33286f30c5618b46a98d4f1a7605a406e828102114fde9fd8d5727ee01049f793e50b2a15640cd81a30aae021c27181810d0e1bcc9f1854d106a0ff43ed837ca7ef50046a78d5727de4f942ca85591aba0104241837f27ee1f52a00c5590aae4fe29fdc04127f6355a9ffc49b090a35746a793fd8c5648e29fdc27727de16542ac81db0f1e4fde3a391cf27c54fd60bd854ea7df4f942ca85590aae081469f93ef04ee01040fe82071a6a346c02b93f51a660a8414d8d5d1a7618849fb84831a9e4fe6074846ca7ef15648e79296a7eb350c9fa82b703de08f410f8d38a7eb03dc2ac82a927e71aac27153efa7de081c68d53ef8082081469f8d4327ca16542ac855727de34cc149923d0d0e1aac6ae849b252e187c3108d4f1a764fc61ba91f6a7df081469f8d4327ca16542ac804309c61a1c3558d5d022e0a540748d4f0c3e120c94b53ed8532076a9f5c68724794ef69de87d4a7d3155c2ad93e78bae0fca9f2c3a51a914f8e90c8d488dd31cac37453e197264f7e2908b8ea6a31b5c0ad831c95cb0cf41988ae4a5b31cb435e92d8a4d714cc31e885524d61a72552d35115494f7639d86b68d731cdc35c53db92e617029e1c69b03fe170a95cc19325712a5e26c8a969dcb01440f24e9f811a102c9e14e79844239e2720c28705323902272c56b08c9018e02280631d510e1e2c0821a80c70e1c0318045005a1394210842505324f6c772822b1d3d4f6e1158ea29dcb121c30f80dd02ce13b48e184650ff61da26bdc44d07c513961c38063070a01140168011001e08bc770859f0532121c30f80dd1dca1e343c887fb105e118c3258d7b093e1a1c2728ed880c7018c1c353d98e761abc930c71d0c3545e62318009073d3de60fe85c09083115c28d8840870f0114023822b1c89018e1c3806322f138f6365851090831444276840b19e91b6e2768cf480c7121c30f80dd00c6011401682990b3e38f47bc91c30ed21db43fd884108ca193411086db0bf617642eb8e7509da39ca7bcce3d008a011c9304e518bb217ea71ec59f0532121c0318045008e00b400882211c7a3de472891c29ef3187c03180450eda210432686db0bf6176473b4e3d9ef2088411582990b3e076c243861f06de07f471e91c30ed21db4420864d0c961b6c2dc85fb0b921e2271ece3d1cde4c8611e932c9ef3167c14c84870c3e03747bc51cf8d0e138a8bcc0451d51445e2eb83f69d5308ac754458f89b22c221c3c045005a004400783870b1e08bc770458f8b3e0a64243861f01ba08bc2c78edd1dca3de63c687930f221fec3b6882f08ca470c8e7864c9dcb0a648eb822103fa39e4733823d107b08642bc81f28b1f0a64243861f01ba059c8e187690ff6119427584ed04423b2c73c83898bc60fe21c3c045045e3b92031c045008e169c2d28389070e018c2c78487107a))) (q (q (ReplayFast.packedGroup 6 0x1abc1d084e0870310441c0445f8c5a0a7c9ea436f8812117c1be847906dd117e20483bb06f90f760e1873306c247a4937436f9bca37fc70c8e0b0906501a1b4c22b1ac504860cd81a30aae4fd2037cd570336068c2af806f1ade35a40be812106d2359c6b88d6f1aca12542c9803b277a1f4c8de840b011a066c0d1817d097a0dbc1ccc43307c50dbe1cc84950b2600ec9de87d9105e1f4c3a1836d1a2615642ab84ed09e635ac1ba91f71abe18841b786890d1e1e242e683dd1056202c22f84a709520e94027839c88bf15642ad8523170d0e662d68d6686df188432386df1ac50da66b88d6f1aca12546ab87110e3e155c6b686af0d260da468541219ae2355c388871f024235b435786930916193c1b4c523172104860908d6b09da0da46b385570ab60eac2198cd886d306ac0cd85570ab60f1c6b38d1d01aa503a090c08d06da15642ab923908da15cc06b937b1a3a359c017843300961d143f0918280df157c0d5819b0aae156c1cc8121280201bc1b4836f08ea0f1c06a845f1be6349c21980cd150e1474545445f8abe0e64090806f06d20dbc23a845f08fe118223ac55909c111860d5819b078e37ec06a8d3108660334544445f8abe0e64090806f09da0da41b787190356066c2ab855b1082340c21685a526f603542268a9286df5004388871f0d5e15742ab8e191c1611fc6ec43698732157c090806f28024fac2ac855706d2386470884751a0d0da66ab86931c1611fca12406f80de0da470494011bfa11fc68b81ab0e2215640cd871f0aae156c35784e1078e37c469280d5019a2a1c5068a93152210e408f86c309e2128c38443698ab2288c2718dfe80df2e24a008dfd1c12187c6ab859308fe0dbc23080470e321c4420a87870fca1d5c03785a50dea381421686dd19f101be68b81ab0ab2066c2ab91b126f60e8469280d51be200bc0668a910096460c25284a3087201bc54984f109de1c22090c3990abe355ca00875506d2165401d841b0242117c6fe8e0908fa187c1c087d30f1211862d68df088bf106c01d8d570b2a023422f841b007611f474f87e90701117e6ab85952802384424a83811be61f4c8de938c82430e642af84890eaa106c01d8d570b2a0da4a0084bd0aae156c2b5845f1a3237f4708808d092a0e043e987dd0fb21d7c41784611a4e37cc1d28121009a013c214843319da2c1c27a85210ac21d3c8c9877102790486a008df30e8637f40468e110ad6159c3a0839f1032035c09083dd16191186a0080cd0836125401d859507021f743af80a902d6374222fc3990eaa106c6ab846108be34941de81ab0336033421480d5079a29ba22fc55f08c2382468b839909121d5420d803b1aae165423e83810fb220bc3e987fb0e8615ac2b383690fd61b0c2788df1074a369c2ff8dbb08be128c25280b10a42191c347882b0ac206426ddc56b0ace45e26d3cdf100be345c25e855b07360e74252804d08522c1c2b08d0f96aa04da3f5c41b0076165423e83810fb220bc3ee875f0fa61fec2ab855b27ae11946d3800b01ae1fac2148cec8fd7010c68786951b760a6c3f544618732157c3aa841b0076355c2ca847d07021f4c8de808d09da0f8c23084331bf511862b5839909121d5423e841b0076355c2ca83810fa61fec276846508c2048406b91bd011a0f8c3ea87470fb220bc3ee875f0ace2c346ef86470dbe34842ca83bd040e170a6efc6870ab20f342734b0d811a12f42ab805f0086343c344869508522c3409d84330ee220142554d0f8c9609dc3f5c11102be11340544755a80237846f1840b09da37842ab855b1bbe10a42198cec89130e642af8d570e221c7c35784891bc237bc6f286930916193c27694011bc5193e2ab8d0a89131c7c2af87110d5e0e646ab8595007612249de87d30fba1d0c3ca8de71a1e1a4c3f594231a520804024864f019a1d52a11c04303fa475c13b8287164e36aa3f5cd57079237d46c28dff28361fac6944de79aae38641dd803b0b2a12249de87d30fba1d643a1871f0e221abc6878dfb1bce36341e484d9283634c410393a2a837010c6fbc0570105379e26291d49a0f13b42628d06891312542448e189a1f343c7048e19091250042ab8e111bb313b46854d0f8e321c442ab84951a16148437c8d0e8733157c1cc44798ab20e84273439980723874a008e0d1aae164c701808d08f23414a048de7090610242ac85570ab633cc67a8ce90702117c1ee83990fa5341639187110c3511e670e842d2802383470181ab0336156c6828de70b4a11e4709937b01aa506a23cc4791bb134161bb84288abf508c2af8d0528510e668de836d07ca1d041cc8df6a85308ac6ea4d059a0a4ff438c8429285250ac1158dd0a85711f4420542988164ff438c819b0346155c6f184ed108214d40c08b809a0b4ff46fe8e031bc2106c23e84290336068c2ab8cf50a4606045be455fa5464ff4216855f171234147098e0d1bb2384c26884bf1bee15642ad8433162937662ac855b1bb237da682d3fd1a0a15747054d05a546155c2ad84ed284a11d46fa84330a6617dc68254278ebe02a2a12c4ed0aae156c681855d086637d25c4cdff14471574701455fa7fa06ac2ac819b0ab64df406a8b891a2e37f47018d251be2288c06684f109de14745438a910abe158421b8439094612948f04b898356066c9be80d527fa) (ReplayFast.packedGroup 6 0xf2466f43e187c2117430e4689807a46fc0ed459180de35121f0c7230e220f842f3861a87c316443aa937d0d1201cc07b868f0356066c0d180d50f1610cc3a293f7016605f42108d5b07c2386a3a2c7451a991e2e1d986c323061d0c41885970b81164603781071ab601bc3aa86890b221a3c9dd88310e86460c2198d4d2806088c69c4755a6fa1d543c3c06f1a351d569fe937d1a4e346c1178d2f0f0e507405987548f0f10942108d1b0eab34b4a068d248e8b033451a468988ba081c236937d0c3b37241158d4488bb1174102845d09ca1a3c1d2859500e600fc1bf87dd0f2a0f7a272c06f020e350c1168d5a88bb17fc22e446d9a4208ac68d445d9a7e08ac6db43df851a076a1ebc72f25490ebe14282931b4500363d583d71b1a01cc347800d1afe0e94020859506fe1f543a383af1b0a48f434386ab243208146bc43d780e61a3c0068d7f074a01042ca837f0fb220bc1eb8d83075e361430f8745052e35f2090c4ed09ca3a7a006c3d71b061e1c03980f7075e361434785570ab60f7c9be8d1f006211746c08433001a340c2c884ed1b1604846c3445d9a3e03dc0d5819b03464fdc6c3817d1a6a03541f0c16727dd0036025836b0d8615642ab855b08663404681918308ba1f9c3f0800d07c21e2a1efc3d71b0601cc1d78d850d1e0dac361855b1b1a164c30f83ab08da36042198cd7078e347c1ef91830b924eba236d403016635d469a84210452362a1efc0310d1e012c1eb8d830c3e164c3c3807306d61b0c2ab855b2306340c3f387e1001a1e2c04483e107f636021ebc073075e361434781a70ab21c7c2ab855b06ea115c8fb82cb27fa48e423686890b02008416683fb1b0210cc6808c8d0ce2048c94d84a8875f1a3c1d783df0c3a35fc3d5807307ae1d5468f461d8c3a1eae0378d348c3b01042ca83df0d1e0ebc2ac807306fe1f64417861d1b06128466f4699875e041426d8699028a06dc0c88437105518762ac85570c391e1e2ac855701ba036c6c193f11aed18761ba91f727fa35dc9c98d8c87bf0f7c25e83c887bf34d41ef806f01ee18746c58121884a048230ec5e71a090f7e2ae8d8687af0114039868f075e12f4388871f25ba1abc6708d8d0d26361207cc2931ba501ce03980f927fa0f5c149828d07be378c6dc847b0bfe37921efd3fd090a37421ebc0f927fa165c347855907ae12442428e0b0bfe36f410291cf273d0f5e07c93fd007a165c039868f1bc611ec6f285ff1b7208140ed878f0e8e0f7c34383d687bf1e3c3a385970d860eac2e143d78d86156426f83a10b8103e601e859700e61a3c1b586c30ab2155c2ad80f91afe37bc14c84871bc60dd48fb846d2472369406b8021003615ec30e858107f637841eb8d2324760ab40f9825f0f5615b411e85d11b2d03e601e859700e603dc347836b0d8615642ab855b09360e9492a8d8d06ea47dc23692391b62035c010801b0af618742c0828507f6382407c825f055a07d21ebc59706d6012c36e878d0e861d043c483df230503e63d687ab0fb615b41be82a907ad01ce03985732472169c2d280f9090e2102039c07326f601143c388330fd6124c23d80f927fa21066ae822f1c3d1fae6a8822f1c2d03e66a7822f1c1d01ce34785590aae01cc07c846d00261d5e4198d04826704cc68d40f981f2349c68d84871a6250742128133845e34ba07cc0f7230a4fdc02583b306d61b0c2cb820701f24edc9d140f9840e165c3618133020203e40ed878d0f1e1d043a385c30d0e48f46ff808d1aa101ce3c387eb10821d5c2408d270b2e081c01983b30096288c03981310bfe36f2511c759106e4eea3abc78710821b0c6968597040e0ecc9db85ff0ead21064208e1d090e3832420c499090238423f5c3710ab2155c2ad91f727fa11b491c80210b020fec42084991a6236c47048597040e00cc14284330fd6076a420ce1d1a5a380c6d6820708664d243f5d1830fca1e4a3c3c78727fa1fac70e84931c251fae24c848d1c311e1e3c3848d0902382a3c3ce0d08f6384a3abcdc31a5a00c49ce475582662bf23a2d3eb0c951c2655c84bf156d1bd6243864a8dbf0be427146dd840e076a36dd37903b51b0e2d6868f9b9a08ac6a446898e22156438f86b109c5193e0fe82071a3d191e02093008947122c03784a31aa517fe355923c8abf157c13c828b1b45157e6db827f1b4113d63ac87e689e7039c69d440788fa101c36d44ef898a13645684107891650040378d4f0ab6041c245806f0336068c2ab84a31a9235146a992a30842353421984ed0302340c29a9416820f01bc08343d9820e35121ebc5570ab60f641eb8c6a884f179c21344a7875e0e946f244a3820e502c6a2448b80de34ca244c0210022044a23cc97306f901be03782210456500c6c9445f886650621c0d4210fa90dbe021923f022d07962d78049040207921b4c595278101be037822f0456376a001c3ab000501be1b4806f007211e46ab85970e32068c110822b06de117c1c083fd2782364c18d87d5076e176442487471afa16bc7bc436f845611e46ab940b0b2e50041b78ddd1aae165c3ea874728023744241848b03a6122490c8dcc891750046e8861f0fb220bc32584898d0e1a4c91e8dd288f3502c1158dc888c3176410d43818aae1bcc2a6436f87020dbc6fe84831c110dbe6ab87110ab21c7c204836f06fa)) (q (ReplayFast.packedGroup 6 0x464e1ba936313fd45e62ee82168c871ca48bc44d389a6190a8bcc1b109a603fc31e8dc4908b03fc5d7482d8d7a20b2134c2691a491dde07f927485670acc3db87b110461ddc42288550272126434e460f825a4c9c30786130e3a0dd47069217039a0b2a7bccf7926bd3fde0ef935e9ef34c6c9a74e418e5639026e8c5331ba13b960dd87310e2e1c3c6e2863b0ded371608e866f1b893abe172897082530b1c162812903e5342e18c8d0b06353aae0ab82189ad31cac07e853b1ad13a7e302871706360c740e88269043200949364e5582860ca49034e41837a13440808533282138b60de880e9c3b053c131831a9c3707340e882c49ad306c42b1881f103a1dcc3be8d690271385638b870f0ded384e42986e488c718442314e11825a384499346438202190c6e24e118c6e0b2a707c375096538360e883750c6e1632704c267058d381626881bd01fe4a849344e038c5619926fec15108e137ee321863f180536ae25c8dab096537ce04982189be348b428c4cff99fe190c6334def8a32067425d4de782022cea6f1cbed02022eaa3c0c78102dd378632289709bbf18fc31e8bae95f7377c222844f15f5377e57c8449160d3766222844f195d2b5656a93669ba30cdc6994dcd837a203c31e870319c137262a492ba948311145204dc5a74e1a726e1c44d08a230726dec263239536ee09682ca952311445484db9824612a26b6c2fb0d6113d627a80708f331e646b64db18e5614cc2b14dad8a760cf46994dab824e11c26d4c2632461369e13192311b4b06741654da3823a0aca6cfc1b7065a49c26cbc5170a2205549164d93a48613926c6c66d095535ae6b587709b171ecc15a4d878b5a4b9a697c04b1a5e4ed26c2c79b025d360e18881ac96ab2d5409c4d81a48604d26bfc15b02a611c26bec4d90e5e046609e81190d3935e602080391ead35de09682c89aeb3e1c7ab83a51ebd35c601980391c7135be55c912c9adb16c47724d6b8f620ad262cc14518b24c720bace411caa0a14742417382e6061c0ba413f8e2e1c3c9a9413b827e062409d4d69831605ba6b3c73103764b426b2c0550975357e0ad831e83cb16bc0f287970b810d7639881bb06b931b6337880e899b31b42664d4f8ea601c26a4c7290c7e1a7269fc2191a77004400c80828fcb015c02a82ca8f331e643f291d49a731ecc9af435d99ce4da41ae4d3581ce09c2699d26f23d22e1a697d22900e134b607684729a4f0a6c0bd4d25829e0c6a68fc1c502f5346e5ed832f177d346631080db04c1345e9ed837c9a2b2f6c1a28b328163036c0584d1380320862685c09704311d9e0df8766951319ec5444d078b264f120f1c28703c5203e394880e99cb16549cf4ce18e564b3a403c4c5100d21869b888608d1b03bc34640fb8a4603ea36ec5970db90f7e01e83de8d730d4435c4cd9869a4e52636c4d926890f560a383d498d714a49114ab98b422ae2632c2011fed2e460208e2c971b151c99b4b89836a4af25c3c73306b52c362ab91a8957301041be4a91889a2faa545c4fd07f12a262c4858714eb04ac25c4a238a3a31b2469c1c518c923463419314908318b414e8664901f133c93542b38cde0aca3f0c7e114ea113466c47eb82a214523f0c45308922a2a233c6cf08cd0e9e1d38ebb07463aba3d6c19d032a05f2233c15108ce151c28a47ab8bb60fea3b7c44f08a6112453d40b9838a02e40d647458ede1eac3a283ab1d651eae3d5876f87721dba3d5c7451d551e2e06d86888edf0f0c1d6911e8e8b0edc1d18ebe8d830a6c0bf46999ae607f40fc8dc48d1b068c0d08591a5da09ca272c1bb0271136e46888d30b1903e626280f8894f129c26d8c4901fa2bca26dc10301fe2b1a253ca9f169204045b544638c1a163222ec62d0cbd0f8639a86ae821707148fc4105838e0d9a07dc145036e05c207cc72f2699035e70494031b3d02c6310825e801b066c0d1855707c200349fe80b11aa2382c03780f701ae05f4709816701f203ec6ff940327d2366c1148e1681f713b42058b8081f301bc70987230e2250346ff84210c35035e391871101ad02c600693fd0e461c442ae80b11c1a035ea0e84250c3502c605880f709c902c6347800d0aba128405880d7084a341206bc48b00e615742ac819b0346354c0be8b8d02ca3752058c5590336068c2ad941d254605f406b80b1088a2e1a06bc5590ab633ac39187110866385470140b1814e354a006c4e508ba16541f0868f094e0034039803f06fe1f743b787950b2203e41e480b127c618b408580d701ba041407d91d7040a36f415b829d04e1042e0398595007e0dfc3ea87470d1e48d408581d32431042e9f1871f268502c634783e101f20f242c8845d00e6129c2ca803f06fe1f6440787dd0ede1f4c0859235021601cc34782850161042e06b8745021502c668a87fb0e860dac36185590aae4ff46d484a109b60e6c1cf8ce508c61a34058804f0d821a6207cc59100e611742ca83e10d1e129c07c8dab01b60a1491a40f98b22117403983e10d1e129c2ca93e31c16037407c92348217037406d8da8820b042c082827701ae036c3a28da90c5a09c414682b71b791d562628bfc8e8b15642ab862b08e516462c883e11aa208ac6e9459180e60f8434784a7079215642638cde88bb11749fe8de288bb164434783e11bca128403984a70ab2) (q (ReplayFast.packedGroup 6 0xf1c2d4860f239f182c8e7904fa8da413a98ac72f0ac5404e0fe9012a01b40340fe90d0a33b0bbc587465d8026006c041460f8e46182c78e82530c2e4c549db865d0cb2183ca374d09a33a342490cc4d924314ede30587231e3a094c38e865d0cb2518a941d46d276d197630b8e148c1f196432a865d060604b43078f1d250551bea3693b71ff251a448f4f0d845e088c7865079a0f23e1a896d46f080a1044896546f9eae0ffc7b5546d845a08bc1118f0aa8bf005400e8082a8af07f47c8447790be48ac24884771fd550b67a2822120b9507688381fd203133165b585231989503e0228832a7fb0e8c1db90eea7df04f492183589e3b015ca1b4f139dca08ac10f8f1309063c72969d05304423ce2839c5a100824b4a80ac4871e9d3fe6115821f289e07f478c4f91a2ea12147fc4ee5843e08ac7864e9f8906126c0fe8fe896472c8c0fe9279228d382680a81fd21c9002e0b38109001602a2591cf9103fa3f42432cf0103fa3d52391c723268a515c129871d281a185c30582770192219459182c9107e50cc63c900b28a6433c9f78e9098f3503c9fe4b238e3a50342d988d1240e2c8c8bc891f98f241ca432c3cf0e471c8c30b941c8e47094c30b871d0e4a1c8c95c9345097a182c30394572726219468f80b91c2a50b407b829f286e5084a198129126e22ac48e8915107e3b92432d45704a64ae49a287170c2e12f4305870f10ca16cc09f86fb1d3e146ca19891e90cb1c7430b860b1c120b2409f8864a8af094c30b87170e1e517ca2b8302a8bf182c30b8253268a4a0c0e6928928454a0e17c945e923f247c9419422a897512c10381fb206d16ce2d981f0a8c70a74a31546b979a2f9c1798ab0a85b0dd4a1683caa8d34674a33cab709b23002a32d32709c5518e1818dbb09c551861158f1aa3a7165c1d9804b23a5517e38b870f0e3a0c0c37b829d05955176a2e820303f2399aa2ece9703f64042827cf350442413a730ced703fa398298ac7170e1e17748bc93151d554fd611793f4a8b7100c20b840f1e9941ce83982211ef9516620b84031ec9515e32c86f6a8ab515481c81fb1dc1515610381fd1ccd514e74883c3219951469c984e8a73302449cc544f8456087c77d50599e82088482c4e25843e3892943d287222d513624a847d1da9512e73181fd1db551260fd8f06a0ab41541108f3aa88f0724917542ba88a0884a1554459c4607f471b544386e20f32a1ed43d0605498e5598bf105e62f3a7d9cfaf1f6e120c7d9491fa4c6070c48f544185564e7c152543f855650f615b82a8a86750f4a19820503f23992a19d4331d2950f6101820703f6403aa1dc3ff081e3b2aa1cc5970b3616848a254378b6607caa1ac5b3048a07caa19c1fd1cb150c62d7942f83fa4b9a864d42f09361214864542fa166121c855542d8976138aa15ce7703fa395aa14c61f0c995096a128ea503fa396aa12c1fb040e40723f4c7e907c94fbe0fd93eea8431974a1048658e4a1c5c391871d25122192a11c7170e1e1bdc09f94218caa49b29eac32327a94a0e496891d11ba4a0c48c541d89d2196470a5417995a0bbc57c5411a01643341008e90a81f135426b8abca81b19641f05407999e133c66953fd97ce133c5f053f7840e07ec7ff539da73a39c673883b71ced4e761e1939c9d374fdc75283b71d354fde1e183b921c94fd61118e24a0f3088483c4e799cf238e263cc22318f14fbe02493eea6f31c3c38e9378a7df166c8e9c03323a6076a98ac29d0ded18de31b9314a7c710cc816506ba0d608847ae45a98cba16a25aecb5d16ca0cb464953d78a4633d25aec33906422d729eac14326094f1679a840521854f06884822f1e81429e1db83ab214d37161708dc4a77b1f043d292eaa77708bc7a253b79e8e088482f53af84164baa9d3cfe709063f3a9d1c4b9164537be2718def0a9d4e7e0738112a73b0ee4833539580724b9a9c9c70f0e3a4e3632c86b09a1334242638b1ea6f31964359517b89b2133c90c4eaba49a3aac9185177a2f645da9a2c195034a035295ad2b5081a100486e52b5a1ee0ffc87143cb86e20f2a295c52b25691e063c086e6995709d41544b97897a4d125b0cb97064a0cf45b04b97972e0c8c6555369943229b29a9c63d099e14cc93252b58e5a0c941ea92b526cd35265258449148d32be2268cae909b21346a44a5d90ce4c9a50dc05103cd286650c8a1b06622972970c2ed09b235a28dfd1bf25c14d36813858ca6931e943da534594ea2c8a50cc325067a28629a1c52116d94cde7d6828520f94c560798470a6034c0498a8a6b05da282298ac2e505ce2842980c971148a0bcc50352d194e21dbc53751f984c647e418d4a8f88922a3a6f7c7170e3a37ba56ac53b15a9349e0a78d2706354b3e0de8d7c96bf4b3c5c2832516bd4b3e6d68323194d4af63168270a54b02ec21e529ba5360f0c1d58ebaa5373b5c1d69150a4eb070c0db81bd153d42064688b2285030a048405271a14a3eb4144907c94eb383c53a526b8bb60fda548ca91146611145185255889228ca91dc5dd043148e65d68445175548d604b81aca44714d46995219898a2c6a903c263246247e60ce82c69bb3376465b8449195947de4db91e9888a26ea8e7c605042e086404b8e9e8c870b84321517b8d2a45ea670c6bf065e33828dfd1a526cd46a629181452381) (ReplayFast.packedGroup 6 0x19bc16680c9015a08dc3d187b326be0ac415a8b1b04ae046c2ac87bd0dfa46340a546fd8a961144584414b941a15640d68151029a052c46688cf28da362c154810f02ee1bf437c85d50bee1c5436383f908e24de26c5c2a10306152c3798b09014a3c6a3dec215012648d23dac6cd1a4d1b565908ab70f7a523c39f8105059a093c5618253141a02b455b81c70ab21a1c17b8adf0cde077c3d08ae9029e1b543da87a5047608dc82485fd04122c4c99c9351062e1c5431b94b48dab053c15882b504ae046c18d8317267a1b5494747bd8e7e04141668b21049e2b0c1298a0d015a2adc0e3834f29e20bdc56f866f03be362c57487a1865e082c35f82370f461e843d987bd263e0ad26c5c0ad029e362c38a93390636082412b823726920ac26c5c14f015a15648f18dab04124a3c11b81ad0f46046c6c54dab84d24d446d554f1956e523e0e98acea7fb0bec33c86b6a19313fc2354fb3a1923eca86dd3fd21b5377e6ef8bb4a29345247c5840f1eb133fea478de119fd53be31b9326a61b0f1c98649b585360c12463c9b7136a00aa462c8c7118a00aaa76d4ed1d5e2c3aa76c2e705e62b2aa75c45926b9097e20a84131ead0386070825e8f5f1ebc41b54e987fe3c0a8a4c411082e4522a73c411082e4512a72c71d1e3a0b227b0c6951ec1538e2eb83f8a9c306ec1b050dba1ca0eac86d4d859b0a06b2a6fc5850aee17ea854d0a91e4e0ffc79550a98822101485454dd843e3c6aa39c42928e610ba6c6c40f1b19329e19d8321194d536e2029168a8b351647be840522c15366875843321e91fa621987e8a8e3073ca3850698cf20b1a6f5d2ff02f5371e786906904423d5a6cacdc7045a087c6f593871b2951fe1a88353053609b26c6c411081a3e0a40cc79b261503e626c84530f96211c404877305e61cbc6c6811f28fe03e4921934f0b26012c40c549796fa14ec67c408b81161d02a14c019292d37561db8d568fd30ffc3f48ab88db7167c36d94289aa737541158d52a9af1bcc7a154d581ba121c847c61f08c93e9e8478fab09063e9a847c49b090a423aa69c51d1446204c939415582b20552a68d2a30305533ea6386e2a96b138ca5a8440a99b0bec08254c982b64b2c23794c8a997056ca64c6d70635531e42e87cf2345531633b84dd097152a6a5483c8a9870f3427454c1832a05eaa5fc5770b12197aa5ec5a7071552ee3088440a97305dc08947f586e6168c3fa54a9a9521f7a0aac155005552de21d843d0e3a52d60d284baa9671b2c28c4a51887610f438b8a50a597056c96554b18bce10aaa57c6cf0da61632a56c047236152ae00a8027022552a602283cea94f01143ef47f58bae16323f1c7f50fc5529630b8726a9471824a50c73b0c35527e39d949d8cee1abaa4dc01b022552661e38084a92f004403e534d8cba044a3acc0710eb21fe21efc20507bd4b461b883832699189602385a508421f7a12fc62504bd47ae30491eb265929c69688a71089a3332a4ad179273610faa49c3530cf21c9a425c1b900ce212a1c4c09b07113d6e33b86b09ea33d447ad83a51ef51e66976826e894312843cc4de18c7a3782317c6330c5e1c9aa48c67b0e4e18cc25d468985321a22a47ccf918be18fc67b51a5a34a0c3a537caf914de019c5ee47d78fea1f5aa46c6290c4e1c9aa45c1b3068a028c0b854898d7a149c37054878676468a910c10d021e4a2a0dfc1bf0642468a6e0c0b5244136fe6e08dbf0359412630181df108520663e588091b1a11349da91b91031130607f84c10272412425454858cea19cc2c64bb38e6607045d98138a4870bbc92154838e7a0bf408254818e764a4433986510d6151fe33684cb0d3d51f633b84b9034a1102921c067269e139692181ea86c3047c336873106c21f2c3b98809108e13949ae84870d39363608f84cb1b1951ee36586c70e2a13746d5547985e607aa1f0c65107c101de1a983030d3101d639b861a800301dc0008074a8e7175c1fd4dfb9bf651caa3bc57107f551d62d291b0a2eb11f424a9174a8e725c46008645181551c60e6824a993306fc8d14c3f99320ccc1908c3e993332646244f919f22451a62dd47118860cec62d547186660d0465a546f8102014c220545f83660d140518c58a8b7011c1c654478e2e1c2c30d5297a52e4aca9dbc00d1aad4de625d812b033a069404e50a7864a2cc2708c5e91a3e15525b4cb69192e0cc46614bbf96662f6c1988bbe96db14d428e8b6c9b93429c85783a32171201e28e88069b470b846d14d778d06384236ec0330db909a63688268971b1b2c6e447238d0635da307c6d3171904fe30793b726f204fca2387230e3a34eca2f945b008a020c02b8863107e2e5c8e6545b8e4604fc30b945b1a7610bc21585450c121eaaa2dc723027e34ec30793b726f2185ca23860924d644b48ce9451899a4732a1ad0cd03fa402a9dbc13f0c1e51429c9c6f3055516a610281f9206904fe2d483710c2e183c9c994470e3a04fc41f8e1b2845473e17782f1163d04fe2d487230c1e185c03d813f0706473a931c41708063caa09fc13f0fbd16a62d483c8909f07f486b45a98c2e1c8c307939300f2511c38e83c7286a4edc41f884f1c360b1413385a924d944b6a2d912ca33b498ca37919d197551be17882f515dd518ea31840f082e3c9aa31d0b108223cd29dbc6170e46))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e396835a9fcb1af439686e49fbb028c9824f158456087c78a4ecf83461c9a758c37106ea3b3c7588481092e44c27e6c2a1022d3b3e1b8837306ea3f347ee8fe51fda13b423e8ecea16f19e41625035aa2e25427f7c14f062d3b5e1d183b722a1023e04794149d9f27cc71e951311e627da626c29505263fba4e6c72b235123361b883c88b1724c41ca892a87970dc41d383ca894b098c16282c30e2a23321e5c3cb094a162c4e68c4d12463aee0fd9034989b081c49149cd8796398449144a58796248c4e684a5139f081476b44a59d760f2c1ba9327139e3b3c252913d1d220bdc17c8887118627440dd8731189927361e58375264e273c89e9159216e0bdc17c8887118627440dd8361139942de1e5915912460dcc85f90b728224a244e091e98866272a8acc203124544f61e58963224f074c4914a1b86e20dcc1ba9127090645622d8c5b11435271e1b88375245644f44decfef090a45ba463c98f264e27ea45fc34b069a250a443c887117e271c014801f004a0dc400b8373132647a446389bb8bee10aa4dbc5451c79264e1b992a4910f264c44349b386e60dd4a594477897a11da45fc8bf0bce0dc41b98993110e4a9421591f693271134a9789ba917f26dc39589932a2e00942c1837106e654bc4dd8449136610a428d8219137a54c442d8823079222fc25e81bd1b6154c61b883750dce1b8431d8f12936f26dca9791e898d717ec896499386e60dd435f8992902714ec0db872b097e31ac4098562aa5f0dcc988551784a2545aa96c4e1072e12eaa95d2af255554a615f81f4aa4f235496588bcaa4b22049938898aa47064c1b355218f66339aa8bc24f2a2d547e4f7844513c125960e3922e8f0724f41b88375248a236c033920e815f257c4b288b5015e1e0aa8ec8e9264e2402712ce251c5538f61b983751c7923ce29d853311fd22a647f88a911e5546e26e8e0f8cee383aa8cc22d1e79545e4e089bb089a221a8b6c263054944e62a395129383185489c499393261af496589c0a2730dcc062843e9fe345c42428ff0a0eb0dcc21e4e479c8e443c111905a9d630dc41ba916d227212147f64e47843e08b483a48a991520e8400f8371002e21c403f80692a2e391c75884851c9d391e240847d1c8d545e1b883751c9a3b4424b8eacaa27054492d45258a7a14944ff509b91fe426c44b837106e610a422889d8a13706fc0a889f3029e268484d82531379426e953825112a11bfe1b980ad015e1bfa204c739038e1022360c4d9098e1b044fa867713e1259e1ba811d023e5452360c4bd098e383c4f844098d8204120dfd51312ce496c4f991990306060407b81c7119e26f40df89a1081227dc290909b059a0bcc16c89f5130a41a61319068a1370dd4a0989f1096a12f41ee4409a4621b3414f87370df106fe92d89f306e20dcca8b81bf13ee14847a190e321ee102421489d8837f545c0c081c7137a1ccc0e288972a26259c0c188cf231a496c4f98373213606fca8c89f50e6a1be438b843f089a278aa8cc37306ea03e422689f1296e278a84dc37306ea196415089f509b20bcc699909b09da4262a8bc181038e0c844de5515930a4c9c4f846ff93c61bfc4a855138052005c13b81170305544626392429c271af463587290c7a2044709550f89ba527aa86c32526a5542e3938509263d1bc637886ed0e4d5426211843e8faf1f5c22a55078cb61ad2a82c26306094d9e1929366971f147c29c8531171d380620d84091c012ede17282d3176d540e2e985d50e4d540626c811d05c24d3aa7fcdad142953f61768ba6a5c30d0c97054fb8c56199a7d4cfef050e3ea26c1c2c11b05519e2679466a9f30a8418254f78e6a1adaa7ac4fd0aa14ff638e870f0d6d43a632886570b19438639e93fc892343842488fb9091e3f1a248c491092643a26f1cde3156553ce55984d917e153c633b86830601539e208803b06f95336a738f8729ce103c7aa549588ba0a8a520cdc31481523e01d94498b2a16bc68b4af381f62bca323c5a10c8d36ee3418dbaa78713f431b53798b5e4f0a914d2290b854d2604d85e304314c7e3178470a5e31d0c8c152c989fa11c2957c287052a0a647d152aba5560a14149908ca5573f1c13f8faa9bf709dc6fd417182860cc40b84c598a5e316252eca5d239548d610a80bf292948662b885810ccd36ae16c92fc9b17169c1d0838a988331041908c4e9a2716042384b1f8ab24bc258ed2ed04e92c6e29f8e549627029c9824adf848607ca3c1c34b023a1e0a466c19d06351efe39681450a5e4c12133c67d05920b2c133830481f703ec39c8253141a11442268b0925562c4a07dc0fb1641052e103944881f7052c551834504a62834051853b08a211345848b130c1210ec1e983eb163a051435e92c901f51ede39e81c906cd1ed62b7857b0ccd052e0a58b1f290653c237ec1f103de15e468946d58e7a04120a5c14b031b1cfc082414ba9e20bdc56f824f059a19bc0a58b210e521bf45848ac304a61b5455b8a0d163648640ef81c126be06343db8ae9104611342b18b130a3614849578b1c8f431cf4a66418d865e1afc10587a1031a063c18787bf05691bf612984511419052e0a594f0856305442a481808297093c0a542378c761be20a5c739038e48bc17b8adf29062c7c1a7814b04a628320a5cac30f6a2ba41058ab703be) (ReplayFast.packedGroup 6 0x1afc2a1832f26a61b940c3c1872349150e0b78427061623fc36295170416238a0c4c54302de426ca8984270616161c2ba80af0cbe0c1c01480250b0618f429986c50312545c13a821d212641dc18491108a87150c185842713b218f4014801f004a005c67088c48dc30b8471645438a36109c18587290d7e0d24360854703121b8445089850a8654bca8b888713c62544301882b1046158c0de80fa8dc3109c185863d0dc2338498146e18d8a545c2a3851b0dc21ddc4aa8603100f54bc4f446e18c7a1ca435f834906e20dcc414885329621b823bbc1470d8a221c28d86bf2a5e0cbc31e872926a61b940e0885b0f8a4adc21a825311251b1635f81c32a19150e19282db1a650626213830b0e521afc1a486c106ea4c9c2a188a113e627c40a3952f13c60624415860312a2545c255c325249d0626411880b0f8a158c95b8189086612aa2a1c30b084e18f41ba9327055a1ca435f854313f2051c19793530dca070c42995170f764b544a945438616109c19788070cda18f439486bf26a61b940e081c310a62274a8b936b1326255430189e8861705bc057842706ea27dc485830b264e27ec2a189e1100e44e44ff4543815e0dd4185932713f605bc485842713ee14942a189ff24e6116440a880926ba236a2a1c0af0d89149628d95130a490c2e2a180af02de242c1858427223e27dc1a483730e5e1ddc4ff851d061a206c41485fd104e10ec4f748278c06256c19095168eef02bc0b787771215150e057816f1216150c3bbd5130a8e2784362c6c5088a27ba362c0af02de242c1b9837507621c5c21d4543815e27fc4c7816f12160c2c213911f13ee0d24397851d061a206c41388290a861f3ca8b82db170d150e47c895a861b21540de88da86170dcc1ba86bb0d8a0ec44ff416f8b0e15d4057865f060e109c3608029003e00942c183710afa0dd40a1854313ee14d439781b70ac6206c40e88270efa1f3c493894d2a2e08744ad877704ea263c0fb830b02de03dc7c981df12790c2e1b88375061a0c2c81f9043090641023bbc543015e2534a8b895b110e109c0db86c10e5e27dc29a85631036209c3e789270d760dcc1ba86c513fe14640cf8193103a1df472a897703520bdc3bb830d06ce465497589ee8eef150c057842713ee050c3bb88da929b109c0578543036e1b0439789f70a6a158c41387cf06462e1c178893c924f06dc397911f069220a447c895b2a2e0c8c8d148f98c06223ea9789ee8a87057c4798543119e150c19884270e52050c44789512a2e3f741288896911f259c0d8814325c61f0c3bf8cd9291621f64f18993112d150e198842702be161c2ba80af0cbe00a41b8801706ea18f408992528a7f52dc4f743d587aa150c29f89f687ab27842a089d8815f0f5471e851b015e21f43608253110e0c8c927487d87aa26cc0cf8375161a26dc47c8373088a10f447e40af87aa0dd458689b7015e23e42288870815f0f544db89b3033e02bc4478373089a10f44eb46ff88a2111444940af884e1cbc057802906ea0f54586801702261bfc71e89b30342064c36589b70aae0c1c21386c10b0e0dcc49388870e720d9c16682f704ea49141e58def0e4e19ac934881f108e4d6434e40af80520dd41ea8b0d002e044c37f8e3d1366067c0a089b7084e1b042c3857506e619944e38def09c610fc993872f036e49a440e88270efa2c6c057887c924f0c8c1ea8e3d0a36109c36084511a660bc443a46ff87aa38f428d89b3033e05041a484270d82225c37f872f2382259c467490786e20dcc1ba912922b612147ef48a1884e0dd445043d587aa0dc41b9890713762772483c90708a22272483d257088a27a21ead52707aa221c12984272a4e0f54a8b8887120e201c9448025060e160c10e837513ea25344ed892704164c9c4d6897e93eb4a2401283070b0608744fa845110f127d6105845110ea44f44d6c1df289e3ff2483c9d91023094c228889687ab27b4360926f1036204448383d52a5e26b2483c9ed084e1b041ba89d9100e276c993890712fd27b628e851f13b126b621386c113c6201c4d649df88b236e24d6c983120f0b6c1ee48a18cda19bca8a44279142109c4ef9257088a27b2450c8a1084e11444ef44278d820dc41b9837513ea4b2c4db89ad14021cac2138547120e06dc19894b115a9109e4fa89b714021cac1ba8373259626b436083712a26241c0db8331084e2b524fad52713e93f262198fc8aa4f17dc4fec37106e610aa4fac9fd2a5e27b4a938a0113ea1474360837106e654ce21585e722a254c6395833b24de47fc98e5527889a22827e4c3711fb2120c7e44fd586e60dd47ed84331fa954962f392daaa3b259444354b3889a54bc4e5494786920d344a35415836206e4438511f86ea19b488f4f159e2a4162a08c0830e894c0e2c385750b0615f41ba866d0cde136c99388b887af028c1eb51f785d20bd44b8515985e236b28a8c253110d279e1b983752a4d260e1ba8983264e279a89ec3752a4944c61ba811f023a231a88fc66f118d254e1ba8943264e254a707c3750cda19bca8e49d1a8f2221a46bc2d11fed23361df911e8d831b0489884bd1c1e235c89e88cd09b2274289ec3710792230a46bc4d7097a383c26a88d6a26327c42c385750b0615f489846c1897e1b04467513189a2136a828d30319313fb682882211e6d)) (q (ReplayFast.packedGroup 6 0x23a44af864501fe09e47d5416f815e221c39e9517004a160c36683670326086418e40af884e0f5405782f3061902be1ba8373015e4b2c18583d5037a109c39786c100520dc400b816f022623fc707852510aa207c3b987b3108e1a7c34e922b09c64c9c4748ce72a02080446f416f861606240b781bf13b2152c84d41bf815e062499482570d9a0dd41b992cb07aa06f421386c1037e0acc70e823713161f3428e882310a90ace3608587005215d400b83750cca045c1389465138d08de057814f03124ca436683d502de109c70e897f0a9610244e841bf837a1cbc337811d056502be18583d5037a109c397818902de02bc3608375134226644768435136e152c4d4851d10aa207c3b988470a5a04e407b8eb109c6127c3d681bf097619bc3868715046e1a72296c3d50312109c16682f32a390c2e213872f07aa06240b780af0d820c2c4d0899924d226dc40f89a9101210d470282e129d606fa21ac3d5015e047408f81be86170dd41b992cb084e0f5418582f3086a109c1ea82f30d8227cc29183dc86170dd41b992cb084e1cbc1ea86c12a2e0c3421a830b13e6259c4a891a9015a02d443e4435884e1cbc1ea86c106e24a7c02f94c307950c36a8b83d5015e109c16682e105ea0bb448b928906190f5621a83d48a4b147429a8904886b27f42fb818887ab05bc014801f004a005c46243478052005c08988a8861b246c252891283171164254818b24250c2e1a3834d206906260b780af031227644d089f72a5e278c1ba8373259627cc29086c106e21134a99889683130f542928485086a0624186830b0b0e15d432f80af0052005c1b983750aa24b2ca97899d0866044c7ec4525886a0624186830b0b0e15d432f80af06e60dd48a784330a9d10d618684270c7a242c1ba8373015e26c496589ff028a0f5424d84830052005c21a81131fa910d648583730a5a27bc4fd89c1254a10f44ad88a501560d340d988db226220320c4c30d07aa161c2ba865f00520dc400b8375086a149423e81888a4b00a400b837522e6125c0898fea886b00a400b8375092a120c24d81131fcd0c360b7830d0a7a1494a89830b0b0e15d432f842706ea14cc8aa9173086610d229ec37106e610a44f04525861a02bc213863d0a7e26c2186c3d5084e146c186863d0906126c46d911f0d820dd40de913110aa207c3b98809027212a417088c6861b0c2c2c385750cbe109c360837306ea0c348b7914f0866138c24f94b70a790c36292854d0616161c2ba865f084e0c3421ac80708b21902186c51b06e20dcc2198df9085643cc2f3830d13fe113444e82530676221a186c43509ee11642a0911f0e5e47ec18645418d821ca4a44885b10a6208c414866f089a49bc8a8913c8a4b05bc057837306ea150a1eac16f015e0dcc1ba85250a82150c2a0830b084e0dc41ba86c50c7a27fc1ea91190866223a1eac63d0a36121c1ea46c58b0e15d432f837106ea44dc1b99123100e11642138641aa5e14f64f789830a7a232a2a0c5250616161c2ba865f06e20dcc1ba95130d8a14fc8a19123226e13b4403453f829e161c2ba865f084e18f48c99365114a14743c145258616161c2ba865f084e0dc41b983750a4a190436285410c7a242c8c985292266447422c84330a7e27ea2a0c37106ea450c89b84ed120a15048c946c58b0e15d432f80af084e0dc44d889a90c7a149c8a146418b0e15d432f80af084e0dc41b98375259629444d8899d0c7a448a292c5870aea197c213802906e2005c1ba8525226e18f4485811311b603fc7e545258b0e15d432f80af06e20dcc1ba85252246153e2a892cb2a5e2672296c37306ea127ca5b898313de23f432188ca8a4b0c2c2c385750cbe02bc2138029002e0dcc1ba863d090e26c496589ff08b227eca5b89ef02263f22185c5870aea197c057842706e20dcc1ba830b224a44bc31e847f090e26c496589ff07ab11644fd8375264e263c36088db061a06f489882e125410c2e2c385750cbe05bc057837306ea1494185915f08fa0f5429685438a8e4b2c4cc452d8b0e15d432f837306160dd48af847d07aa12148a68e070d82458c1b8854d0856179c213837306ea138c99394b70a5a109c39485431172262c0de948923fe21522a1c4270e5202bc337853d1196279c21b882d291114f633786e08a5b1b0446d898f0e5e06f46e2430b884e1b041b983750c7a190424a8a1b0906452c18583a329ce236c27187d3093e4c9c1868743131e207c8ea95208a4b00a400b837306ea1494241849b02263f6a292c5870aea197c014801706e60dd48af848502263f8a185c37306ea120c7b1416f82de149418585870aea197ca9783fd015e109c1b8837306ea14b4965854d2a3e0f5431e83ff22851496a9783fd015e0dcc1ba85250a5a4b2c2a792f70dfe00942c18251043114b6222899c8a4b0dc41b9919f0a4a14b41ff8f528a5b54bc22280af133a14940b780290aea005c48383d50e964ca408945258a6205ba1eac37106e60dd4894915b0906459a16dc66f05b61a72185c3fd07aa14f4292890a837f0dd44d2932712f505be213816f0e620dd41b980af13424b2c4f986c1061623fc0a781bf0a3624bc17883dc861705142968339162505be4088886815f05bc05783fd0aea160c1b8837318d50626089924882df06240b78427061623fc31e88f30e52) (ReplayFast.packedGroup 6 0x12a43b887b11b46339c18481fd1ced12a60dc8067026912960888027064e2512088c01d039a0054486825300fa5092013c1d1039e3fbc4708027062e064c18c870b06ce22bc0e6819d0e2a0b2c4a0847712b20bf44ab8643129d009e0e881cf1fde16242bb893f249a0c5c0c9819f0346009c088866703a24aaa088c34f002a46da013c93f03a2009c00a8111255d05be0ad816e88ef07440e7924c8897073c941443586ea1ad433c82fe884f0bdc08244098e2a1c34a91831a87ab03fc0808b4a874b19bc08e87730f66211c09c8da30d3a03dc9ad439f802e1cec94243738d421a9c3934371808a10943ef431f899e1d52186c5af0b2e07f42e1430b8e3a1c3c35742b38cea16da11bd22b10be11dc4de416f83a2073c36b831e824714ec37340b58a32144c365855480c32cec5e98dad180500a627488d0804b16741bf401f8a360f7200bc30b005201840b780250d82005c11b801f2a2e221c1298881113221e4436812303be3de200fc2370566094401286c1038607ac3e587730f66007c4c392bf1171007e01285870aea160c2be801f09b63fdc458401f804a1b0497e4017861600a4030816f002e0c344be888b24ae09444e5894b016a180c0ef823b03521f1c40b4017910e005c129888a802f221ca8b801f0afa07d41b8801704a62204040887903be397c73283a51cb90c2e0649245288652cc00b801f01920204185402980c205bc48b837310ea0e7c491844b00510e7e0b78061122e0acc1b9c34b004a1b0492b82511256243c05a8373046e24c4456811f0ce24d3c0de892f0ee21dcc402874f103e277c0a08db1126a26cc49e4373803e0dc400b94111245018602f944300c102be3dc935e80c30f5400f816f0afa07d42048923118625f412880611296077c0578207205102be0b7897d04a2252c0ef925713960dcc1cf93e30b2a02ba1cfc37106e610cc81040af83be009405786870b5a16fc4188dc10e861e8c69c839e8813017c18543d587aa22b421a88c286eb1cec357416f815e05bc17c8375002e007c041837108121d144b1440986e21d1489343d587aa222c033892287ab01b4034887486eb02bc0b782fb110e0be41ba9327004a1b041ea88cf116a37441ee88db0a36147471e88d487ab0dc41e681bb004a1b0402f83d50f961dcc09d813d023e259c080896a87ab00940f543959b2607aa0b7c16f015e0e540df9289138249141ba932705660f54204842700da10d6035886c884f00941b883cb87963a22204c40911850e569228375264e00942c385750b0615f40d2907505660f5420484db10da232c461806b07291026204806d00ce222a204c02506e20dcc7448e8b1d1a0e8c8f443d5a48a009445688751246162c1ea416f82de0094057837106e6094494481bf033a42a401286c106e20dcc1ee851b24b610a44f689dc87ab01a47454395872a3a2a1e5c3a31d1505be057816f110d0d1e33c93dc804b00941d0830d803e0dc400b9410805354bc49540258052009446182b386e249141e641378de617ea014c025059a02bc09b88ad11720b5c0144137826e02bc33c8025059a1b0445682e304a222d4944807f094a233c46d82b3117904de166813686170dc43a242b3864a4a7209bc0af00531edc4434025804a00a416680af04a6221c17782e5026e246c49789130cf20c8403f9335127900969228024846f546c05740258d8200941e5407f8e6a4e32012c025015e137401482cd0d820dd403f8237110e0bbc48d8931125e49f4a6988df126a544c586851b095624f211bc0af06ae05be39e951702dd05b60ca836680ff0b3405781372a2e221c36a807e826f0b64177891680ff00a44a38025015e1374360941500fe0b744bd8987110226144a188e9023e019c056814301fe343a03fd415128e1b0448d8875126224bc48788df023e02b40a1853501fe1d3c3b8877b026e03340b64025804a00a42c18237043a007c00b807f06e20acc48d88751246243c034820b1ce10ace11b9289003e005c03f82cd286508de4e0951706ae0bbc91388750896248a0fbd3f51cf100a601482d905de245c01482e505de244c01482ef037602bc16682630cf2481c1ba837325961b0449a893d0d7a1484152833b0c7649920e4c1c5243900a616680af2a2e221c39e8367039207dc11b802910ea02b44874237815e1cf40b7c367032a4a240df402983ee0b34a8b888702de02bc39e8105005223fc45f8985023a0dd41b992cb127a1b044e6893483ef0b34a8b8887015e1cf4082802906ce065416e9289130a06fe33c82c883131cac2b14029859a05bc05788870e7a545c1ba837325961a1c014801f06e215f400b8113031209dc1b385250aa206540df80ff1f9e3f5c7f8906903ee3e540ff8ce4837f1b040148017022605bc1ba83732596221c2a88eb1015e1cf41b381c9035e545c48588e3120a0d1c4388db109ba207c40d8901101206a422c811f09521c1c338884311d207742524189859a05bca8b837506e64b2c0c49327037e04041748029002e044c2c385750cce00942c18219127a0dc41b986451fa63f8c7ec8f9f0ba202441d187e8837f25dc472896f102625aa0c4c587059a05bc2ba86670052005c0899517003e0dc42be837504e207dc7c9818905a60abc4728fa701fe3e920c4c587005209c4166816f0aea199c00b8113131e))) (q (q (ReplayFast.packedGroup 6 0x5be0918575022214cc4cf4111839e51b425281cf0a82061c040812302de264408884a50aea05cc0dac2211e85061e040812302de264408884a50aea073c82d905f29be05ce2a389a703864b620b7c4a50aea009c0e7820b03b2416c26d905f29be10941fe8f0b20a6083c2d0905d0b5e0edc9ed8ab88223048c25285750102009c0e7811111de23ac105946d0d7e1cb49b3818725b504460b781230aea020401381111322082c0a192e30f861f043bf87a52916221412d81b48223073ca3680270aea2e243e381a90f921e743dd92e3046620e43e6877f094a1ba422584a50aea1ba431d8123022208840b98960889712942258123094a0734a6f8425133e493c2478e091231096e25281cf0176469c2a0423382de048c2528027039e4bac4cd84db20be08cca6f92770b0505be0408575094a048c0b7802711de240c47586bd04164cc40a387c30f821eec3e287a50f8e13ec975854307a64a9447d416f824612942ba8081004e05bc4df89a70e5a082c8df822f27a905be09185750102009c35e814502de264410592e30f861f043bf87c50f4a522c27d888507a64a940dad2eb137105be0a284a50aea1cb40da85872609048e252857503a2073c0b7831704b6053c2bb81231312239c0da852f0f7e161e11792d88afb14ec2be41238aee15d439681d1039e0c5c18c86bb029e05bc252946d02464b6c37381b510ba23743e782d706b5048e39692b30f9220e4091857d8a42240a2bbc4a50102084448e44a58aea02040e881cf06760d142528fef11dd15d604081d1039e27142ba8321067226bc7f789088aeb009c0e7893b0aea077c4c6825b135e082c0f04575839a073c2a7cffd04423bfa2a1c72d19322e24437417383a205cc37480f726b114fe040853d804e12a611a825483f707340e781fa8103094c040425b83a207340e78319062e1c546d241d9804e07340e7820b065e3ff2062c1c725f50206040801d002a03140ec825980fa096a0ecc01d002a21cc49d81c10e5609640ec891884b321cc0e881cf02de3fbc49988dd28da028c62c41d980fa15d2062c0810e7e009c00e801503b2031403e8259084e0f5c25481df0a7e24ea254c98d065e25e21ebc1cd039e087c72b4259839e150c712832f0b05076601381d1039a073c7f78319062e1c540ce944f0596076449d81df13190766013853f068a077c473408183a2073c04088a303b20d14197853c83b3153c439408183a2073c0e084a9127614fc455808101f224dc26c81d9123205bc7f7893307ae23720ecc6bf26a624b2040c4a9127614fc455872b038202041d0802703a207340e789110aee1a1c2be891904163ff481e905d04b2076463287970b8d15f629f81d1039e05bc7f78319062e24cc46e86bb028214bca3680fd0f0115de488893b004e16240e88577039e24dc33092e10c7e23748308fef04162462254c0670a9e12a446c454f80be096a254c345065e229c0e881cf1fde22ea195c1cd039e087c9fb408181020cac254892100ce2302254c081065601ac03488aa865721cc25488888103153c00a801d010207340e7857d0656114ca1588728b0723ac05188828afb07440e78fef002a00740408575132a114c4414575804e073c197820b1cdd153e451845313a5150e45181cf1212028c7124541a9be4a0a29fc1d1039e0d1419789191fde237229ec8831fde21ba184c1d1039e0c22296c5a9286903e6a4180f884b70734a12417d9b76138a07cc1d105fa52ac15140c5818a25841978974818b0d0419389ae804f009c07c8251018a113443940c5818a24a207cc0270c16093c12880c501f22244442844503861ccc446817d0e76186c09a85e711460cec1af87c91072096c299889482fb0944062860b02fa14b4451425ba6ce4b6412d452d84a2093c44281c3113e0bc40f587cd104622542678db082fb22442228135111903e601380c5039a094430581cf049e092c055819f032e069400e801508a2114c22689d5139201f407c41358e6e304a07cc9b903a2073409a8dbb05860b2c4f282cd0cf207ac4f580f9119104d64dc89811192205c3e5877305ae1ccc0e080672a0204743b389eb026a490c47d873b0c3603dc25e83d1084a05f2292c84f2021136e0e7946c86572224478892101460caa255c321067223aa254c06b00da21aa252c9c5065e264223bc22120dd0cae0e6825d8296511212dc89b02de220a062c0c50c2a51c2013c027121a08460e6820f1dfe07f47a2420f839a073c11081fb9ffa07860fe905c804f009c4a483210676251423b89588277019c09d411183a244441439088804f2434088801d039a073c00a80271ffa07ec737825300f9009e0ea81d710d2009c4a2811106562504108820f094a07f4254825d04b60782254c1d1211512964578111003a073400a825310ee01f40338e5a86570cac17b84a5127d0cae0e881cd06530b14161870d02d90446013894502220c9c49f411184a60ca417b8941115e047417e89570cde2434166811110ee06e40338d7c861339dc1848e828653009c4a281d1065224fc15282a30656256419888e1290652fa195c96529550ca6013894506520cac470896512b104460e8863b02224624152893e82230b34088863b004e25140e884a5127e0aa417e82f701ee255c4a08253115e0474486801d039e005443b807d00ce) (ReplayFast.packedGroup 6 0x157e9db855f059a1dda2afc2cd0e3e069c0ee82c90e22157c358923d059a1c7c0d381dd0592157c38887a50d661e9e2ac8d088abf0b34002855e8f4b0a3c70c479d85123e62090d1bd0ff604823c1c53b0a422d4a3bbc7771ac20a2c6b14777851a0a4c6db47199602148458247018e020ba41718aec8e032ac41728bcc87030eac6fa437b807e0424908837a86f316541c083788c9f355c9db855783ba193a059c7190aae1c4428d86fb0aae17dc05945578e02155c3bb94048aaf14742ab87818a6a1dfe2998b948eef1c042ab853b27bd1dbe2268cbe8eab00f4a17474f8022008408b47058bee5282380c51b26551bfe2998d02883b2a4c2998a98816702cc20e4407a9da32ec57782ed188902ce28d819b034602cc380840702fd02ce2ab80b30e0a1bfc28e81d317dd1c16631851d18bd1c0605985570dd11bfe0e98bec8ab747d458584d119e5101e059851b0e321c442ac85570ab61bec37c940127ce502432c8cfb247a379470584071bfd1ba637485330a3a33f2372c6e5170a14845c046e999f2148467a46e58a4614ec67e46e189da120467a441d8166155c20dc41b0a6a4f5a20dcb810a3a2df2059c0b30802106a059d3e90165106e20a8d4c8833012c34740b3816610646f6841d1a89106620c841b1ab51b16a92861a8d8335cc0fe8dd68a9f513c2a7432595ca2a741928a9e8317216c3e288591012062a204c3251a6505b617b840923f20b1c385816c8d7b1864a52469f8bde17d41f0469d8cb6194c1f04671a8ce30042688abc8ccf094c41f429f81ce0a7c08b44b3a6a209d2093c4b3024e12d2330c15b0dae4d4418d934923b64b2a11cc2390e0a4b52322c20b277a4b8a321cc55097e314a320d3d30d5d18ce297945e8c2b056c36b936308de0c6a301c2732311171e0e3873902a22c342a492f88b8b030c01545a983824d4a259c4b311a219ec138446581ba11922c6c6bd0a4220a440d81888b171c7438786b08b0f011c9bf45658b8e15942e2403180624f422c2c2e7109a4db200bc01721d1160e00b94ae82ab005c0aa457d802e37aa2bbc01725fd15d600b94808a87005ca424541802e488229fc017259914f600b942089f7005ca114463802e118a277c01711a502de00b80b689b7005c90b44d3802e4c3a255c017252112a600b926c894b005c8fe4185802e0612247c01723dd112e00b91aa8257005c095402b802e00aa1f0c0170b190f7e0e984ef12e10f5e31984ff08e50e969fe94a086bb06ec9f7435b8fe61152040c08108550d2e33b84dd27b90cae0fc8f0704423ffa187cefd03fa3cca184c1a11d9d096e27183ce830f06dc0c3425986760d6a119c0431f9902ee05d950884231dbc538420f89ba51f20fdc633219107862cb83de83b319cc1f041d181ce51fa0c8c017046a009c945400b806e002a0c3c72b15a905ce1a18d6882df0bcc6b3414786964c92088c20723a503e616c835c810310bc2a383fa803b009c07c801d041607ec0888147010221ca0a3c111124a1114439925712510446228816f124902060408737022217dc8f6854b0046161492b83fb085900760e881cf010249340a380f9003a005412c8918828f051c0b7c0f9039e02042fb9282828f07440e78081249a495c0a340f981f2073c0e68ff8828f266c222899681f3073c04081d1249a03e448c8321123903e61298027095205cc04087370222009c00e801501f221cc193887b084e01f443f81df06560f5a07cc081022225941668737038e0ac40b98027069a02b40b7893304160c9c0a38911084e03e44558915126e06e408e81910ef21e9c11c870109b20e920b7c11101021cdc0e382b112ca05cc01381cd039e05bc0c381df289d061e1938027041600740e681cf002a01f40c38427116e019c72b81fd0611061e01380ad059a0d340e881cd060225b44b888b31b76051c0dc806712d2132c08f8c7482df04440b9801d002a03e43d0807d02de0c9c4ae416f804e082c193816f116505ce0e881cf010249340b989ab0a7a03e448c81d312c105ce0e881cf0102493445d872f03b207440e78081249a220c0b9818712f1076608881d1039e020492682cd05e625944c8418783a2073c040924d039a36ec4d1866d023e13640dc87370222061c4b0842713220d844cf4187837207440e78081249a134c4cf417383a2073c040924d1106009c00e8015123201f403381df07ad05be01381cd039e077c0338e5682474acc3cf823a82230444013820b043e07440e78081249a084448c411183a2073c040924d0222048c4c884ab039e0744040924d03f62462091c1d1039e020492681cd04a6160c7858ff912310446091832d0222009c0e7816f03f6247495992a70f8e24cc0d492eb125249dc49280a71e1505be1298110824704440e881cf010249340e6825311de12ac7fe81e111b904460e7808128da0444437812308a205bc2fb88f482df073ca3041238102073c9418f0b0bee029447a41118102073c19692831e16028c05385f7111902060138235010209540b78111024615d40408027030e0764105817283b314ec47541878a7623ba0b9c57502de04442be81730246129401392b30f8e06a43dd92eb24ee266c97188fa82df044428d84a50aea020401381cf02de082c35f853f26ca0504785830f041e1eec48e87c706bd05ce25281cf0a81)) (q (ReplayFast.packedGroup 6 0x1a5434d910a913300ec42d4897a30e441424b8fbe912b17ec36383e0912722544498ea4912b224c1d690ee91270eac1e18e9c91231cec34e888f8a861ac205bc10d016d223684a83ff2131222e85290a10d264272444c6f90e2a16dc24748878dca1ae42fd488590fa1c5403f40b19dd63ce47a48f1f0162126c92c8024910716d4a944881880a415a429c8531e8921fe0378fc08dc343748718fb90dc2437a43ec6590e6a1bda43dc44914cd05fe0cf819702fd21e640982a890ef1c5438586b090bb21dc42e8b6490ef0cec19c8b7890eb15648ef854c8fe31fc419d833917251fc6664834516d5001e22a87f10e8646f4003878890e750f418243b3876634ba438cd1506720cec5a047e38fc61152437ca8314fa18f4542486d825e06b209bc5a3026d1a2606e868890d74294434c2991f590d6e3ea843306b51246274849090c3150c1ec485f84ce0c0a42ec3451969216e2ca8d1690b316549ed94e6809301242d793b890ab3cf42198f3a90a71a547a4484f851a191a426c3ff20e50df62ca83ff086646d41be4839a7ba1ad42d18542905b169ca7d4829905220b45038103140520b607f8101142d20a65068a4d01fa28822cdc5970b363e1a413c80909862b2240cc19f034a03d23e4c5830f9114560aa8514902f027401548158b061442409c0eb025d204638d8516901b167c01e93ec8fe71fcc90d480ba6c64e6a404cc4b15a20b646194807825612d23f9d36327f51fa614c910a8fb313cc13847d18a1e1f223e7c7cf1ebe088483647cf844608bc78747c98bbe0fea286c50d06111f0e28783fa8f8328bc2268bde8f7f32bc53147bd8f72114c54747b994f2113466e47698b06145a090c6cb02b9042606e8167006e04843b481088f5b15ec02b805500360bfc1a993610abe122c18a82728f4f08b43ccc22b1ef90a167d48299050a42423c2c3f10a251b9e6218c57181a4a9c61c464d88a64952310c09907f1183619c8253189d05b6131816c84c3492c2ec842a835706441254161847a4d2202dc05b00b206b2045c19f23e6465c3068440809b0e8c208859d007618841b580db0936471c0d582890f321f4c3ec81b1236605843d4882f01620984326811d0d7e1ca437391bf1072022c02687848f3b0c440d6479b8e4611ba3ccc49b0fa24844012478780860dea23ec78708fa3fac24a8fca88fb11f423f8fd28f0f4e9c7fa47778c1210fc2218df28eb301bc1ee47578cf235b2393c1c725311c7e9e986270c521af2388c67709ba1ada384cbf70a422fea004c00924cd1af600486bc86e700241b946f180121e62372c0092a051b26004950a8d87002498f46b980121bc2359c0091b051a3e0048d848c9f0024989462f80121ef230ec009163917fe00488188be30024a484591801216422e1c0090c5d16f6004948c8abf0024a4940b9801202e22acc0090d71155e00485bc89e7002497644d380124cf2076c00901d912fe00484d2894b002496144a380124bba245c00923cd11d600486c888db002491b4419801221821ecc00909490f4e00491e286f700248db436980121e6a13fc0090e4d06b600481ac820f00243178d2c81b31c2426884c717f9035e5ef844517b902ce1d6843300961d6422a40738012073437586ef0be248dc1f0406fa68e1b92006c0d902c20422004c00900de0032018c56707c9003600480b3001a128c6ad400d845a350a003c56b0ad20f94003839c801310646ab81fd001202cc6a9941f07a64edc0068e1f1aba08a406b400d9aae00240598d53283e500c018800d0d2609fc70b4031a7d60036006803f1aae11b41b487d50e8e165436181070b7d00266828475001a00fc6ab846d06d21f543f987d30e861b0c20c810706ee00c40fe868f00e610cc1ce800906f60f64051845488eb00341bb83d90456373a236c00d08220ffc6a6800d0822103c0598d53283e356a20cc107001a00fc20c8d570b2a539c9ff837e88331f543a38107001a355c36185950b81041e6ea800d801a02cc6a981070c390e065468cef089a2a0a13fcd9b04523542083c0450ead00362368033001a00c46ab86c3040e48f423a83a10d0e4b9a006c00d1a52041c6ab80310d86081c36e81338b2e4b92083c3811aad00360068107077e355a083c1071a621e9c01886871aae4edc32786c325ce1d540208d1d0266348a083c7110ab21c7c31d8106826702cc6a9940b026500363d3868704fe00c4388871f1aae1abc361800d0aae0f1601992e6875f12fc2688afe863f337c2638afc84ff0f146ab4233819a04420d5c59d0f39069e2268bd083370bc45b041078d5e3422018c19b04fe069c01881070526122c03784f30465041e0838ddb045e350a083c1a704ee02cc6a986f3020e0ebc31693d2820f02cc2514031806234841498786806300c40d3819b020e01bc2ff8d50820f069c0cd855905264fcc6e940319aae0f140d393b704021b0c13f8597006203dc35981070356170c41891ad18ca0ab41168dae835708042ac831e8063355c1e284190d861564245803122f648a20d3c1a71bba0a4c0378d5c834f0a5414c86b28347008410d419b8eee1c7c38886b10abe15640d581a70336068c68484e31b7d1dde2af827f1b42069c38f93b703ba0b24002877684ff09fc12b83af0d651e9650784c514211ace0378d428abf157c147828b1bb9) (q (ReplayFast.packedGroup 6 0x165c6b8896e8aff172c001c25128da03249a4822f0afe08b47a28f3d1c56081c001840301651c4e941822b29b9172e2e589370e260944129873b0f321c4c128873b12be222c39b870b04a64a0c48c933910b91e661818961078e234468487988b9724dc389825104a61cec2e587f9126e1c4c128825324ae1c3438587370e76257c4a78961209e4a0c41f8c5b23f224624a7c0c900f20f1c4a788d112cd253e41f81ef129d259e6849161219e45f4219820512ab2ad45fc82f317a1253e4a188369297122c041493784a2094c92b873b0e2624dc117946d12c20f1c181894f0f4e3d02445c3c71116252a49bc95f0b96001c2cc45cb808a4d24827883f0b960f1c445c94f123d172e3868df710c5001e1b580c91116250c1178f2b1e66166c2e584330b5a001a445c22d045e3d144458855040a2f7a445c83f078e23441178937080651644458f68926f34248ce8f651ef610b421982050a36493c5e8488b840a51a2412c91b123201e42be404d904a013241bd0c30fc64042389c25104a6495c38987370e76048e4af81228faf15bc2bd865e886f000c3f184368f3f30646568cd506bf4bac3cf835e8247032421c8123079a20dc3e7915726921f5a41bd4391af20f341ad87d7269225bc73c47d7885644b43eb820717b9048e21c80d301a2048c3fccf5f045643c2091cd79287203241ad85ad02464d246e387f91116216c2e088370f2a076c13b8dfb0cc64522445c20503fa3cd44b38f088ff34d246e382210822226410281fd209e259c8004123819250e41ad8d79085644b40918f5712aa3daa091c0c90456088409183c900f201ec25e919d128e07f43fc888b20e11fe6046843308aa33bc6788cb70ff24564a13488ba05e430c96281ef057a222a1add0791f0e4514a66934929ce0d6c8b444398192088c1178439079a25d47a58f5d1c5e103c103893692eb2e44117822d044650e44ba934903ee25bc78c4975885644b4091896c92df081c6974439845e088c06980d108724d243e78dc71e32010420785ad10b608140fe904f1df6259e962805703de0af42bc81ad01320fdc1fd8505085d10e606980d1045e088c064842b225a166421c8dc712ce3c422ccc22f0aff08b479d4439845e08b411180c912da048c03c807b233a251c0ea81fd086e4b140f7857f035a0af479385991e5510de78085991e05048e6668c19195a2f7421c843703fa048a4b6cf551ed2259e0208599886616624b1c3ab0746419c1148f5492bf257c3e783ab20f2088c117895c92bf259c4b1895e92cf259c4b5c96b22ae0f0c760496b87560eb47704967845e259c71b8969875638ba4b3c3c3075a3d724b2c96320f20eac3e749638742258669d82190ae20e424afc95f1aea08ac86d495f845a436a4aec7cf07563c623ebc95f12b9166620787d70b3124de49b827720e5257ea1d8eb492bb3b0475a89551d95256e156883e92b3399c7608ecb0fc7117c21987e292af0bd41778cb28ba30ffc048c5d1012210cc9d9845e92ab10cc3eb8ab892a7077c64249519e2630fa491cf5107520ed47a5491b9236248c5ad832f16e1253e4688d08929b0d4c1f088a909e604a24a5c2530cce0c0c827494987ba31124a3cbcf17d647945ce47998f3244224a2ce39080a3b2a4a1d263278925061158f34927f08b41178f24927b25c426c8aca9277493c621493797522f345ef8b9b06664a5a47fc351062223fa49acab1098e2f8a499c2211b3924c68f98d1e8f3b0d4c3ce492f95522abc1738abc925b08bc719492b976a2afc1768c0a8f3b04b43ce91ca925350941169454924f50cc34c846d03e12496096868304c60b2a491c32106762d8a490c325154d24766538c95065e32f248dc339068a0cb464e4919923232d41978c928def1cdc37b491986760c846504797a76a1e5c2d849178b2e34ba306c3450c1921361d1884c922b16f427982a892270ccc19f834116e124462f685f3091e23aa487ccd1183232b49538c9e921b22a4163490b808e51d22f2c5e507c1242604b821a920f16f433246d186a209fc1e986d0920b150c35749038a764d0a480c3ff1ecd23fe0d688fd81d61f6247dc6d71abd23e637286d891e750a499644b189620f22478ca2b05a62812452c019114923be2e1922c8eaf1cf43ab48ed80b607ba475c8a904fd23a617c869d0d61239e03e80450791239618593fd0d3a0bfa471c67905f201fa470c60b046a009c1aa873b0a8609fa46fc4bd2101237665e8445198507d623681f491b709fc23688a903e9236615f827e824f476c09348d5892e11f2469c47d09364922467ca69141a0b6452c48cb8baa1b4636883e091932c7c33f83e0918f1484a9848c58e5218ca461c4e91eb61382460ca2114d236b454a480f88a21c0e2268cb68b5307042d48703101d22fe0c5931c917b182c11a802706aa17cc430441d883a14742908a94917706f450448b9802e162a45bc48509363dda45ac0ed245922ce7768ef909063bba458d33327f522be2aa94f5085522b64568497093242ca456d0ad0936435224ac4951f6922ae7da90d5090e431a454c6810cfa0f823d2ca970f49177e2ef827e8d531a8c354827e914f1a742ea8372914b008409748a3896209fa450c4f32341227e35286ad04fd227605c885c9137024c063488b8afe06b234bc88b1136445434b91069137) (ReplayFast.packedGroup 6 0x7403c807b09de15f42bb806112b2256e1a985fe92b30bfc1a5868f27a64dca030d3ad0c320074030895386a623a633c86e511d101862a6810d278e4eb400e8061069648b4347871b27561fd428c4061821a09dca05851b278e1a1c30c82cd0542543c916812f0d1e134c8c893871b2a1abc25e86c100c23c4c6e58ce51bad1b067fc86c0929f14ec5bb4173966a2ac45f48173175125165588be917722ea45f0811d1c811afe92792b325ae1afa371ce93040e434235fc5e70e661b8c35f8d0d0a6a2e5249bcbdb0f8f1cac90147978a4636b4686477f8e760074482435986b21f3441183dd154a1ccc3cb8a2324d21dfa3cbc7c703521f2c3d9879726be32346e08c148f2f308c6e08d0087471e5c1d1906a88f3165423c85be92470074455c71f111d164e0f782b28813477c2a84061978a2f4c2048c02809346147f687cf00c2164c02484991155247e372869c922f512c20a840d10c911de20284768f3f35643cf893291cb1054200840d1e99233665c855b07b922fe1b4811291472b2c1ae8c4491332bec1ae8dd8911724cc1db886c90a336546b9885110db10443fb4863891621b2428cd9504420e8c6cc48378a6a14cc5a0441b971e106a0a5c14b1c61112641b8449089e328c67692a7183920de0f587c7035220dc222853916e920de3fb8c191b82333241ad2570e8a035a35fc51d0a462e4a295c8350d7e14ac41b46bf979e2acc0dd86be906f2f645ea8bd717a61ca445f452b8d7e06ec55d8ab50a562ab235fc6c525b21afc5e3483598162afc5ed8c03180a0bcca7047f98b7a197a024cf8d0092390a1d4c3a91dae446c1d5913a87530ed41d488cc8fef2f744a98c188fc736546ac86991c022fac22480d68fb70f2c4918221076a0ea483147cfa09a08847994799a3ee166417182eb15e916662cc89708f2f419c1108f548cf704ac53a90270cf61a7a3c4c3e10cff19fc2db475ba01207f4857472583f240ea2ccc2f505e22b1a2c7c40d08223cc222dc8a310a1115682382211e4d10de2d28d8887973b5c491822120c903e612982510606199c8548dc9183232146698af917ba03e465643b98c163c721beccf900c232e45be915919ed0d6e1a881ac84d72cd45e6928100c107de01981cf8b2e012209fc3cb07860ee485741238e1a498207cc1df01f102ce2c78cf6800f0b24a8282ca8007001c001896b0166186c12880c90246455c7af8ec10f9e00bc2cb923b00920064a1b902a8247001c001896b0166186c12880c9024650dc00c923b03ee222c83c412392d6048c49b896b02464d244458916824741e49a481228007001c001403b88063da2003c0070ff2001c38982510166186c39286050076034406986070e2e1c7412981cf247645e404b81ad027e251c21b8d3a841b165c01c85bf0eb602a209fc0c904a202cc30d8f1d000e00ec4b29349024645e40e7825304d604fc10689430b36256c2cc426b84a2001c01d82530f31083612891792692073c129813f080a08ac87d413f808a3c74303871d019220dc8ce883f0252218c13583830951048e3f18f868077001c12880b30c363c7409191571ebe40ac8908411007616bc1db894e82470dac00382510166186c78e860524ae50e41ad90791b8e16b41d581230d0e16fc41888350e8646b43ed94e706fa3c2478d8f6b1af22ae49aa805103fa47541fe8d8d23760fcc10684fd0f12116c7ba412386b6001c83c943904a202cc30d872524ae094c0918f1d027e0c141d585ad1b8e413c41f82ad08aa166678482050f2d1156208820511310d6ea1c80070166186c302825101924d24896859906b616b447286870b7e20d43ed87f708aa10cc6b748e581920944059861b0e4a18140038599269244b42158f1d24ae094c8ce8837060a04fc0914599874234fa003c0070b311e7e2d78944802f01042d7894e800f02cc30d871d000e005c4a3946d04a2034406986070c0a1c9438b8253039e48ec8bc80971a7606b421bc3c70f3e239200bc0070d0e0944059861b0c0a005c21b94391e1a247c20785ad0b7e20d43ed8ab8886f0944059861b0c0a005c78e80c9269244b421b49458b7e25cca734437845e25b421b9518802f0e8469f8962800f0944059861b24ae094c4af8017000e51b248fc223045e3c62003c0d101a61c9438b9349247645e40038097035a0c0c3cfc2b9063510e63cf8ccc802f094412992570166186c392812304a202cc30d8605128a181c92b8253019210e448f946d0e3a01140e7923b002e006404183c70d5d251e358937d0d6d247e78e871d044608bc48f82cd128e4d247868f191df6103c02085ad129f07f442d4947885625b48968947086e07f4781491f8d62007400b44398e4a04fc4a28f1d0e3a0c1421c8045000e4d24827883f0e46218c1e38d09123d25161d08223045e34fc4ae45cb8b2e0d7a014c02909cd15fe42e814f12310d7e019896e82232f7c5cd8bcd06be2fa2059c73b04a609444af85cb016615fc0884937911607da088c7f9019204447c3888b1c710446064822b060a09dc753811122251f8e8b49039080a1f8a48bc94512b1012610080488167172c128895f019215fc49b80b320f21f3c0fb82031ae2245a059c0c9126e4d243fc80b30406081477040b39ae202cc7c38e390b3634ba059c22b21f63a9c20280b2926f42ec74b90d71117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186412883bb0e364e1c11286590eb21be4a078d951ab2222c6b9422580064e1c1298667060634f46da82251b1d1d6603d83a100060eec9c38d73011617cc34387df1b2a37a43cf43bb84a24dbc001808b0be617b403080d30c32185c129868d0eb210dc69d865d265a1eb4333830308aa0eec33f84e68777199c12983030f9e09447978c790776153c436830e8f5b007432c89050a86223c44f85590d964a340ae84bf05511d66001825301161a342f9861704a201e403d81ef05661f7c1e4867f09c501de88b80770d8322940d6468d8be617b430c8617003a218424784ab060609fc31886270549022e03080d101a6000c129825901160da49a045ff91be41622a4c8710a9212c618c84b08a93152419c833b1709152646e834516cd143e3ac806f0f8e2372248c1fd28590df686d8ff910e103e69a4935127cd022e001825300c209649d686190c2e007407c88e90a92000c00e8619275a094c030825901f223a430b83cb059a000c00e8619275a094c030825901f223a4045865d1a7610dc06880d305520ae415d8263035a1af448d815d0a0e143c95a84cd09220df207cc00304a2022c69d932d0cba10dc9e393ad00c2094c2ff868d01f2199c1818dc910b91a3600193ad01164f1c69d865d04a24cb42ff92c50a9e10dc129806104b2185c00e868d05560a8c34e8275096617542a98373063a1f6c426468d8006094c0308259275a185c00e868d0d3a1754354468d859a000c9d6808b278e34ec32e8251265a17fc95292c50a9e10dc129806104b20344069805f0c2e0aa425982750aa61a3425e889f062a06b4431811b095e226478987f08d1b1974a4f87db109a218a2ffc01d0fea538c25982a88117000c129806104b24eb406880d30c32185c00e807900f6022c4748549275a4f1c12c801d0c3223a430b85ff07960aa223bc1fd08ee3d122ffc61905720aec13181ad0dca1af40aa86d88117000c129806104b2186430b808b0606152615583cb8b461fe2045c07b00f2000c129806104b24eb406880d30c2e00749c7808b07920ea645382aa84b30d449c3891b025f35041108d908117186430b801d271e0f2435286ab113e022c37282a9035a17ec0aa83152411022e35584dd10f101de0aa862080c3022c92b80030be617b403080d101a6186430b825104a60074097830504b2010c03b818109de48748cc868d232e10dc6fb92df121a153c3338dc906e342a43fb407780860c1437981170bfe039c03b91892471096603082530006094430b861901a6034404585ed0be6495c0978305003a347c0c18931033a06840a7868d0a361bcc37686b9231224341b888c90cce42a46848948825f04bc21b8d3b265a09640218df7099a13a482c83cb1ff2035a12ccd1f0306068437993930d720aa415d8302825f007403c807b09de15f42bb85490dda04349f3802b013a4e1c96f86b9035a36a4464812e81170964045825100064eb4962806101a634ec32e932d0a9e0ea469d8253060a000c21b8251275a4b1430c8617033a053c34681510586538c3d6425981160344069801d00f201ec2be895b0006007427780d300f201ec2be940b01ee022c0308253060a4f1c99180d100be186430b86670d821ff48548c45185e2b2c6338259023a06ec6c047fd80064c2c92b87e38042445a360d31723120d4447e84d28117094400193ad258a018406880d3011610dc69d932d0a9e1b04021808300aa495c269911700521eb612882530cce0c0c6e4888c8d83000c128808b1a764cb432e8437278e0184069825325321b04014c02904a61f6c46f891920b11b0618182750545022e0698079003a01ec2be8003278e185c30c80d100c213bc2bb940b021a4e940458353035a04b42e8c4e3079112c611594e910c90c660fe822b1eaa0ffc7b4408b84a60c0c15293ab04ea1a3c0d684b110e9018606980030c32185c129801d00c217b42f992570a86022c18c83ab05fe0d4c48888870f5a48940c143ab9a76445c21b94f70d621bcc37587e306e50c6600e84ef0de64dcc35c408b8006186406980610bda094430b801d0be6150c2ac821724ae5034471865920464f9c04584370cba138418c857b10c235cc6ca88511a96351c6aa8d370756174218cc95908e23594912408b8006186432c902311c600742f985ed0a86503403f80d30c2e094403c807b09de13740f7857d0dda4fe4159829b0c7212aa030c06100064f1c06986190c2e19744a9808b06a619e42af86e50632053c1d4d30b02f50c661a985910db21f940a8922502f5022e4a9825100064eb496280611a764cb42a7865d086e4f1c06880d30c32185c129801d05fe09c404585a30fea17ec2ea87fd111a37241d490db05161b041b9408b8cba1ac443b8f5b0e420c64431808b111a257686d83a3843e0e8c11583ab1e1d254e00193ad0c3200744a9827704a2000c9d692c500c234ec996854f086e4f1c30b8253003a25743fa869d0baa4ce436083730d521f6c446c9190fee31fc446495d84ee094400193ad258a018469d932d0a9e197421b93c701a2034c30c861704a62564021808324ae445c36080550916134c0bb81510c3a1b0c152884d07521a946b284e0909b15fc95a87f68d83000c92b911704a24cb46ca86c110a2352c4268d4692b30aa494c827480c3094400193ad258a4f1c06880d304a6) (ReplayFast.packedGroup 6 0x17cc2f68049009a094c00e830305fe150c32c837d23ba0e3c0cc82a900264a3435e437d84a60c0c00180d70bda00742f9854305fe503425e82cd020f000c026825101ae185c2ac92df04d617cc024861904a6066495c93450d7a221c365810706fa07bc00c80b924ae445c5ae92b5195a1124699437d84d6153c48b87f6820f2f045e68b9b254e2f9206bc003009a09449d681f101ae50cc0248253020e16948ee85fb2572347c2ec88710752224c63f41078006013412893ad03e2035ca19804904a61d145f48bcd17ba31fc19d90a92692041a135c26b1d35035e026819901ad09ae10f939c81af094c17f830300064eb4024804d0c32185c00e837d01ae16948ee838f0bf64ae415480130bb2175418e861c846f1d14085cbe906762f3206bc00304a60c0c00e8619275a0bfc1be82370d4a12f402692b9059a09440f88049097e035c3a283de81af3a6c135810b01ad12fe0268477a84a08ac12e43df8006186430b825310ba24640e28875030108de001804d04a60bfc1818251275a07c4024823686fb1a8c48f423780064ae430c825104a6527c3578715046e0a6c18d92df1e2a03641bdcff9284908de95c8d1f055211bc11b87f11d3650945f04049809201340cc4225862a03bc13a4049809a08940248173079e000c1298251009a00741b8866706f617cc2f686190c2e0df438a93910b6d0eee61d844518790eae1908339168d0ea6792822120890df600e827f1192138a1bdc01d06e212f42f986190c2e07c4346848f095650cc13f86310b7a2c7c8c48aa912e22e9c5d881bb06c22eba1b8c5f30bda18642a1888f0dd61af2024c2250742013400186190c2e094412980c9275a4f1c0f8943302e616942fd85d90dca0f3c25e83710cce1a1425694090ff24ae468f8e1100910dc62d285fb0baa17649d6837328124ae41b8831d0de246245548ba5175e2e9c5da832126690dc600e83a8836b06d482d4225809a000c30b825104a60c0c17f82250be61a341e687df001e164a112c2530606000c026861702e616942fd85d5113e0f3a0b9c04d0799022e41f90a908b501de2d1865e80c3176469f404d8006186430b825104a60074045804d06a601dc21b8d3b0cba05cc18280610bda17cc48888a90af61af42ac86eb0d9609cc1fc9189254a48e42cc8dc90dcd0186045825302e6000c12880771a764cb421b80d300c2034402683530f0e4eb49e39323258a495c1be9117044905ce03b865d1a7601341a9806101a2034c00186190c2e007433c855f02e624442ac86eb0d96057435881ad057a0aca0b9c04d06a6000c30c86790dca094403b8d3b265a10dc045806104a64eb42fd92c50b461ac435782cd097a0df462d8173063312442a740778116018402683530006186430b825104a6007403b8305063217b42f988a924ae1af444385590d964b7c9f3871b14ba138a18cc08b04a601dc182804d000609449d692c50e460c642d283c70bf6176478a83df28d10c66026808b04a601dc182825100064eb496287230ba10896182854f044a244c43883190b32116a112c54f060a041c8ce84770df224ac7758f391e923784427410788b611542088f2480ef01ec04580d300c2034402683530f0e000c30c861704a2094c33c855f00ee17cca3d85590d721bac36587df24ae4b7c35893e7020e0b344a880b5a56a106c37088d3119901de030825324ea013400186190c2e157c35d83530cf21b9403d80790116034c068878704a200742f393ad278e17ec96285a30b4a10d4358950f097a0b3492b807701f200849168157016a1524287415782b2055c36c40f986a6112c01581ad01de0b2a03bd3c72692445c07c854f0042246c139952b092248e2026c08b0006094412982ff26de013421b8d3b265a153c11286670f9e115403b90a9076e1fda112c04d04a6022c17f80d10006186430b801d044a17b42f985750a8652ec1d5422584a24dbc001804d1a764cb42a7843704a6022c17f806100ee0df463f837080ef495c88b404d84a24dbc129808b05fe018406880d300be000c30c8617003a0e8403c807b077612f41e39257097e199c112837b009a01dc854845b265a4b7c04b88ff2461116e2a787cf002e115203bd11727ce01dc365845a809b4f1c991804d26924cb496f809711fe42a40d69189023631145a58339114501369e393230bce11547f6804d01f242a467f404d8de2246c83e8fad1b663c940269096897f0eec92b83c7097a01ec03c825126de094c04582ff00c2034406980030c2e00741a582b30aea4f1c12c93d30aaa21dc03b8d970a921554043841b10fe493c25340778bae01da1ddc25301160bfc06880d30006186430b82510776199c25f85d926924cb496f809711fe128c91893230bf646242d291cd215224f225fc0d300f6022c0688061077608941bd866704a60bfc0018f150f9e12fc2f987df079112fe9e393231fda1a4c4b8891310d10eee129808b05fe000c00e93dd0d6a20e433985ed27a5022e03080d101a6000c30b801d011617b42f983bb06a622a42ac86bd0dd61b2c3ac8d3b0cba05740d684bf05560ae4154475981160eec1a980030bda17cc00e88a90d7a1bac30b86191222018406880d300f616dc45f943e8e37234478a8cfb080240cc26c84c5088a2c52200c6f91e7a10047a146f9844222021ddc0030116)) (q (ReplayFast.packedGroup 6 0x17dc00e8049084a13bc12c8421254a0e142fa85ef0c324dbc0f781f125720f3c00c801b0af611b425e932d0d76044c09281b501520ea4333892325260a8c31d84b30d7e055c662412592361fc49a8815701f308ac10f8f16815307bc02d81af097a07c42bd801b03ba0b3418184dd245a144c1ac8b6d198901e60018253005217dc00e8049084a13bc12c8421070a17d42f786190c2e094405488a90d7a01e495c85b7024901e645480030c32185c12880d301a201e407c85b7025e027436892de82af14743c040a98842109400e84ef04b202a495c8125079e19fc15984e2821312040844125803a0f843b484a325be246c1bd81b5024a054e9ab8b3a824b14742998c0881530f1c054867f0566038668480b9907e0c0c8e640a9803a0f842de84f3120a20fc18182a5231225c434b88710fe2035c29a900c809301241e6408986264b7a03dd24f126d012600180290bde17dc1fe861904a2007406980d100f201ec0249371258a07bc2369257055a0f240548429017202240d6812d024a0af416083d709c616ac2bd83a10d0e4a4c9e9827702a641cc1158f211e9e3d5407085970f5e17020a9c1530456075c55c87d30faa1ea43a385bf0631054e1158f27040a3d52054c57b003a4d24054815707e206b490582c1062d02a622587c303590226001825100920f2425e92c50b6a16ac2bd861926e211b403c81ef00f60344069805f005217d42f785f707fa185c129801d084602e40d6811b057a0b04225808b01124b7c8ef80a902a6197c8c482a5155225c40b78ba682a70e8406486871246154413b815f20e6054a054c0030c32185c0248251258a16d400e80d100f601e40f7802908464dc406985f70bde11b405c81ad01164b7c8ef844b011204b41e485ab07fa138c1d080c90d0e15440af815303aa075c55c87dd0faa1d7c3a380a90b7e3d120a9cf39041a439205cc57b02ae141c01581532415022e0ce809d0895012600180290bea17bc30c861704a2007404588a90172012218ccf2301c23dca11bc9130333183406bc91316920cec5ab404981160d4c06880d3000600a42fb85ef0bea007445486bd00f201ec07c812f0092186430b8253013a108c11b408b809201ec03c80d101a60e8400180290bee0ff4129801d011606841a88d73270e365412c882509de108c04e802b021a0bfc34c8d59291e24ca045c04900f601e406880d30742000c01485f50bde17dc1fe86190c2e0944129801d01ae02e418c84230332022c43883c90afa15dc26e868e8633000c2fa85f704a6007411bc4ef009a246a0ccc003003a094430b8619005217d412983fd0bde0e8406b80b91ff2012206bc0d101a6007438a88c90a8620fc181845b265a025c36040498742000c01485f50bde0ff430c861704a2094c00e80490172035a0b9c2f90c81035e001810701ae034406980290bee17bc12983fd0bea0e8402486bd003a01e403d80f9025e06b408d805f0c32185c128809d08460fc427781b5154a0f242db84bd129a0b341ae831912062f6a097c19d02ae18d41654107a70e04ba06bc253000600a41fe85ef0bea0e8402480d101a6186430b8251003a1af405c80d70852041c92b83c905661f2426e80210132218a083c83f06060ea206bc003003a094430b8619005217d406980d104a60ff42f783a1009202e435e807b00f217dc211808b0792137415985830aa215f42bb868e81170c0c04540b9a5be01362db86d0809300742a188a9107e0c0c80390a1002e4252014c00300524b04001804d257200a42d2804906a6186430b825104a6007406b80b90bda244445492570ab21af435c92df0dd61b2c08385b7281250fc0b98333064e0cfc5ad417387760eac1968b48820f106c0da40b9800600a402692b901ae169412985fb017217642ea831d1235035e00e81c509de502c0bd40b9800600a42d285fb0bb24eb4026825101720dec9cb81f2817301241a980030c3200a42d285fb0dca1a0c33585d9009a4ae42ea831d0c2e157c2eb93ad04a2094c00e83cf01ae1da420080b881af12f400185a50bf6175c95285d90baa0c749e386190c2e094c2f3851b0fbe14ac0098df081732e745e78bc3254e2fba014c003009a094401486170bda012400e85f31152156496f826b06a61ae435e86cb04a64ae40b9925727ce243c95a936516b900a60b9804d04a6035c11b80d7000601349a292b9005205cc9d6804906a609441298e9b17d22f345ee810703e6495c00c80b917be445c59a80a710a9041e74d93450e4606fc1648be317ce19ac55881bb05e6132c1b090950b0a191a06bc003009a4d1495c802902e64eb4024835304a2094ca1981f324ae1d1400c80b9265a445c42e83a9282e080c37c8e24805301340148173106900a6001804d268a4ae40b993ad00920d4c12882530052035c0f987451139035e0b98003009a0944129837b041247ac9a484b10e8a10e2014c003009a4d1495c82cd02e64eb402483530c3209441298e9b284a0afc0f982b724ae006405c9117265a0c5c01483530dca17ec2d193ad003a23a435784bd01ae32b466a8dad16e5035e95a851b03a624ea024c00300924b041be80d700920134001861904a2094c00e819925720dc4333813f071e50cc49381ef0e2a003c00c8b97020d0e3e5e68bdd21524d2490f83a906422f021bec00301ae) (ReplayFast.packedGroup 6 0x2fb45848cb90ab60474921475f834205ea3accb6116dd1d5637786eb0aed1c6e43281fd080a44aa064c0c908551c0e504844d15e11c060ce94c08b3318642d1891503321fe434085988df7196ca5446f992e219644b88ba305c22aa221cd4ef09c503ae0758438891f19fc24744ef8b6a11f630385b686c30d8423e849909dd0b3e55582cf155d196617a86588dcf2ea41768ab08dc30ba45db46d9940e131c52746bf83d20aca2efc5df0d7d14365458581259103b628680ec8d7f2b2c1778c4486b74af431680ef81de03ac1ad826e8bb7176c1fc46b385a22b8a357d1f705a62ef234fc2e905c60b4456c469998922b3c1778bae8bbf0ba41718aee841b1ce410645db8bb6177a287cd1307f511b623687010a1e310a346c799125e1a34347c2f31d5d1a36a7e8bd883eb157c0fa43d9803a0f62342c3450672313a335c7e505fd199e2af82fe8cbb0b8c1748af28cb30b7c5624403882e100c7b346418c1a4d222bbc35311d50fde2bb881687eb0fdc1fa8581096509862bc85710b02098231cc4e30c63472c9e193268c1b4ccc8cd43ab8bc20eac10d45ff8a6a14cc5bc45f9a51a21f22f2c71d0e2e18e423141d5803a01f40ea83e084a31cd412845cb88c61102030c06128d51706009923e88b7497c22d457d98c2047c5654267834a099c2da445ba852010c03e845b136a1f921b5c3b710b101ce2fc80728317149c0c5408f86d6023a260c01d0af906c60d884c084a71c3412940378bda22f2006c03700190b6e39882da8b7f06dc49c415982b21e122dac01d0d3d089631a82248b6713f420f857107f200842b984708b3317cc2f6801d07c103560ee80d48b27000c12a452983664142260c11f098108062948e1283cb08040f244fb803a13ea2c7c70314c9161681084051e0115fe2d787548aeb12a42db454985ea29aa14ac293052a3eda29fc0c7035914ae674844d14f90e4600e83908a1f0bbc5644503921a0734161440d882a103479c404991ca0122277c48111aa44da25fc579096300640f944ab98022f4c1798ab689470bc41778b1688db1c045d4445b9c3614fa200c58f080210547934449897a4e8a21cc0ef0359102654d8b2d05ca2cca1f8c73b0d610de65af837887bf0fc41ef44018b1e42b21f8cbbf067a0c8c5e543df9682429c59943bb8e5a4f9441d43ab86260aa21d1c5c310290e4625485e4871f0d7c699437d812e08721bccc9516ce0cc465e4361a492234c93d847c86bf4cfc1af40ed81da1b0a1afd4970a6614d45c240498092467c48043598be61cdc255848f163d0c66254827e8583232413f41878662061a142c7370df5096630585b284a7073438a88a9083109462a189050dd609fa11bc05b03e506860a881a0841b1b2c13f407f80fe22120ebce61040e3aea0eac057056506860d08309029e23e20e2c1c5040a080c75241c5a142081c74340a9815208140fc901c835f103c20b8f3883331af437285a30dd617ea0b9c5ef0bea22aa0b7d0cd040e3a42092c8a90b6d0446021934c80ff15d433a807e821f1814303869d0b15041e0ee81f101ab35cc23640d1a7b2195c1cf40c98c36320c3d540bb8a06153205bc421279d01864ab8aed05e22c0a024d19f1ea500a64548da6802f001c18140038092000c01485f50bee0944129801700c24ae49a280b70e8a10949b280c90e8a109409240b7803a217448c8c5b038a347c269810f016d01860248003005217d41c88003005201242f782511a7e094c00180290bee012400b80d3074615fc42e891918b6347c1a8810f1295005e0248003005217d42fb8251002e109403092b926ca02ec064d1c9265902eea1681b5019202ec103812e81930f0c0974061800600a400b80490bea0e4200bc25100060184014801708524d242fb80491d364ae49b281b501760deca1692d3268a041c2fa85ef07fa186430b8253003a032445486bd01a213842f893270d3e142431b83172415034600180290bea17bc00e825304a2185c30c83fd0092041c03092b9268a3a6c00b842926ca4d24969942d0bee06d405d837b019222a42ff877f0d6e16f417c93d281934d240f781f118fe003c00d85ab0b6a0ea408986c9060612ec34384e1112e0de205dcbe90a762cd200bc00300c2012401485f50bde17dc1fe86190c2e0944129801d019202ec00b80d1265a4b7c6f9801901aa07bc0e288a90811034674d92d3285a1654097835f20a9005e74d9425002e082408840a9a00e07f485040618052000c86d8107009217d42fb83fd0c32185c128825300c24b4ca1680170b2a010455c92c526de1f542d5874710b616fc102868707521fe415b941b05520c12030c0610005005e86d92d3285a005c2a7407b803a06040c180430aed01e60d0881080930e8400180290bea17bc2fb86190c2e0944129801d0bce03240248421084a13bc12c80a911521af435d8079268a0f3c25e816f265a4b7c6f9808900424ab406a890d0d8606bc166932704b60be4068823700f63a8c103910c82df0494a16812f0b964152097ce2b044239ba068c157198a1e5c9f04079800600a42fa85ef003a02a4454825100f2094c2fb8049084a13bc12c8421254a186406980d1078e4b14468857b025e197c6848f15265a4b7c3598489255a0aa4142819929b244143c18c6e825f05cc4a340a984a201e400182530052))) (q (q (ReplayFast.packedGroup 6 0x2df40518a7c8cd717ac55f465b85be2b72321c0d5046d190639f8c82886b10d41bc46158c2a38a2109c213049518561038f3281db03b40d645f991520b222ccd32d1e290b8e05380a5142909ce2af8bdc80c30b8c00e806127ba09cca838543021e1cec30d85d91e290186171827300c212fc78a455f88a228ba030c2e304e60f3c2af8593046a4a6c03085988abf09dc39f810503ae157c127873f0bf2000c78a91eb0c9917e60018c830c99157e0eb8003145e2cd40518f7b1e0a157c71945999d22402ca2990cd0b2e07922beca0514760bcc516455f8b2e1b742d792e48a1f0b7464544bf847a130c2c9816d042e12fc10a42e385c60f3c26642e38e76007413986b50ca6196c25493dd0cee036417185930c364f7433a8653000616d437d9333042113f625b8d08899348bc0c9921e898708f437e4463801e526a162c8a9058910d6a2e81f9040608bc711412f845604ba1d8c035007e390a1c7c79b27110de649f894106f10bb61768abd05aa2aaa176c2ed0d5d0b3e37082ce868f090491d42d78d3e0d1c56382d715890d1e17782dd185509ce1e7827282df13240b742d1871e10d416882e915b50b4e0018a4684e709cc1a382d3099a132400184c304e60b4c1a384cd09920ec400184fc8763000c17683ab88a628ea1a3c27305a6118c8fb8b0305d62b22169d45104e70b4c13991cd27ba19dc49a81d30c850b4e139945304e60f041df8e9483d30d3c0f4427385a609cc26442e38e7650cc90a90e1049e041a139c2d304e611b487083ab071d09ce16993fd242a0b8c1a3873b04e64f721a3c73d21c21adc33b83b085c70b4417482e307560d1c56c43ab8e7a438435b86770755132610189ce85a70b4c00184c30006132427ec4531409132690a93fd09921b8439d855e8993438422988f085a711b45d48ab105a643845dc44c388a628a2231c6e717cd116e55884d117c110d655882d317710ec61d884c315a10ec626482dd18650eae17482d115b6130c570438f985a2b2416e8ba884e7157c33b838e81d703ac139438f9012132441343799e4a08bc8514355a3ee0bac35943319d0e08ac714426788c610ea12fc41121cd09563ac8c9b0662332a003c00703d30d542c941d584563e1a05ad3bb2225001e003802980060212003c007000609540148303060a0a740ea80b5000e000c12a802906060c1414e81d50792000c12a84e31b7608f438941d5800e000c12a802929f20c14181860b0b4618642de85990323182c00e85ef0b6a22a40f485b6816b011409187e500f900a635586a3079201142d3807d0052194c316866a805301f402b85c10322007426d86a9049617840ea40078006001c18280290e761e0a048cf930f320ec2014c007060a0bfc3d58679000650a400e84350c2e1af425e83c70052095499986bf222e17d43e4402986de0c1417f86790d7a1aec30b873b0b820b3412a86bf006e02449e380b50052012428d84510db102d6916952b04e6471443a8183122602d2048c5e7003a17d421485b50da2146c279952b0db20f740e08c4f186e0cbc3e340298afa1c6a003c003005217e418188d1264e0f1c0488255266650a400383fd225a4f3412f400784aa4ccc2e09429000e143c27e842f003f19043894007860623443c1873704aa4ccc341845b097a04b4166842b0b1e007ca1f8183000e0de41c7425f9b1a097a048c0290bf20c0c34186bd264e000c2e0861911a2185c36186cb23be1b2427f845b28520eac1e383a104ce012448e8090877718f41dd4091809250fc0da818325a6525c24b80908bf3543c014430b88a21114533425f84be450420b8f528343186c641926a805300a40d0830b078e34242e8c7a7278100a600181a104aa185c18185c128520074133830b008a169403e819100ae092c2ec821b005217ea133c6190c2e0c0ca14801d0bea17bc2c988a90aee116c1d5943f049616dc13343b196463e4a185c5d10343000c1d8873b034209543c1860b006e0acc92f82a883431cec1d8830b00061704a1482cd04aa1e0c9e393330c16445c3cb922d097a0f1c35282a924821eb40d0851300920954999858f0dd20f721facdc3147d0ec617c80030b820ec42fc928d0bda17cc470825487630c2c1d883c70f2e4f621d8c00305f20c2c14d846f07621ceca1483610efe09543c19333222e060c3f892b487631704a1485e90aaa15340bd819723b20ec48cd83f487630ec496586cf04e90c2e00187af0c2a01141e3807d0616015c159873b27b213cc2da46158d5a1ebc17c80030b8250a439d82552666182c30e861528e51ab63e1851b0f5e0a6c1fe82f90d0e000c2e09429003a0e8416683c908de12f435686a504aa1e0c999860b0d7a17d42f7861d09e60eac36881d50b5600b43ed942d08f24b4a3edcf1307ba1dbe3b78a688f5f1ebc0019429003a0aa492e873b0fb60f1c1c193d90bde24123edd33b003a0f24217947308521a9435e85f50c2a486c12a80c10b051f5608e8c908f5f000c3d747c3878e10949ec47af855249043d6c04302f205dc00447ab89ba23423cfc40522c91c4ea3687128f333a7ca2b479787921e1e2d294a881233e6c7c78fbb01223ef23c2c1fd22190406081810115411e0e95482548db3291436c83dc8f03282c2638a7e8e3729246228acb18c254445d545858e3616123bfca7d1912) (ReplayFast.packedGroup 6 0x6022a0c01d0a81039607294b885d70bac32c45dd8c261afa201c41308050d3e308867e841b0d3c10642138e5a521a05ec0bd042509262ee8248813302643e842d185a225120c0c737122101fe00e807e82af055c9f0414da5d206040a684608bf30dbc14a43a7874e15cc919408b811617e20ffcfb3062607fc7c946f18de24c52412c739111104ee17a813a902f41cc79c48158e3a05ac0b48ee890233bcc7c284871ee120265a7834518ed0cce1998327068232723fec0a30fef0d147a1471d9f5a427c0b38f2481c7038c25d426d81ce09b2225d18b216509b669a844b04d91c6e38d871c8eff4d2c4ac41a3834609fa37ccb2d065a2e92378c1bd0df11ab60528a16849309246f9427184e21dfca7141b58d5a1bc207cc0f903691da61b48769159d19f62bd867d02510a56145829510d514663868518880f4c04228840685170a34145828f1f8d09ee13d92708d531aa485f47f1a1aa432c34990d08fb731343ed44599de23dfc2438f6e828f2a6c5958b3d165e06e40a341b1942a28e45158a3b140a28dc22c866f03610c8e9b48a1914c20c8c51247e99e86033475147e38026011c65543a38c2210ea04ec14d013901e62bd807907451f6e3f48fbe8187110c06147a788f6124c8814155902a144c0f68154874f4fe40a883a686a30d44465889e80f7071c03d41198cde047408c44d586a209b21ecc4d509ae2c3a159c2b307b118d631a818287ff0ffc18045418a820c220a9c83702a51e6e605853b167d1da626c8970891f123c16047218536532a31ac11701ca060229fc17708c5030e21e843b018650da1d3d23327f215ec3b4431580b60af429f4309833e065c0bd417982f20e9a15dc2b905760c5418481ac859f00741f585cb059e482a2e2cabf0a422aea05fc0bf0b89161622080bf29c511ae16b81d687834a1c9f343bf88d648b43f18d96876b1344565417987820ed41df8eb282ef05e40bb81ac87ff138c6dd857d264d052e2c2841107fe052a225c63526710c560d6831501d50b2e22582ca8b4316842cf8597228d123e38b848e8e371c6c10387208e3b483c103871c8e4345d489a847f228d1c768c0913f090645c238dd44d1d5a11fc75b46f798ee148463946f198e6147c62f46d78a3a14cc63d46ad8a621474631462182a2144a0bec17d0605183e23181ee8afb18dc9a888668a930bf400345198e2a1c7439082c084e3175c31040ef81de09c2267c2f7000d03b6096868301da4c9a251c4a319820bd4356412183e2035436681dd1ae607c40f788ed01aa006400d812086273e4493c8fe909063f420d1c5e10626068c30e446d8b061462233cdfb1bbe25c221ac79b1755100645988b7202a3d621dec44d16e90dc62298a308317062ca4442cf833e0c5a148cc87089a295a13ec60f08ce0f8213dc27b052209f47d1427b9f8e09ec84641bfa7121b5c31b419b975a1134514419983361e620b9c5490af9043e25686c8806b1e9c0b9873b021e06fc0ca8367006a0f343a2846c830f1cec001878282e700d408787a70e76133c00e9433059e0d3c127806106ce04140c983bd0bce185c1b88173033221dc200831d030e1bc48c485550df62ed429b81b48803000c8f58a9082e70074167834f06e21cec0b943bd821e00d438d82ce83cb04fc2ac41998e761a840cc40358f4e007401a87c90f4e10d401ac035021e1e9c0f283fd0e7604142aa840083cb50cc2c986fd046a425474390a1077a079201ac7a7003a00d437b87c983d20dc237bc7a7086a00d209fc01d0c0a181c45c4035821e04fca1986fd006904fe3d3801d069e04fc1b88435844e21dc37b42278e76007432886570952186a09fc7a70e760414a1980350df604fc1a08bf2827f1e9c39d813f0d62162c33986750b6a1f2209fc7a70e7604141a780870e3e093ca19803500061f24304813f086a089a3e4d4a10f4d043e0f4810f0f4e1cec35a83cd11851f0e39694ce8f8329b42268cc2806b428484a8e87077a00d2087c7c10f4e007408785a300c20dcc2ea82b311210b8e1718b37014628c23e0c7a70f5f007408794a08f5b07040c447ab945a53fc51e4495915a3ebc24a8fb68f4f0f3427480608c9b19343e0479b88a228a20c3cbf3166e061c5e1408b834a022a3ccc44d16d11e5e59c834517f51dfe04a81ac8eb30cfc59b46fb8df62ed20f2d0a1212a16540f246fd8dfa2f6c1998bb48e37093c39f8c830e350a0e14182971f411c6e0018713086b4d24215843487630cbc19d8c96844f0ec4113871a8763413482383b11ff51c6e86b90b120220ec61d89448806b42847439095200e00d4a2441e5a1423a1c0f290068dcf1b9c51a46fd86820cec5d346f9838206dc50146e18dc228421aac3670b250bb617683550df110d621a8a908df70d1459646e7889a2fd2370c44d162d133e25e8060898b2c942628b28816702cc26884cf161d1b6685b82ce8d6f3a6414c8e428d671f7c00986c2895712ac8e78af305ea331a357c5c308d5152635782ef0a911abe50482f114211ab62518af08b1f0a3c13c8e84875f0a949d482aa85db0bb437c430b8616163a18fca73089a335a0a3c0ad028d0b5e1d7831e859f0b5c167937686d3133c4b84325818e0da212ac32509b20952192c32512422bdc1918aea84ab2d8412a46a9a1821a4c862469f8d3e029c0528a208d3f)) (q (ReplayFast.packedGroup 6 0xcd619b8bdb176a0cd45a046e3902a1c7479881651f69139e28c854309cd1b660018211000629bc042824f23d604ba369cb890f9a208c2df44e589ca4afa05bc5a5016d13de0f4928f047a4c842618593012e0af427b46c38c12528c037842108751b067dc83b71f8500c6046802f019a00c46a7405183fa165c02841e7889a2fe2028c05103ce117a352c2190d0b093c00346759df208ac7e346738c12155a099c5af02650d6600e83588bcb41ec1108f88873b114c6a44031a37a1d0c025843300620e72095c12b06c115d62fa85750b69120e2f2843e8897120c22590d4890719cc8638483215919ce8c5847f215518be0c6824b8b26182c125461da12a08ac7934611845a3d121ffc12708dd0cce484817a862f0ccc620832f067630da136c1f9040a0ffa0a7c14f04da0c5a2f0c43b049210f22efc2050eb50a1e74c82871cf903be27980ee8bb70c3c11580a88ba707f47fd45b7852a25c226dc4db1bce2cb226dc0fd108902f61f084db017907c638a870d01aa07c22cec61f0de916663798137278e4eb42e993a506e7168c2ac83728b0b29cc2288cce8aff16149f342f187020c2c1788a908ab3175444a437d8a760df2000c20703c204c48e88000868716949bd42d585f6164a0f3c5af0fce1d0c3a887951062079c0ed82d506190cde19b8343067a2e9a19bcb2d066e2cca141c5db00421b0a140c27f06e64c240c2427b84f60a0c1408fb68aa7114c53e454f80d228c2230c4610359141e39d84d489ef0d8c0d6415da01a08140ae42bb84424132077c2bb01dd0f2e37983ca871752a41c544d58d62186c33986750b69134e2cc85d089670974a12837b04624cb4a2a44af85f6001a252c5df179e2acc1728baa89231b6434642239dce088c77b435786ae164a232c08500c109c621d8441034a09c21f4c5cf09ee11943f683e885130a2468c40bf833e02fa1acc34f06b10afe76880631c6907c615f81f0825f04bc712448797d22f842938be4890b086410a85e11a4911ce8cc921d0c5d0ae6380862f0e02134a075c2b901d606b2230c4af116910067d890bd090e42d21ffcf972062121481243d7a9de472a1e0d3330b250c9e19386f8870f18443714245848a2362075c09706220e1c07543bf8b4e21021b0c5190975035e48980d6862b07e481242cf9756303c61781df0a9d0b063e886fa856716743a4415d82ba403212fd3632436086c369851083871c4c261892882bb07e481b40f58386057205fc1a501ea02fa0d7c32106762f2a0c0c1af04be3d1a093c8d1024d04962f985ed024a0602100c3bf0781035e34280d683f7148437f415d838222ea057cdc1108629ea048c4d50fb101be03780910d560f22048c3c900de0f3400382fb02ba02449ba86a50be6093c30b936f0565024603783cd000e1cf404884dd2939024603783cd000e1cf417d815d06de17049ba8687059a0e8404880af049e185c9b788ef0fb20d841898f932a56146c2bf8200815f2ebca9586170fb1024603783cd02ba0f24003873d05f60dbc2e0805f26ea0b3425e86a5049e185c04888ef0fb20d84a9580fb186230446388a4d0372077c9af931b257d024628d824f0d7a185c9b781fb0fb20244a958c31182231dc6388a4d03be02bc3d6425787ba2912100cbb51552504c5d841b198d2113452641a783060d7a0c5d1eb06f5057603782fd01cb001c1e6406f8c2e18640f4806f0b46007407285ed0bee1bac16084e32951039603781e90c320f2a03dc3dd034d01be30b83cd01ca01bc2f985ed0e6e007403d800706022094376857680f707a41e680e500de17dc02b88830d7a156435c86cb000e50a42e0830100f60d8c12794e302ba10ec18a40ed83d20b02072c3c900de17cc2f68737003a07a430b83cd099e0c0c127936f091e138a058cb8b089a289204cd42908c101be1e483cd0b8201bc9858099079a01bc003824f28524cb41ff4099879a01bc18082ad000e093ca14932d0c2e18641b181e90b8212f42f383a1258a0afc15b80570af64eb406a875f2a5601f44b8802d01ca0c54063809901da10a428383d7031602c40d88f1315ae2b4c1008ad0831725c45ab8b5116a6062c5a741b1aa5602c4789840101fe08847cd40b19012293405180b0828f2d342268a1681cb15ec2b782cf262101be1e68007049e50a4996836303d21704037925d0086129499d80e502260544a39815123e6012437480f880df0f34003824f099e50a499686170c320d8c0f485c1059a245415484b3028e16d43bf855300de03e20a3c6170b8207a430c82a90c3a095c48a824f26de09dca14932d0bce0e849d6867f0b6e0ff42398715063a4ce40a08491012206c43c28146892312443608a348923153c7fc849083171ca46f0866d03151f4619f834116811f1e7c082071c691b063608b3a8f0b028c3608f13102d06c60d88a348d83300460188c517fd0df61a287c6864f0cfc1938b30843b1f5c9c5846c812708741be80930d8111162228451150d045e2228a4a81c7045c9bf80e28a6f14dc62f853318cd14de298853718ed1bde08f9242848f091c44d46d78a860fc235fc7852035196688590fd090e3efa309d4950555184610182051db50fde12588190355025604a85ca826704cc8eb432589120c94089410d8306463408683f68a3f1b5c37b43538a3e14dc686418186a6) (q (ReplayFast.packedGroup 6 0x1bac379822709c6025400e8b8d056208040cb85ca812b000c04a931129520842113c657044e1bac00e85ed0a861af2361d409030512a600e84a88d4f46bc00993b0848309048bc4677803a0e7a32dc0c10b250ed64a483b518bd1966485945b236251dc21645858b0a154e227855283eb21dc0fa40f38bbe03ca2ffc5ff129e338a328c6290d79148639d86a30dca1aac2d1801d0ca212a4128450fa84a12ee19d852285ff164c2ee82fe856f0adc08340ef81de54aa218c6770d4e1b2425d43578b4a0e2a174c55b069602ca0ecc1d905ea196a0ecc50f161d04ee01787a70cb1040e219843081e70ba418a40278006290c56181b901e6009c0818c170e7a114c228844d1836307c610813b03b218242f385ef0bea17dc611854318521b0c263827f0d760df40828b448207000c52184531836040c61181d981e6000c521844d184205d6304820e827703cc0018a43089a528c610410380062b0c521811f098e490c5cf40d183b20342079c003148603cc0dc8ac281e72b0c07986f90006290c271844d18424cec473825a81e7000c5218103103e1dcc0798067173d040e61384d90006290c226931508a2308428d8c1f0c1210ec1f58c250a424c1c61440f3973e0d5c60b873f0e061be46138003148613649a79501089a04ec08d8c15184203dc46886830c1252d413f93110be2043c28485c101e60f5c17b8c11020605d2381cac3184e0bd45cf46f99836000c2298a428bb71efc1e744f5805611a428a4431a306012c27a44118e061c4a207c22f04450cae729871d1c710bbe90686750df2393a174c003057202141d0841105de1f4c3a182e9201e42e4a0c845f08624304a14911685df02141d0840f15710ba615c8411061e103c19593332852445c0fc902d205210cc53d8b0705de0bd417480a3196e33bc62e948316f50cae2089429265a0caa208c2b9040a176a207c2b907fa103c2ef84110629177e1e3843688231044187c7ed061d0c5618a875a881f0ff415c840f10224c3418ac5df0629204620783fd05724c343ad440f8572204420785249023103c3fcc1f9040a40e23f6c1f9040a3c1a3bfc3470c350ae6001877e83d307a415c400983d20022339c1e90ce51f9e0f488be86b307a41ac428183d20a021e5c1e9079516660f4859886e707a41b9428383d20a0a239c1e908e50ad60f482b48d6707a4359427183d209c2075c1e901d503be0f480ee848b07a4122423783d208da192c1e90649068e0f481a2812707a4049453f83d214fa0bbc1e902ed043e0f4810e891f07a424746af83d21aba37fc1e90dfd190e0f486428fb307a447741f583d207d2128c1e904a11f560f487f88fa307a448a47bf83d2227a3d9c1e911d9016e0f4805a8f0b07a4443471f83d21c7a039c1e900e51af60f486bc8dcb07a437246c983d21b2235cc1e90d7117c60f485f08b2307a42c845c383d2170a2dec1e90b79155e0f4855689e707a4279448b83d2122a23ac1e908e909fe0f4827e835b07a40d6477f810a0f1c0379429000e0d94954861b24761c4a3b0ca1f0def11345bd42d794e632c457e8cdf05ae1bdc5f0464f83d2236a230c1e908c1148e291887b0f7d148e22987be87630ec465483211985055e0ab85230a6a14ec6864481814612020ddc1bb1b55031e0f493a1018e193a360c003042117864968ed887b307a49ee837307e104060af808701fa33fc331867481fb057c07e8b0902022b2a07ec0fd01fe317a1b5c3d9280d04de99993490bc100be0178fc5045e3baa017c02f1c8a0dac022813707fa4e3a1b5cfb90ec204de360836b0d8204dc2128fc10306185c09a81528d8300bc72286c100063f0c10281fd1f5a3e3c3b18057008a01f2360c0030d810dae7dc8eeb1f860dac2d68fba8d8300bc0428e44826f3f0c3608fad040a04dc0c18eeb0ed7000c17146c1805e1b047224137805e391409b8fad0d831b043b185a5294d1b060178e451dd63f0c21b86c117ba1b640fe859304423e3c11e8f9a826f1dac0178e45074204dca078fb8826f3f0c1028eeb20e608841458f9b0bb204da3b5cfc3005e391410284370d822f72017ceeb019a3f0c1038597005e0ecc7dd4763800601ba3b0c4111dd51d7e775828d1e491d563b588571f151d46023842e82074bd41e640fb81f62a6c0818aa88b3b1e44417859c8a1b107c28645958b2a270a3a4c0570006497216ac2d503dd1ca639d92a882d305a47e28ef702d63fca38ec1671db900260038363001101b6537806b00da282a012c03f09360092386ce1500e905a6386816902ca3e0a386cf4702ce443a383c11f0fa905ee0e3817a8567000c03e402585660092381d21b2692532c45845b3899a075a15cc2bd11d90ad618482b8847704740ef80ad00ce19a43b187610f6606a415a8707047500c602580308a1b16cc3ef80110026143201dc4170075074600188f2817b07444504023804602f21a9c53106a50626299818880b3016456f424780b2091a18cc01d03ba35cc39b8318829b071c0a64155839a0552087c10f11dd1bfe2d38906832317d40c8467b803a19ea2c6c72b0b191bee001870287e7168c3aa439187c20fbc1c842d388a20b4a0decc51089a0b4a0c4c1bd09a2062204ac3f9012a0fca240c8110df619d42408f768df711fc24c8eee8df311fc72646f58a32138a19bc12d0605) (ReplayFast.packedGroup 6 0x20e200dc08300120f1c1d2400981060f1c00d8549095e000c022807d28520024003836f00aa015c0c994c5007a024c017824f2676134c06c86bf091a074c0d84093803a20cc068824f27b248642a8866101264a0a01ec193030620cc12782b52505006e093803d01b6020c1e38003008a078c00c801b00aa002468484b509722a2423880f10a02118c15485a7235e4e2c33d92f283c70114159412781b6020c1e38045024e50740e4c0570565049e04183c7074209dc88380450566015c80c813300723d0201ec0db053600bc267827701060f1c022801d007a342400185c12852002454488071afe09d201ec0030742441c01e807d00ae5074099901881b7020c1e3804501b62c9c09383ff1a120efc001813b0fb606c499d82b281b7000c1b780450006007406d85a72612061403e87e50601036e017804501060f1c001952b0ed200f4885908701b601f41808057055a50740f141118d2e1ad42db40d3851a3cfa041c085022201148d8857128ea4e0438980d3010637dc69d848b04360864188824d0552001c24883788223044402294750106006402a805302ee02149b281c902a2196411c8712851b08bc88041818b3a2032020d37d1e723d147928205003a0edc0c082970d0e01041fe840d0b323d0a020c0411e8a3c9410290730b2a1d7c2d787491dfd060679c83b70082060442d828d0e250a5e9be8f391e8a0edc7928205052e168c79c802f0ebe191c24b925129ae4e2a14bc5a326fa3ce4021874b1e3e09e4839840d1e86116c159428d8b5616bc77f823d258908b6017828d266d075605a822d03a907ee023829e83730a3c34a8d8681c71bac0dc40c5818a185c0fd83cf039e1c5407141fb80060a5c06286190bde01bc29f85a5003a0d0c00389052852093c68484d2839f1efc27140e3800601bc14b853f008e169405b801d01c6021c9bf8b270e9e4e84310925d0bde013431a81c7039d013630c86172642013410d41cf9fde0c5c07c851f083a463c066812e81c7000c14b80e300de011c05b9311039e164c04c824303961f9a0e7c463049e0d8c19240e385360314001806f0a7e02dc00e83a701c60dd41e78d09000e50a412784d281c7463403785a5016e0074241806f078e02dc31085a5003a0e8430b861904b6128417e80e3098601340fd944b035e073a0fdc41d03f6113438441fba84a11341d840e38c4203e420e812f089a1c240fd806716310316001806f052e14fc02385a5003a17bc30b86192a1e146407680e30536153c1b085f1248e4f2c2da85750e4203144248593240a0c0a2a7c195034a46643f3453f85421c7a14bc003281201ba012cf371e4a3c9c79682970c3e009228bc6ad013d129e25385ed0be6007437686bd0a321f2427144a7a39a17b42f9801d0dda1af428c87c91a11103e04384a7023d01b6537806d0a9e2aca111c40f044608847ce45098d0e21bc295863d089a33c21faca4107e913c6201879e899700ec8bf40f181e237f2250d3270dbd03be13b80ef05290f8676684331d850b6e9888a908497113c2af423584ee180a04cc6170c32007403785f507c210942f78593046a026416d824b000e512c438424b87421afc0e7901b21fe0f1c87684a1220902660378421084a0e84956891b039e026412543e1884210942f785f502ae186430b807907c215d433f87151b2d073e80d910d1e863a8c3f48039039d092e30c861700de109400e824b0996135e0ab80f88997067c21084250bea01e428b87150ae90bce33f85190da10b6e35785c30f1108e69999234835f06bc68d420f885644b404f41b98dde09fa0a4c5f70e3d050e00194292641047e774822b1f59040e1e18102822b109403740df85161ada067c61709f502ae0a1820b0471027e550820f05b62dfc2658003143e2cdc03382f303724afc3b8880526ba115c3b9881f0eea1d9408f866d11ee1d8498a91d92666146c055819f1686033c1a6809f0ef21cbc967847f01be212c278861f211e16e42dd8b8110021ffc08a81490ada2e14300936a85e714fc10742db841e000c50f84d716ce2a8417984d907ba11345bd93110a120b6c5ac45098c121a0c993841b06be142439b827e85b7000c50f84d716ce083c55094790f96211c17984d907ba047416d8bb309322df226bc73f0006287c1078b371542019c3b0860926664c445a183d916b21a0c993827f0507142414143d985ea19bca80811d03be35aa107caa117061b241078b3709ae195c5bd86090e7623d4358871129464cec5bf87c9275a131c1ec824f0cf22d0c0f98b5905ba077c80580f31cb11ac600186b1143d135e0018a1f00ce2a82107c20f0006287c30486f6841f000c50f8b8315421b6c26384d716fe2dcc10786f68db7000c50f86b10006287c3648b83166e2a8403382fb16b20474166934f0ee21ec45c186c9166e0bec5ac82fd1696000c50f844d16f6093c1078b4311ae2dfa364c65707822dea358c45316e5195e001844d143d172e37285fa8a7f2a8417a8b368a5f404c86c41fda00607f483f445b80a6015429f43ad979a116c927439d8d6221dc33c810686b738e41168e2a853b00f440687930eda1e343fd82990db6535429791c280630eb401841bd873a06f2075c29d01d60d6a1dec3bd14390ac606a81f284031bac35e8627003a168c2f68519012b00742f685f70b46))))) (q (q (q (ReplayFast.packedGroup 6 0x302c59f806b02ea301a08ac0031476051408a401b800628ec228844d17e22fe4304801b026a302a00dc003147611445f8801b02722f620c4c5e71905006e00d818c8273077410f401b800628ec00d811588a22fc200dc2cd022a2f640f587cd1046000c00d8a3a822b062411a800314764ba408a81388313093c5d08003147630045e4820b0036206c0d487bb275e06245fc8145246a302c19792c720b6151c6034139828a079c39f8c0b18020b3455e86710036207c3b981391bc21d5209cc1c1084e2ef408e813901ee1c9a0f3cc0b180218ec3318abd054233843938bc8831314cc298851d18162fc46038cdb03cd006e3388c01157a0b340c48c0b0e6e006c298851d17e2301c2fb91ec80370f745ec845117e217dc2a5801a846b2f9c00183aa843f300499a8abc83bb051419d8c0a828b17dc39b8003147611346418bf880d7051439980031476070419e806b249e14a42498c0082eb000c51d844d17f218241f5843a8253122c1594111a6a2466ca6440f181e2027a07ec09f010e03f2078c08701e1036655980d903a62b2a06ccb090222000c50580d9161e520c17e809f0a6a028c03f8b110aaa1fda06cc0d902221cfc0018a0b025205d417b8ab315ba114c57c81dd043e206c0d4824f19062b048248b06843f1cbc0e085630a36006a0eec03700dd05d6094872f01b2044439f8003141604141b3809f032e093c29a80a324d220743be8d9f089a2b9c583843d26921322094c00314160704088873f162214cc0948105013e15543fe4129859a0bdc6368adc8223000c505844d07822c1a06cc0b30ab603640018a0b089a05d458340d995f2000c2298a0a815f000c04a803706ee03649868123288e087c38786070c12182c5489433056209640078129235e000c2fe86090c160fd40ee80af0f46200c0888259017e0e04a2384bd09c610e499384570e1a142424e851b25760d7a10fc0370c361cfc1e0803701b2025430d873f261a000c54882f1286607662c9823d209d05be02387e681b3087c001809501b207641b5816e843f000c51881d908a62f720ecc003079e036602280d915224cec03e40d9808a025401b812301b104fe85c86932179036600e9429056629d402a805719f60b240ec91cc812b025401b801d01b200dc10f40d98b4e194c1cf40958006025411a84dd078e00dc091873b29465284a2383f1027e46bc35380d90022068428886e9070e2a4211ac0950d6a169ca5440fd81fa047a04ac095261a52f4a2d838d001e08d439a873d052a0aac29b84a5076908d62c581f528660c3204ad4bd0d6900de00e8095006e1f2405b829728124c4411a4297812a169400e80370f924eb430b8373052d00de04a86190b4a00dc35185210b9500de00e92c1012a0a6c2d287df008a004c008800f2812186430b8037049e1d5c16a932d012254ac16740378c2e169401b85fb0baa176a01bc59305fe00da14dc5a50fbe004ca0486190c2e0bf415487d105f2164c3f1829b0af24eb494688e0853716941a8838a826704cc77f40958b4a02541c5423580060a541558a49089a317204ac235053e007430c86170b4a177ca04943317e20a6c2f68125091e2eec18685bd0de6025404f86e305c22aca186c29505562eaa14dc5df046a0a7c05b829a846b000c14f86190c2e16941ab85df281208d405b86130faa4c4467f829518ba29241f0828d819a3db211ac5a50fbe004c001801d0c32185c14686ed0d9a1b2c36386eb0d8608d435982ab013e29242408c5e853f16941c586190c2e16943ef800f00220a7c44193210d7a1b943c285fb0d861b2c20d80f8853f169400e86190c2e0a7c2eb80b7055b123c271429f8b4a1f7c00885df0006007416d837b0bb21bd4026429ba622000ca198a90852f529c030428d8c32185c2d285ed272e193a13cc35b045e08ac753427595e60cec190833916422ba49948aa28397502c06241ad839606b2126c639085508e63f584630a2908b600181ca843f162ca5040d781ae0022108c5a70c5a12a20f1c0032931049e00194990b4a15243ef85a5003a1cec38285ef0e3e2412088c60b0c0e1824258926a81e303f401740db802200643a784c081b346bc416801124d60f6a055c1a90f7602aa069d4370c35034620184f11f0502fe222852a81274c4410840838442174c8eb406b8e5a531c7f24069a85a087c1158f18807b00f42e28069090d00f6033806b0e31006ea2392008013006c01e86250106503c00483c70742011404987490c4a0e8405f8f451e4a3cec79e8eff0b2e117c8dc9378817f0e8405f855d221902fe0548039017e157484f40bf8c4a1a6c05f830d286220c413b82790e862c9c841845f210902fe80b81b91b0e407c13c81fb2009024e8e690eb220e3d0487a80390e92014480c403d816a00f400d800901060f1c001871306f204dc34d812327ba024c5fc844d1475024e3a480a8807b020c1e393c08037002404183c7008a006c06885a7235e00f40498833017e18b433284fb026902fe0418045012620cc1e3800901a2169c1c9801b235e00f42a280d901a6007405f802f00060a8c11681b108f6174206cc5a71c0618dc151409381060f1c004804501a2006c04940bf84ce10f4315862d017d034615581108127169c8d79307007b184c331401b8012020c1e38045003a1ad48d7801b0bde) (ReplayFast.packedGroup 6 0xd8c12781208283000c36086090e6e17cc2f6814f003a003c0a086cb0d7a03b4327854309be02140eb41418022538c049411d81b601f423b40b380fa512a056c06900ff081c0974027804e333c0018552804f2fb40e980270b26000c99980be804f317c06c8bed015a1ce4001824f14fa009c0598c8905ee05b4213807f194a027c34f8cf7065a0bd479240b380ce0f640f08cf72906027a056cbed049e009c0018a7d015a0364033873f19f2317c08e8cf701660f64644816d084e32940a3809e823b520c17e809f06be0ba433488210f5903be2218592814354ac30c861709e6028206dc12f078601a205ed38f0ec502ae0d9818d049e1e840e3873b01b602ac15a80bd0c2e1c4a05ec7a1031a0b340d981c70e76093c06d80ab02f6050494c82b506121cec0018713038203bc5d28ba317322aa45148baf017a0d2408e41c1844e1c7a05eca290336114421f84231bc502ae05e800306de0854389940b04d61d8c16885f7015506ce0c6824f0f42071c0d981830c6a11cc02387630e25047605681c109a204745aa41b3829e060c31a8473008e1d442fb895d05a1053e00180aa817b053c91d80bd0909051e0d985bf23e2051a0f0c2dd047507762b885810bae099a0d5c55709c213a4218887683470e8400180850e8900c6202803083130ebc1374175840a080c71b41198c223e1a073c0e7265d045e1708118814f114408b406b8a2e01ac0534171879200941e640ff81fe036207dc4db01f505962e09429008a015c015414d86ca001a0a3c53b014605c20a2c80b071104d632681d30379043e1d38620821b14f403a41059ec23d72067c0cf00e903ce23f829c812306740f44083889e0b4a03ec5d909ed00fe2c4803e80f300741c8407388c60c92037c01d0219015602282be80a752fc10e404d8ff21492021c62307d101060db837c807f15cc03c4025808200940038003003a164c30b8619007e010c3a494290b8206ac2ec821b009a03cc2fa850705e6138a026c029007e1d2402080250c2e164c02180030b8206ac2ec942904364ccc30c8007009a1354548404d8006010c03e80550e920f1c003804d0d1a20fc13182c2809b010c03e845b0b82001c98586e709c636f422582a5095a068a01fc0250006010400385932666062402080250052186430b8003003a0f1c2d083a1000e50a42e0805302ea03cc0a283150bde17d4283803f09360dfc25587d30f5201bc10d804d060e0aac4548289012207f2037c029008200940038175078e0c5424d85a1007e0e841bf87dd0f2a185c079850709560c3c01f82990105014e01480030b82009402085932666186430b83c7000e015c0fa805300064ccc0e982ab0361014e30c861703ba043c029849508520bc2029c6190c2e170c23881350fb1009601281e300dd009601280850f6e13a4012c041078e000ca1485c100e6014c1558025028e1c2c38b8877020a0244176824f265a4dbc0a6414780820f1c0398053004a0aac14a80030b82051c39d87110b160d9c20c87d9032e11040d881ff0335051e02083c700e6014c01282ab00061704a1482ed0e7e093c30b818d08324cb4048814c804b0aac00185c128521d5c39f824f0c2e06341b3932d032606540cb8441004a0c7435e85910d024b141944025852a0aac4b883a10e2a4c6416383d727e201a434a8147023e0ea40b28345004907767d98205062507362c58506829b0a9c08f827b1052115424d8b4f175e028c187408381061f3a029c00300a501ce001807300a7010c3a4807d00a6116c231814d0c5d01ce02081cd02ea000ca149321078e0e8412792c50b5601ca0e6c73f0c2e0734220819706cd0736020800303130a54155819a80e7168433a85e500e63fb20bac52f040a1c920a2c11f040a07e47cb406f8ec600a2020c175000601049be808500de03cc0a285a30bf6175c16d4175803a01042d185f70bde186430b85bd0aea16d42a187d68293189c3284073840a4b940f040498b26064441f40418092000c020808480934df402b82b3005a004499086f3039a16641fe871f04ee0ee4001808500de18641e585ef07421a1c34e85ab00d24b9c102847908a90106001942926421d249be806f0742060c0248073013e1b8c020820500d101060c1937d05c601040ba8ee480e701cc0a4417583061d6483940498772000ca14937d0b460ff402485d7222e0fe42fd8253041a0f02039c74926fa000c03782a30c5a015c159802d28524c841d081cd0b460ff403984290fea16ac0ba81891dca216c0344189a6fa01a442d92d282eb4df40ba8069040a0ea20bac069054618b41d08ee508f21a1c32f4145828a13a40a286eb04021bbc2d185df000601bc07982e3008205d432a801d0bda12a41564175803a168c984866505020c9c316860b1a15051600e86ab0f9104e600e85a3275a17ec1b993c8826b13fc08ac4ad0d7902ae139824b06e1029e0518a4880d7029c28b401b80362f64035800317e2114451d401b822a302c00d8b3f000628ec05183450f36093c5d080ad026a2f246cf80ab0ef504d609c8003147611345fc873f049e04d408a8c0b00362cfc0018a3b089a2fe439f872b11f6301c0c4863282730454605801b167e000c51d844d17f21cfc2288bf10c121cac2798c830bce16d431983a307d6301a09ad1eb190501ae00d81150f36)) (q (ReplayFast.packedGroup 6 0x13c8f04055821208ac75040519d8e392c0798ec48017004c019803d01be167c016842508420ff40058ec71c96059c3c58e7f044218dc73992ad0bb221241c7402fa37a46b47498e63086616c41f182af09d618dc740400b807a002c1158e9c8017023422b918501be167c0ed8791105e1e4c3b6878d237a002c7498d2b1c9e003421983e507c615ac2e685cf09f2192c3e2868b0d2220aa005c00b045600ba005c08d230a037c2cf81db0f261d743b6878d237a059c005878b00a218dc2758d7a80a3037c1538091086604dc63440338b4a52b41d0802d0026109421083fd007a00e40198e8b1d2a3a4c74685ad011a10cc02891d70f1a1d0c8de839b07c6127c27584ed27f23a3a028c27701ce0a1a019c02d00721694a5683a10026109421083fd00663b8c7618ecd00a2023473480550fde1e548eb827701ce163a02ac01308423b341f084251dbe011c1fe939907ca0f8c73d85c909d613b499088491daa00842c3924704d2044a019c0390b3e0a3c0ed878d0f2246f441780331d7e3af475c8695011a4b9c2b3856907ce341c2938648806700e4147859f03b61e348de874303723b2476d808d08660f941f1856709d613b41cd8ed3093e4fe2016c0130842169401e8e3b1c5238c42cf802d295a38dc1d086951c5e10cc3a681b8805b004c71d803d1c5246142128e351c42126471b859f051e076c3c8882f0d2a341c2b4896925cd004e01e94090bbe00cc02a938510660e84008802d00d6004c05c8011006e01a4202806280d700dc01e80c500d2101474682051d91018e0318ec480ab00cc2ef9409006e00f49609185074201ac02a8415017338ec7148e37037238ba02ac5a50fbe00cc009805480d70e1c20a80c480d3000c01e850d016e538c9c98b0d052a01aa019c03d0066177c062822b038900ce0099409006616943ef8011002a02e403485a5007a39449908347265a1f241558125049e30d425390d080d300cc03440b9806e146c07180b900d100ce0099409006e00f496083a10006165c103803301de03ec08f90bd216a1004794868902be1a7a07dc20700660a2c8eb878f0e8e15940828695019a000433a40efa76a0ecc418844725e1004e2d287df0026005407793c7275a48b42ac811481df16943ef801500261cdc2f686170d661f6436580ec81c7038c2058f731dea03cc7c440e3a2d63f84079915c818b05d430a40c38d32197455b82e517a502f61b4813b0456116203fc08700fd02ee2c086290c5a342a05cc60d028902ce00c8011056502b61b084e281434e2c27193c9025502660998f448123389c1108e6a810b0614071407f88ce03ec33a407d85fa02aa01ec03d0ec601fc042809100fe01f401e800315221d8c2c98099039602dc184843c813318641b186090402408c138409180fa00f43b185a50122028404c8011008a4cb430c86170f0a07c41bd409981220262050c09100fe00f43618762813302f401e409180fe00f43b18085884a17dc0e5818280ff024404285ef0bee00f43b18425084201f404c8157255a085c03480a1001201fa050c03d0ec6021421285f70bde01f4210809902ae4ab410b861700d2024448d873f007e16d403f8003007a1d8c0428617070a00740128165024e3c5433f8d088133024401e8763010a109403e80f903a202ca048c03d0ec602142fb85ef084a1084001807d059a054c04c90ed10e20b0417e8671003603e437882090eee206c04881a9089a4bac5134099a62202642198a330f2e00243f440999ece08ac87b40918f2e2fd451985a917f5021601e87630b4a185c04280252951021601e8085079e00f43b185a5000600740488a9105b6077405b857f0e6e123c36581ce812300f43b185a50fbe004403e84b2810b000c01e876300fa169400e81f128121f7c007801303e607bc2bc857b275a0fcca1f86b90632028436581b500d61f1c21a407d800600f43b185a50d0a021499987df1522004488b809100fa02b2048c44308ee2a42042c685049e00f43b18003084a17dc0628183013201f407c80ad02a500f605c80bb012210840018085007a05e41f683eb0bea17bc2fb8619018613342698f15049e05840eb810b090e0eb2061c01d120a1c7c17e83c0807b0fac0018085084617d42fb801d0ce61384061803d01f2058490d834f119500f601e841c818704dc09740bba622024630b8619017217d42f785f700060b342f380bb0f72030c09a80910b26148c07a833b01de0af412282f903221aec53b85f107760b5a077c7b90a460cec07a830311c21aec3628533063d024600180c300fa04d41b1824f05fa02440f8844909d23c52061c0030186193427481208187000c05c85f701761ee4326802901860bf428740c3800602e42fb80bb0f72193401481bd0682509205dc0030c9a00a408e40b98c32000c05c93ad25821b040a780c301760214270817908d502ee00186c1029e4b0405c93c7275a030c00e80bb01de1fd4a4f8121810a16ca077c00301de02140bc814b0db102ee00186c1029e4b0405c93ad0b0a030c304808502720e5c33980bb0886062a05dc28301761c6a061c60900b2110205cc6c10c1200742f685f3017212f412884cc8173000c3608609029e0504a3780b901860d6427081d6818715fc06140b98be617b439b801d0d961af42bb80ed0aae150c05c81d70b8e) (ReplayFast.packedGroup 6 0x141bc406f800a518a035c0551a12138c034c0050ba1015600287ae80a312fc027c0050e250126535844d1981011e002812280830014a50403f8e7600f60028c830d8100de0028c8280631cdc012c003000a1e0a009c0050e19002e3948005804a00c400985a30c2e002c00281390715009601880130016001430c86170b46007401e85ed0f921bac07684e30715004e0098025001600140188343071500c60b8800a8027002c00283cf00260f32012c00b0b4a05c2010c74f018d002e07180370346002c2f785f70bea12f4001803d004a00d401080470e7e00c41de87bd0e7e007430b824f007e179c35d8040808f17dc0d185932666000c1de87bd0da6148a01fc577020d008601e800b097a00840c6803e804300f40c6800b000600f401280370852185c023864d0bee00840e24047888206940bf952d01d206aa01fc5f70006179c211854726221f843de88c70a4500de30c8617001617dc05b93110bea52b42128343000600f404184f30b6a00dc127864d28660e1c06a808900d20d0c01e80770daa036c2ff40378016186430b85f5295a020c27985f7016e4c4421283430bde000c2c980370c7601dc47086bb0042037a01bc5930c32185c04184f30bee02dc9888003007a0734024864d286608f4027400b8d8200dc9d686090882065c0cf933300d608dc01e800a806f1b043048003012615fc00e81dd0be61cdc36584e704fd00c63048441032e4ccc01e8354805b000ca19864c804312ec3de400b804a00d2002c171007a17bc00e800b10720f1c2fa86870bee02dc1d080dd04ee22442d58005038a00849ca83c51c5500867a290f91d4a00c48774005803a17bc2fa800b0a8600f439d81cd0c2e16f427780dd11221af42fb80b7069610940108183006e11bc0168089000a0d9c0c9851309ad001648d8263000900b600185dd049e090c11e80c1102608940d64021800600742f785f50016150c01e88390e76073430b85bd09de037444886bd0bee02dc98883c706960e1421280f70a9e07ec2818055004200b41c380c50b2612fc0b580c100de14cc058402d803a17bc2fa800b0a8600f439d81cd0c2e16f427781fb084a0e142a7850300aa037444886bd0bee02dc016823d018201bc438402d801600f42f7801d0bea150c0e681fb084a0e142a785030e76185c2de84ef00aa164a010c4bd0ede09d419d8707010a0e52005c5f700a200b421285f7016e17bc2fa801d007a002c01092ad001200fc023891b2576466408786cf25a1011e001818d248100fe05b92ad007a184c14a8183006e202443380bc805b0f1c010c021001700fc0058009078e17dc02886190c2e10942f785f5003a00f401688710dfa06bc043916d01c100b600583c7084a00f4016852d0aba057201fc5f700a20e14212803d031a055ca20807f01f20e1c0a1815c8017186430b80210bde17d40058425003a021c12d400b8b2600f403085f700a2008421283a102ae0e1c438800b01f208f4886901b0fd207da010c617084a17dc05b8619007e16d402892ad070a17bc2fa801d007a0184010804725760544310825b08d2463404e84610056071c32d40219092086c33f8021245a0562023d2ad003a00f4023818901160554a20857c810f060c8cc83610be2491a042c003010a02dc988844d1986323c16c8b18810b296c53682d9142500160df8005044a0224289818309ad013e02780c5040e0aea023c047007a0a92027ce29044239b2023c0830b0e007402385a5007a021400985ef039a1d3c02740858106169494a8421010600f435a8587281602442fb8971010e1da431091cd0a3e45da041c037017200dc04285f700261e1a01bc03d010a0a9c0488003010602dc07383c7262203bc07980a7006d03ce2d2801d078e000c0cd803d0d6a25c42f782eb02ca0b12077c03d0d6a25c48e6813f0d5210cc52584510aba00dc21287f081cf00f404282a70122018400180b72622004c01e81cd084a039c1c380c501de033495880f3089a31ba079cde1036103be52985331499039e514800b08ce0a345d64083807a02141538091000606f404184212621038e001803d08c9020e01e8085054e02440418036810b00742d2803d0c2e0214151871e810b00f415185ed0109037e30b843b000600f42f3864d0a460e1c3de85610f8502e601e85f7086e01ac0304091803a09dc01e86170c3202442de80b90f924f4a05cc6190c2e02e206ec03d0f921c7c36b40b984ee1bfa048c03d231102061308080811f081c7c3408d9a221312035d4bd002501a60e684e880c700bc3894055831a093c30740518b4a052432f404f8256138a021c057079d00ce001836e805f1cfc3bf402d808a0722006c00d082e1054869400d9e6a104c798400b8b4a4dec0168ea9002600cc8c2802d084a1084005800d1d8e1264725400d85de00f406f859f03b61e348de87a907fa023400684991d7a00bc219939907ca0f8c73a85c909d6212431b830705123a02006c08d05de00f406f859f03b61e348de83fd1c9210cc9cc83e31c7e13ac09b8637054e2eb2005c0130066461401e80df0b3e076c3c691bd005a109421083fd00160144046800d1c9e393472484ed07310036046836d0b3e076c3c9876d0f1a46f401e800d00aa3a4c6958ebd1da210cc06e91c30302010c1f28741011e058c34586910b9a))) (q (q (ReplayFast.packedGroup 6 0x9dc17b87130386130c063876b17e601941a280988077000c1828005010200ec04e80030672012c003942480971134063403b8076036400182cd0096027403580b919de2fac3988067067202243b3404b81b2000c045806b017233c45f582b900ce0d140254057800a00a40368278807700ec045806b017233c405183451e8100ee0018007000a0f3c03685e08047017442f8023005500d600280d0801b01ac6784003803e0014049806b000644b44a180e701d200341e3803b0d365162006c00d00d6033c00c9432800701ac0678003006a03a417a80d8806b02bc049806b000a015402083cd01b202cc01980bf068e00c41ea8222800702bc049800300aa0f3401880fc800702bc04983cd00d603a4002801f015e00c41078003001a024c035824f01d6033c045873f01e617f41e48057097a0d3405180b9016a026c0db86450cda163405381110129000e057800d012601ac12780eb019e1cfc002834b01d20f3407983b90e46000c16f81df202208bc77e400d812601ac00f8005001a02bc04e803500be00c4107811b01c20d2c074873101b24a7c05f40e18236003406c8035006249d402f809d023a038427280b4823b046c00680d9006a00c493a805f013a01ac0f5844d0f9633ac3b984c7257d00d600680af012600d4046811b801a467402a84a4801b01ac00f8005225a250c00680e78092011c00083f0801b039c223800c8127007c0494015800a005208cc3050e76199c18240b1845a04a200fc005003d028605092230161045e39d82f9020d04560438304815702ac012411381ce1134006410986be4aec084403b8076536c08c4057861e031402b8005209d015e02b823d016620f2087c61d01970cc40f180ca808b011c02240cb8662011c9ee91cd008b011405980cb1a110066002873f049e03cc069860500320864389403d8e7e00f201ac0af0069027604e806b101d043600383d0815b019c056410b81161cd40124079800a01e2084c3530dd103ee002867681e7001430d40c9800a032206ac005115d01e606a807881bf4dbc1e740dd88a203ea05ec0df01b902960a9807b80f603ca046c005079a0ee430d873f03b101fe01883cc80eb02f467d9469011a02942f5807e80d7001432083c08023038c0cc83de80034a8c00285a726f601ac08491af00220004a36834700e904262cd8ef71ebe3e1c71c8f4700fe0a4c9df86dc80d701aca5e822b0071000e00182908143000c3e040218006008200ec01d0141024e0018092820b007411c4103803a13d207fc01d059502fe00180be81f7000c12b40b1800602c207cc0030dcd01ce001807281ef007428a40f58006091a079c0030f5503be00e827c81db000c32640eb80060fd2074c003070101b6001806c81cf000c0b940e380060c8a070c0030f01037e00188ce81bb000c46040db803a1a7206ac01d0b05033e0018a908197007453a402b803a00aa063c003146103060018a2c817b000c3d240b9800629ea05bc003150502d60018a7e815b000c52440a78006297a04ec00314c9026e0018a84812b000c54040918096081c0374085840e4362038c3dd081d00362518954800300040068554802b097420b9454801b001400686ab0f5e52f400684dd0d4e00042f4854d235e005400880050b4e1ed4038846c801b46bc00a92a30e020212000c00129a2027c0138005254605a407f835f045e3bca000d2a3030600142d3937b012a1aac0068001012102561af866304ee169c002937b003e132c20191531f0608cc76e40858b4e4e2c9e480ac801b169c951937b000a069c042800d082e3fcc0988edc8123000c2288a028003000429c80948003362c2aa8095001a4a8c0008091082e0212048c095254615540068001070e19aa000c32b1fe63e0c8bf80cd000101c639d81a08097012c0028ea68097179c13c4039845e00140048ea7019a081c01c871300961d4c3a190f1026e040c9c190fb093e104400f809b0bc6107c1fd846f04bd012e00280091d4e033410383a1007201c402590f0811f0014a23408b849e004c04780050116018404886a103ca11d410b87128123004c00e8005021a023c0458061049e004c39b80052612138c1bc871305da086410b872300321b34158408b811e48bc0ca824f000600740029429024601d401784750c0e13ec45c94e50115023e0098005049e0d8c38980750c0a090412480eb1d55022e176904e8113063c065835c810b3bcc79881311c69020625f871280ff023c71c406f800a02d2035c00503a900c6018806b009201bc0c6868c80df00c48e6806b00921da40e98670809300141d24031831a0f040358003010e0124018868f26021b8422682e7159900c6018800300520f1c00294290102413a018c00301ea012401882130f961dcc043802900d6001409183c7097a017c203806f01b206ec09e811b209e0a44164823d0b2500c60438003005201ac1e3807f080e01bc0188cf1089a2a1203fc06b000601fc042808700fe01ac00186630bf1020e387802480ff0014a23808280930014a2380030616012404187c08093017c00184bd010e012439786fb061603d4035807f0116113462380891901022e5228a55011318fc08b40878e760092042cc6f089a294a041c54b050901fe0148005078e09342174077800a033a035c06b00a21c8c0c68055107e) (ReplayFast.packedGroup 5 0x4e1bb805f0606043a006c013000a01ac0068015049e044c1bc40158b26004c0c6400d801a023c00980310e76002c02a8107286602aa006c0130002000c0068383002a002c02081cd01f6084433e4015811e004c018806100260004001800d07060e142718723264e0f5c2a380ef18fa11a40f6802a80270004001800d070a001403580130e7e071c12780f30c0a005417b80210e4e0ccc389401580261cfc079824f038e023c00280190602349c00a401980260064023800d000a0dd403e81e3038500660008003001a0e0c009873f01e612a41278005017600568bc87128027023c00980830231004e04380130606000400184e3025a00340038383070a00942c9870f0a82014433f817d04ca008a009c0690006001c009400d80060f340068001000a10bc2a380b3029a0322007c3cd0005003603f8003800613a426680688007021c001873b006e00a417d8005038603b2001c73b010e093c001839d000a003496e800f01a5003601480610006021c127873b00020014047842f08561384318810680071cec01b80290059000600680030002001c059800500c5000600a84cd0001003639d80370d8200340018549002b0004009c4bd079d00360008003000a003439f824f00261c4c00a827901661a9410a83d329e2156a00ac001001a01ac0098003002a0bec02b80ce802b036426c94f300ce02da009c013007a0032009c00d000a017400a806b001a093c00084bd01be004a00ac00d0116000425e8003000a0bec468807480270054067400d822a000a000c01f000a0034896800d003e0014a2c80010026007c988808f0006078c013800d019e00d400a84e3003200ec39f824f05ee041a01dc87306064a5415e93270ade15cc923805902ee4aea00cc00300320c1201ac01f0aaa0d7c01a4027801a000c166873b004e1aac01f806b00760f1c04780410016033c303801503e6041c08b82b727420bec085952b0a6e037201dc00d003e00148964027803e00340029458801b036400182cd0096022c036800d0076019403b8067016e3734013407780060b34063801b0b522fb2006c09b089a003201dc04b049e000c1b1808b0076027c06c800506820cbc032805f00ee0bdc38981c3056a11cc5e187210a9901de0568baa80cb0194025406d8096000c01d809f00fa0bec0368005038501b600180050572174202bc00500be070a025c003000a012c0c38304809701dc0478003003e027416683dd0a36042201dc04b010e00ea025c03b02be000c04582fd01e20d1419f8c66807700ec02b804b00cb001413c805d8e2602cc017404b8742022c06c810100be000c045815f000a)) (q (ReplayFast.packedGroup 4 0x40098551083e0e1400a801929924b2c0ad80b1002e007604380130037146c006806b022601ea00bc00d00d608b49e58017047a03d4439879d0f65005e0239433066e005a00cc015000600440378039001200447a48087001a01ac07c801b10a60062008c0870026146c006806b0022038c1ee8798801300240484015897a021c0228014803318f405040138b26004c0008003000a10b41c1806b00164e2c3f9800300020e0c009800b27164f2422e860b070a023c00c83f7003e31f407b801d0085007e002800d02ae391a00cc001000600142168385011e00340358489020a0fea009c00300020e14047800d00d6004c00c801f045a044c03993cb02de041411f8157000a3cc486982292095007e0098019001a08b40018001070a011c006806b06061224039939f02de090c07f4019800600041c2800d00d6002c11680728027021c03581130032138c0018013079e0ddc006805f021e133c06b40198026000c00c83c711a1006600183cf002600040018005085a0e0c1c28047001a08b400c8305003e05f423e89251aee10e490d8078803f000c000838500260034116887300334c9c0968001000a10b4047804705920f5c63e850b00b6040a009c00d00d6004c18180cb023e005425e80a5018a0e1c04280cd093202f200ac3cf0005) (q (ReplayFast.packedGroup 3 0xcc321826c800f001c00986710021004e0008003001203940e640078006002400984bd07a219c40038048802700040028003001210bc28d842b001a15441f780110082181c06d833500260434024401380d603e400686ab00e2102493f8bd1089a0302008c001000a002400d842e8013003400080030706004c20f8551010e00549c58053033a002400e8047097a12dca3440098002000c1c18087001a004c2a8841f002a014c0ce938b008e002425e84fc801300040018383010e00340098551083e00549c592cb0022002200ac087002a19c400e4015801a004c2a8801526a2021c004825500210056043800d0006) (ReplayFast.packedGroup 2 0x21cdc04580248003013c0008003000e1cfc07986050c0e093c047800d000a00bc9a49179012e10b4215831b070638349658550800f000c00480e50012001c0068001000a000c21780d508561544282800b011a013418782310151002e006822d011e01ac166811300aa003c39d800b0186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31099 : (runProg 6 (evenMask 217) (s31099,get4 s31099 0) p31099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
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
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h99 h104 h106 h112 h116 h120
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
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,Z7305,(R u1 Z3 1)⟩,⟨Z980,Z4732,Z980,Z980⟩,⟨(R u40 Z1926 40),(R (R Z5296 u84 84) u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2821 63),Z6614,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z190 u84 84),Z4000,Z7577,(R Z190 u84 84)⟩,⟨Z1294,Z4871,Z1294,Z1294⟩,⟨Z2143,Z5600,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z6814,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z475,Z4168,(R Z7721 u94 94),Z475⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5016 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2328,(R Z5817 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3234 63),(R Z6922 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4438,(R Z7850 u116 116),(R (R Z721 u70 70) u94 94)⟩,⟨Z1737,Z5160,Z1737,Z1737⟩,⟨(R u113 Z2534 113),Z6264,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R (R Z7031 u70 70) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,Z7354,(R u65 Z28 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4761 u106 106),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1956,(R Z5481 u106 106),Z1956,Z1956⟩,⟨(R u49 Z2921 49),(R Z6713 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z256,Z4044,(R (R Z7640 u94 94) u116 116),Z256⟩,⟨Z1330,(R Z4912 u76 76),Z1330,Z1330⟩,⟨Z2191,Z5671,Z2191,Z2191⟩,⟨Z3100,(R Z6833 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z525 15),(R Z4214 u84 84),(R Z7739 u99 99),(R u15 Z525 15)⟩,⟨(R u22 Z1502 22),(R (R Z5041 u76 76) u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u48 Z2351 48),(R Z5988 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3259 127),(R Z6961 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4488 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,(R Z5220 u84 84),Z1818,Z1818⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6404,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3538,Z7095,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3848,Z7417,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1159 88),Z4805,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2028 u99 99) u104 104),Z5531,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z2979,Z6735,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z343 79),(R Z4082 u76 76),(R Z7664 u116 116),(R u79 Z343 79)⟩,⟨Z1381,(R Z4957 u76 76),Z1381,Z1381⟩,⟨Z2246,Z5730,Z2246,Z2246⟩,⟨(R u63 Z3136 63),(R Z6854 u99 99),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,Z4318,Z7764,Z618⟩,⟨(R u22 Z1518 22),(R Z5072 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2367,(R (R Z6058 u70 70) u94 94),Z2367,Z2367⟩,⟨Z3317,(R (R Z6987 u70 70) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4536,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1836 40),(R Z5248 u84 84),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2670 u56 56),Z6476,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3594,(R Z7124 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z149,Z3881,(R Z7443 u94 94),Z149⟩,⟨(R Z1260 u17 17),Z4848,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2104,Z5553,Z2104,Z2104⟩,⟨Z3013,Z6774,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z426 1),Z4130,(R Z7692 u94 94),(R u1 Z426 1)⟩,⟨Z1404,(R Z4985 u76 76),Z1404,Z1404⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5772 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3198,(R Z6881 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z676,Z4374,Z7810,Z676⟩,⟨(R Z1631 u24 24),Z5136,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6124,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3392,(R (R Z7008 u70 70) u99 99),Z3392,Z3392⟩⟩,⟨⟨Z925,Z4620,Z925,Z925⟩,⟨Z1891,(R (R Z5270 u84 84) u106 106),Z1891,Z1891⟩,⟨(R u113 Z2744 113),Z6540,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R Z7149 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,Z7333,(R u1 Z9 1)⟩,⟨Z1023,(R Z4740 u76 76),Z1023,Z1023⟩,⟨Z1931,(R Z5306 u84 84),Z1931,Z1931⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6628,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z194,Z4010,(R Z7584 u94 94),Z194⟩,⟨Z1298,Z4877,Z1298,Z1298⟩,⟨Z2147,(R Z5618 u106 106),Z2147,Z2147⟩,⟨Z3073,Z6819,Z3073,Z3073⟩⟩,⟨⟨Z484,Z4186,(R Z7725 u94 94),Z484⟩,⟨Z1452,(R (R Z5022 u76 76) u106 106),Z1452,Z1452⟩,⟨Z2338,(R Z5841 u106 106),Z2338,Z2338⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6930 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4450,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1757,Z5167,Z1757,Z1757⟩,⟨(R u113 Z2538 113),Z6286,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R (R Z7035 u70 70) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R (R Z7367 u99 99) u116 116),(R u65 Z32 65)⟩,⟨(R u22 Z1086 22),(R Z4770 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5493 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2943 113),(R Z6719 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z269,(R Z4052 u76 76),Z7644,Z269⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4923 u76 76) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2212 u47 47),Z5686,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3110,(R Z6838 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),(R Z4222 u84 84),Z7744,(R u79 Z555 79)⟩,⟨Z1506,(R Z5056 u76 76),Z1506,Z1506⟩,⟨Z2355,Z6012,Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R (R Z6973 u70 70) u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4496,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1823 40),(R Z5225 u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6428,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3553,Z7102,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,Z7429,(R u1 Z91 1)⟩,⟨Z1171,Z4817,Z1171,Z1171⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5535 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2987,(R Z6739 u99 99),Z2987,Z2987⟩⟩,⟨⟨Z353,(R Z4090 u76 76),Z7677,Z353⟩,⟨Z1392,(R Z4969 u76 76),Z1392,Z1392⟩,⟨Z2251,(R Z5737 u106 106),Z2251,Z2251⟩,⟨(R u127 Z3152 127),(R Z6860 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z643,Z4326,Z7768,Z643⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5104,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,(R (R Z6068 u70 70) u99 99),Z2384,Z2384⟩,⟨Z3324,(R (R Z6991 u70 70) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z792 79),Z4558,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5256 u84 84),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2700,(R Z6496 u94 94),Z2700,Z2700⟩,⟨Z3615,(R Z7128 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3915,Z7451,Z159⟩,⟨Z1268,(R Z4852 u106 106),Z1268,Z1268⟩,⟨Z2122,(R Z5559 u106 106),Z2122,Z2122⟩,⟨(R Z3017 u106 106),Z6778,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R Z7696 u94 94),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z4995 u76 76) u106 106),Z1408,Z1408⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5789 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3203,(R Z6889 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z690,Z4398,(R Z7815 u116 116),Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6140,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R Z7013 u70 70) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z961,Z4632,Z961,Z961⟩,⟨Z1897,(R Z5276 u84 84),Z1897,Z1897⟩,⟨(R u22 Z2762 22),(R Z6558 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3661,(R Z7160 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7341,(R u65 Z20 65)⟩,⟨(R u22 Z1032 22),(R Z4749 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u40 Z1937 40),(R Z5424 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2849 127),Z6672,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4018,Z7626,(R u1 Z213 1)⟩,⟨Z1304,(R Z4883 u106 106),Z1304,Z1304⟩,⟨Z2151,(R Z5632 u106 106),Z2151,Z2151⟩,⟨Z3084,Z6824,Z3084,Z3084⟩⟩,⟨⟨(R Z506 u76 76),(R Z4198 u84 84),(R Z7729 u94 94),(R Z506 u76 76)⟩,⟨Z1490,(R Z5028 u76 76),Z1490,Z1490⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R Z6938 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4470,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1762 u106 106),(R Z5176 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2542 49),(R Z6306 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,Z7058,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R Z7385 u116 116),(R u1 Z37 1)⟩,⟨(R u22 Z1096 22),(R Z4775 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1977,(R Z5514 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6723 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4064 u76 76),Z7650,(R u15 Z315 15)⟩,⟨Z1363,(R (R Z4927 u76 76) u84 84),Z1363,Z1363⟩,⟨Z2225,(R Z5710 u106 106),Z2225,Z2225⟩,⟨(R Z3119 u116 116),Z6844,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z579,(R Z4232 u84 84),Z7754,Z579⟩,⟨Z1510,(R Z5061 u84 84),Z1510,Z1510⟩,⟨(R u48 Z2359 48),Z6028,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3271 63),(R Z6978 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4512,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1827,(R Z5229 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7109 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,Z7433,(R u1 Z104 1)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z4824,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5543,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2992,(R Z6745 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z385 88),(R Z4098 u76 76),(R Z7682 u116 116),(R u88 Z385 88)⟩,⟨Z1396,(R Z4973 u76 76),Z1396,Z1396⟩,⟨(R u48 Z2255 48),Z5756,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3163 127),Z6870,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4344 u106 106),(R (R Z7788 u99 99) u116 116),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5109,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6084 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3328,(R Z6996 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4584,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5260 u84 84),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),(R Z6512 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7134 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,Z3980,Z7466,Z164⟩,⟨Z1285,Z4860,Z1285,Z1285⟩,⟨(R Z2134 u106 106),(R Z5566 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z6783,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4150,(R (R Z7703 u94 94) u99 99),(R u65 Z450 65)⟩,⟨Z1412,(R Z5004 u76 76),Z1412,Z1412⟩,⟨Z2302,Z5795,Z2302,Z2302⟩,⟨Z3217,(R Z6896 u70 70),Z3217,Z3217⟩⟩,⟨⟨Z695,Z4414,(R Z7837 u116 116),Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5147,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z7023 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R Z965 u84 84),(R Z4652 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1906,(R Z5283 u84 84),Z1906,Z1906⟩,⟨Z2787,(R Z6572 u99 99),Z2787,Z2787⟩,⟨Z3689,(R Z7167 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7348 u94 94),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),Z4756,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1941,Z5464,Z1941,Z1941⟩,⟨(R u120 (R u88 Z2900 88) 120),Z6688,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨(R u65 Z238 65),Z4028,(R Z7635 u94 94),(R u65 Z238 65)⟩,⟨(R u18 Z1308 18),Z4897,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2155,(R Z5656 u106 106),Z2155,Z2155⟩,⟨Z3088,Z6828,Z3088,Z3088⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4206 u84 84),(R Z7735 u99 99),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),(R Z5035 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2347,Z5930,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4480,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R Z5208 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2547 49),(R Z6314 u99 99),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7067,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3823,(R Z7395 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1153 u24 24),(R Z4779 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1984 40),Z5522,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2961,(R Z6729 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R Z4072 u76 76),(R (R Z7657 u99 99) u116 116),(R u79 Z331 79)⟩,⟨Z1370,(R (R Z4931 u76 76) u84 84),Z1370,Z1370⟩,⟨(R Z2240 u99 99),(R Z5718 u106 106),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3123 u116 116),(R Z6848 u99 99),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z588,(R Z4248 u84 84),Z7759,Z588⟩,⟨(R u22 Z1514 22),(R Z5065 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u48 Z2363 48),(R Z6044 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3294 127),(R (R Z6982 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4522,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1831 40),(R Z5237 u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2656,Z6456,Z2656,Z2656⟩,⟨Z3579,(R Z7118 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R Z7439 u94 94),(R u65 Z126 65)⟩,⟨Z1236,(R Z4831 u106 106),Z1236,Z1236⟩,⟨Z2084,Z5549,Z2084,Z2084⟩,⟨Z3004,Z6767,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z411 1),(R Z4118 u76 76),(R Z7686 u116 116),(R u1 Z411 1)⟩,⟨Z1400,(R Z4980 u76 76),Z1400,Z1400⟩,⟨(R u48 Z2261 48),Z5763,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,Z6876,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4366,Z7803,(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z5118,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6094 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z7000 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R Z4596 u106 106),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1879,(R Z5266 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2733 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,(R Z7144 u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z174,Z3992,(R Z7486 u116 116),Z174⟩,⟨(R u18 Z1290 18),Z4867,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2139,Z5579,Z2139,Z2139⟩,⟨(R u127 Z3051 127),Z6791,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z463,Z4156,(R (R Z7709 u94 94) u116 116),Z463⟩,⟨Z1424,(R Z5012 u76 76),Z1424,Z1424⟩,⟨(R Z2318 u47 47),(R Z5801 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3226 u94 94),(R Z6900 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z710,Z4422,Z7844,Z710⟩,⟨Z1733,Z5156,Z1733,Z1733⟩,⟨(R u113 Z2530 113),Z6248,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3449,(R Z7027 u70 70),Z3449,Z3449⟩⟩,⟨⟨(R u18 Z972 18),Z4676,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1922,(R Z5290 u84 84),Z1922,Z1922⟩,⟨Z2796,(R Z6597 u99 99),Z2796,Z2796⟩,⟨Z3696,(R Z7171 u116 116),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7320,(R u1 Z4 1)⟩,⟨(R u18 Z984 18),(R Z4733 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u40 Z1927 40),(R (R Z5297 u84 84) u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4002,(R (R Z7579 u94 94) u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨Z1295,Z4874,Z1295,Z1295⟩,⟨Z2144,Z5606,Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z6815 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z478,Z4170,(R Z7722 u94 94),Z478⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5019 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2329,(R Z5818 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R Z6924 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4440,(R Z7852 u116 116),(R (R Z722 u70 70) u94 94)⟩,⟨Z1750,Z5163,Z1750,Z1750⟩,⟨(R u113 Z2535 113),Z6272,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7032 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7356,(R u65 Z29 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4763,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1958,(R Z5488 u106 106),Z1958,Z1958⟩,⟨(R u49 Z2929 49),(R Z6715 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u22 Z261 22),Z4046,(R Z7641 u94 94),(R u22 Z261 22)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4914 u76 76) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2203,Z5672,Z2203,Z2203⟩,⟨Z3101,(R Z6835 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4216 u84 84),(R Z7740 u99 99),(R u15 Z531 15)⟩,⟨Z1503,(R Z5045 u76 76),Z1503,Z1503⟩,⟨(R u48 Z2352 48),Z5992,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3260 127),(R (R Z6968 u70 70) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4490,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1819 40),(R Z5222 u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2572 113),(R Z6408 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3539,(R Z7096 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7422,(R u65 Z63 65)⟩,⟨(R u88 Z1161 88),(R Z4806 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2029 u99 99),Z5532,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2981,Z6736,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z344 79),(R Z4084 u76 76),Z7665,(R u79 Z344 79)⟩,⟨Z1388,(R (R Z4959 u76 76) u106 106),Z1388,Z1388⟩,⟨(R u48 Z2247 48),Z5731,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3138 63),(R Z6855 u99 99),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4320,Z7765,(R u15 Z621 15)⟩,⟨Z1519,Z5093,Z1519,Z1519⟩,⟨Z2368,(R (R Z6060 u70 70) u94 94),Z2368,Z2368⟩,⟨Z3318,(R (R Z6988 u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4548,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1837 40),(R Z5249 u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2671,Z6480,Z2671,Z2671⟩,⟨Z3595,(R (R Z7125 u94 94) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z150,Z3882,(R Z7444 u99 99),Z150⟩,⟨Z1262,Z4849,Z1262,Z1262⟩,⟨Z2107,Z5554,Z2107,Z2107⟩,⟨(R Z3014 u106 106),Z6775,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4132,(R Z7693 u94 94),(R u65 Z434 65)⟩,⟨Z1405,(R Z4989 u76 76),Z1405,Z1405⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5773 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3199,(R Z6882 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z682,Z4384,Z7811,Z682⟩,⟨(R u88 Z1649 88),Z5137,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6128 u94 94),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3394,(R Z7010 u70 70),Z3394,Z3394⟩⟩,⟨⟨Z926,(R Z4624 u106 106),Z926,Z926⟩,⟨Z1893,(R Z5271 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,Z7151,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z7338,(R u1 Z12 1)⟩,⟨(R u22 Z1025 22),(R Z4742 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1933,(R Z5312 u84 84),Z1933,Z1933⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6656,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4012,(R (R Z7585 u94 94) u116 116),(R u1 Z200 1)⟩,⟨(R u18 Z1299 18),Z4878,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2148,Z5623,Z2148,Z2148⟩,⟨Z3075,(R Z6820 u99 99),Z3075,Z3075⟩⟩,⟨⟨Z485,Z4188,(R Z7726 u94 94),Z485⟩,⟨Z1454,(R Z5023 u76 76),Z1454,Z1454⟩,⟨Z2339,(R Z5845 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1759 u106 106),Z5171,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2539 113),Z6288,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3467,(R Z7036 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R Z7368 u99 99),(R u65 Z34 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4771 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5510,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,(R (R Z4054 u76 76) u84 84),Z7646,Z300⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4924 u76 76) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2214 u47 47),Z5707,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3113,(R Z6839 u99 99),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z556 79),(R Z4224 u84 84),(R Z7745 u116 116),(R u79 Z556 79)⟩,⟨Z1507,(R Z5058 u84 84),Z1507,Z1507⟩,⟨Z2356,Z6013,Z2356,Z2356⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6974 u70 70),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4506,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1824 40),(R Z5226 u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2594,Z6432,Z2594,Z2594⟩,⟨Z3559,Z7106,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,Z7430,(R u1 Z92 1)⟩,⟨Z1181,Z4818,Z1181,Z1181⟩,⟨(R u40 Z2037 40),Z5536,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2989,Z6740,Z2989,Z2989⟩⟩,⟨⟨(R u40 Z360 40),(R Z4092 u76 76),Z7678,(R u40 Z360 40)⟩,⟨Z1393,(R Z4970 u76 76),Z1393,Z1393⟩,⟨Z2252,Z5752,Z2252,Z2252⟩,⟨(R u127 Z3153 127),Z6861,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4332,(R Z7770 u99 99),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5106,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2394,(R Z6070 u70 70),Z2394,Z2394⟩,⟨Z3325,(R (R Z6992 u70 70) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4560,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5257 u84 84),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u49 Z2706 49),(R (R Z6498 u94 94) u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,Z7131,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z160,(R Z3974 u76 76),(R (R Z7458 u99 99) u116 116),Z160⟩,⟨Z1274,Z4857,Z1274,Z1274⟩,⟨(R Z2130 u106 106),Z5561,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R (R Z7700 u94 94) u99 99),(R u65 Z446 65)⟩,⟨Z1409,(R Z5001 u76 76),Z1409,Z1409⟩,⟨Z2295,Z5790,Z2295,Z2295⟩,⟨Z3208,(R (R Z6890 u70 70) u94 94),Z3208,Z3208⟩⟩,⟨⟨Z691,Z4400,(R Z7816 u116 116),Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z6148,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z7014 u70 70),Z3417,Z3417⟩⟩,⟨⟨Z962,Z4642,Z962,Z962⟩,⟨Z1899,(R Z5277 u84 84),Z1899,Z1899⟩,⟨(R u22 Z2773 22),Z6562,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3663,Z7162,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7342,(R u65 Z21 65)⟩,⟨Z1065,(R Z4750 u76 76),Z1065,Z1065⟩,⟨(R u40 Z1938 40),Z5429,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2850 127),Z6676,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4020,Z7629,(R u65 Z232 65)⟩,⟨(R u18 Z1305 18),(R Z4884 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2152,Z5653,Z2152,Z2152⟩,⟨Z3085,Z6825,Z3085,Z3085⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4200 u84 84),(R (R Z7730 u94 94) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,(R (R Z5029 u76 76) u106 106),Z1491,Z1491⟩,⟨Z2343,Z5882,Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R Z6940 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4472,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u106 106),(R Z5177 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2543 49),(R Z6308 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,Z7062,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3794,Z7387,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4776 u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u40 Z1978 40),Z5515,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2955 113),(R Z6726 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4066 u76 76),Z7651,(R u15 Z318 15)⟩,⟨Z1364,(R (R Z4928 u76 76) u84 84),Z1364,Z1364⟩,⟨(R Z2236 u99 99),Z5715,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3120,(R Z6845 u116 116),Z3120,Z3120⟩⟩,⟨⟨Z580,(R Z4234 u84 84),Z7755,Z580⟩,⟨(R u22 Z1511 22),(R Z5062 u84 84),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u48 Z2360 48),(R Z6032 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6979 u70 70) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4516,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R Z5233 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z6449 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,Z7112,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R Z7434 u94 94),(R u65 Z115 65)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z4825,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5544 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2995,Z6746,Z2995,Z2995⟩⟩,⟨⟨(R u88 Z396 88),(R Z4100 u76 76),Z7683,(R u88 Z396 88)⟩,⟨Z1397,(R Z4974 u76 76),Z1397,Z1397⟩,⟨Z2258,Z5759,Z2258,Z2258⟩,⟨(R u127 Z3164 127),(R Z6871 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4348,(R Z7792 u99 99),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5110,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2399 u106 106),(R Z6088 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3351,(R Z6997 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z4586,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1871,(R (R Z5261 u84 84) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R Z6516 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,Z7136,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z165,(R Z3982 u84 84),Z7481,Z165⟩,⟨Z1286,(R Z4861 u106 106),Z1286,Z1286⟩,⟨Z2135,(R Z5567 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6785,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4152,(R (R Z7704 u94 94) u99 99),(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5005 u76 76) u106 106),Z1413,Z1413⟩,⟨Z2303,(R Z5796 u106 106),Z2303,Z2303⟩,⟨Z3220,(R Z6897 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z696,Z4416,Z7839,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6234,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R (R Z7024 u70 70) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z966 u84 84),(R Z4656 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1918,(R Z5284 u84 84),Z1918,Z1918⟩,⟨(R u120 Z2790 120),(R Z6580 u99 99),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3690,Z7168,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7349 u94 94),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),Z4757,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1942,(R Z5466 u106 106),Z1942,Z1942⟩,⟨(R u120 (R (R Z2906 u104 104) u116 116) 120),Z6696,(R u120 (R (R Z2906 u104 104) u116 116) 120),(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4030,(R Z7637 u94 94),(R u65 Z239 65)⟩,⟨Z1317,(R (R Z4904 u76 76) u84 84),Z1317,Z1317⟩,⟨Z2156,Z5661,Z2156,Z2156⟩,⟨Z3091,(R Z6829 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z512,(R Z4208 u84 84),(R Z7736 u99 99),Z512⟩,⟨(R Z1496 u94 94),(R (R Z5036 u76 76) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2348,(R Z5956 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z6944 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4482,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R Z5212 u84 84),Z1786,Z1786⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6332,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3506,(R Z7071 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R Z7396 u116 116),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R Z4782 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5523,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2965,(R Z6730 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4074 u76 76),(R Z7658 u99 99),(R u79 Z335 79)⟩,⟨Z1371,(R (R Z4932 u76 76) u84 84),Z1371,Z1371⟩,⟨(R Z2241 u99 99),Z5723,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3124,(R Z6851 u99 99),Z3124,Z3124⟩⟩,⟨⟨Z589,(R Z4250 u84 84),(R Z7760 u116 116),Z589⟩,⟨(R u22 Z1515 22),(R (R Z5066 u84 84) u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u48 Z2364 48),(R Z6052 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R (R Z6983 u70 70) u94 94) u99 99),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4524,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1832,(R Z5238 u84 84),Z1832,Z1832⟩,⟨Z2662,Z6464,Z2662,Z2662⟩,⟨Z3589,(R (R Z7119 u94 94) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R Z7440 u94 94),(R u65 Z128 65)⟩,⟨Z1247,Z4837,Z1247,Z1247⟩,⟨Z2086,Z5550,Z2086,Z2086⟩,⟨Z3006,(R Z6768 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),(R Z4120 u76 76),(R (R Z7688 u94 94) u99 99),(R u1 Z414 1)⟩,⟨Z1401,(R Z4981 u76 76),Z1401,Z1401⟩,⟨Z2266,Z5766,Z2266,Z2266⟩,⟨Z3177,(R Z6878 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4368,Z7804,(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z5127,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6096 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3373,(R (R Z7004 u70 70) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4600,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1880,(R Z5267 u84 84),Z1880,Z1880⟩,⟨(R u113 Z2738 113),(R Z6528 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7146,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z180,Z3994,(R Z7487 u116 116),Z180⟩,⟨Z1291,Z4868,Z1291,Z1291⟩,⟨Z2140,Z5580,Z2140,Z2140⟩,⟨(R u127 Z3056 127),Z6792,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z465,Z4158,(R Z7710 u94 94),Z465⟩,⟨Z1427,(R Z5013 u76 76),Z1427,Z1427⟩,⟨(R Z2319 u47 47),Z5805,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3227 u94 94),(R Z6917 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4424,Z7845,(R (R Z718 u70 70) u94 94)⟩,⟨Z1734,Z5157,Z1734,Z1734⟩,⟨(R u113 Z2531 113),(R Z6250 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R (R Z7028 u70 70) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u18 Z973 18),Z4692,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1923,(R Z5291 u84 84),Z1923,Z1923⟩,⟨(R Z2804 u86 86),(R Z6600 u99 99),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3697,Z7295,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7321 u94 94),(R u1 Z7 1)⟩,⟨(R u18 Z985 18),(R (R Z4734 u76 76) u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z1928 40),(R Z5302 u84 84),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6624,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4006,(R Z7580 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R u18 Z1296 18),Z4875,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2145,Z5608,Z2145,Z2145⟩,⟨Z3068,Z6817,Z3068,Z3068⟩⟩,⟨⟨Z481,Z4172,(R Z7723 u94 94),Z481⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5020 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2330,Z5831,Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R Z6927 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4444 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1751,Z5164,Z1751,Z1751⟩,⟨(R u113 Z2536 113),Z6276,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z7033 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7359 u116 116),(R u65 Z30 65)⟩,⟨(R u22 Z1084 22),Z4767,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1967,(R Z5489 u106 106),Z1967,Z1967⟩,⟨(R u49 Z2932 49),(R Z6716 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4048,(R Z7642 u94 94),(R u22 Z263 22)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4916 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2204,(R Z5673 u106 106),Z2204,Z2204⟩,⟨Z3107,(R (R Z6836 u94 94) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z550 79),(R Z4218 u84 84),Z7742,(R u79 Z550 79)⟩,⟨Z1504,(R Z5046 u76 76),Z1504,Z1504⟩,⟨Z2353,Z6000,Z2353,Z2353⟩,⟨(R u127 Z3261 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4492,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,(R Z5223 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2573 113),Z6412,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,Z7097,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R Z7423 u94 94),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),Z4815,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5533,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2984,(R Z6737 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z346 79),(R Z4086 u76 76),Z7666,(R u79 Z346 79)⟩,⟨Z1389,(R Z4966 u76 76),Z1389,Z1389⟩,⟨(R u48 Z2248 48),(R Z5733 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3140 63),Z6857,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R Z7766 u116 116),(R u15 Z622 15)⟩,⟨(R u22 Z1520 22),(R Z5095 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2382,(R Z6064 u70 70),Z2382,Z2382⟩,⟨Z3319,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z786 79),Z4550,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1838,(R (R Z5251 u84 84) u106 106),Z1838,Z1838⟩,⟨(R Z2672 u56 56),(R Z6482 u116 116),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3613,(R Z7126 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z152,Z3885,Z7448,Z152⟩,⟨Z1264,Z4850,Z1264,Z1264⟩,⟨Z2108,Z5557,Z2108,Z2108⟩,⟨(R Z3015 u106 106),(R Z6776 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4136,(R (R Z7694 u94 94) u116 116),(R u65 Z437 65)⟩,⟨Z1406,(R Z4991 u76 76),Z1406,Z1406⟩,⟨(R (R Z2292 u76 76) u106 106),Z5774,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3200,Z6883,Z3200,Z3200⟩⟩,⟨⟨Z688,Z4392,Z7813,Z688⟩,⟨(R u88 Z1650 88),Z5138,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2509 49),Z6132,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7011 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R Z940 u17 17),Z4626,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1894,(R Z5272 u84 84),Z1894,Z1894⟩,⟨Z2750,Z6552,Z2750,Z2750⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3724,Z7339,(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 Z1027 22),(R (R Z4744 u76 76) u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u40 Z1935 40),Z5421,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2846 127),Z6660,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4014,(R Z7587 u94 94),(R u1 Z201 1)⟩,⟨(R u18 Z1302 18),Z4881,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2149,(R Z5625 u106 106),Z2149,Z2149⟩,⟨Z3079,Z6821,Z3079,Z3079⟩⟩,⟨⟨Z491,(R Z4194 u84 84),(R (R Z7727 u94 94) u116 116),Z491⟩,⟨Z1456,(R Z5024 u76 76),Z1456,Z1456⟩,⟨Z2340,(R Z5846 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z6936 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4466,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1760 u106 106),(R Z5172 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2540 113),Z6292,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7056,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3771,(R Z7374 u116 116),Z35⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4773 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5511,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u113 Z2947 113),(R Z6721 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4056 u76 76) u84 84),Z7648,(R u15 Z308 15)⟩,⟨Z1341,(R (R Z4925 u76 76) u84 84),Z1341,Z1341⟩,⟨Z2218,Z5708,Z2218,Z2218⟩,⟨Z3116,Z6842,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4226 u84 84) u106 106),Z7746,(R u79 Z557 79)⟩,⟨(R u22 Z1508 22),(R Z5059 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2357,Z6016,Z2357,Z2357⟩,⟨(R u63 Z3268 63),(R Z6976 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4508,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1825 40),(R Z5227 u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7107 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R Z7431 u116 116),(R u1 Z101 1)⟩,⟨(R u88 Z1216 88),(R Z4819 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5540,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2990,Z6742,Z2990,Z2990⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4094 u76 76) u106 106),(R Z7679 u116 116),(R u40 Z366 40)⟩,⟨Z1394,(R Z4971 u76 76),Z1394,Z1394⟩,⟨(R u48 Z2253 48),Z5753,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3154 127),Z6862,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4336,(R Z7775 u99 99),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5107,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6072 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3326,(R Z6993 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5258 u84 84),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u49 Z2712 49),(R (R Z6500 u94 94) u99 99),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3618,Z7132,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,(R Z3976 u76 76),(R Z7459 u99 99),Z161⟩,⟨Z1282,Z4858,Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z5564,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z6781,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R (R Z7701 u94 94) u99 99),(R u65 Z447 65)⟩,⟨Z1410,(R Z5002 u76 76),Z1410,Z1410⟩,⟨Z2300,Z5791,Z2300,Z2300⟩,⟨Z3211,(R Z6891 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z693,Z4402,Z7833,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5143,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6152,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3418,(R Z7015 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z963,Z4644,Z963,Z963⟩,⟨Z1901,(R (R Z5278 u84 84) u106 106),Z1901,Z1901⟩,⟨(R u120 Z2781 120),Z6564,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3665,Z7163,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7343 u94 94),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z4751 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1939 40),(R Z5436 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2852 127),(R Z6680 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4022 u106 106),(R Z7633 u94 94),(R u65 Z233 65)⟩,⟨(R u18 Z1306 18),(R Z4888 u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2153,Z5654,Z2153,Z2153⟩,⟨Z3086,(R Z6826 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4202 u84 84),(R (R Z7731 u94 94) u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1492,(R Z5030 u76 76),Z1492,Z1492⟩,⟨Z2344,Z5902,Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z6941 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4474,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,Z5186,Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z6310,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z7064,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7389 u116 116),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z4777 u84 84) u106 106),Z1129,Z1129⟩,⟨(R u40 Z1980 40),Z5519,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2956 113),(R Z6727 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4068 u76 76),(R Z7654 u99 99),(R u15 Z320 15)⟩,⟨Z1366,(R (R Z4929 u76 76) u84 84),Z1366,Z1366⟩,⟨(R Z2237 u99 99),Z5716,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3121 u116 116),Z6846,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z586,(R Z4236 u84 84),(R Z7756 u116 116),Z586⟩,⟨Z1512,(R Z5063 u84 84),Z1512,Z1512⟩,⟨(R u48 Z2361 48),(R Z6040 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3291 127),(R Z6980 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4518,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1829 40),(R Z5234 u84 84),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2635 113),(R Z6450 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3577,Z7114,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R (R Z7435 u94 94) u99 99),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4827,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R u40 Z2053 40) u56 56),Z5545,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨Z2998,Z6747,Z2998,Z2998⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4104 u76 76),Z7684,(R (R Z401 u70 70) u104 104)⟩,⟨Z1398,(R Z4977 u76 76),Z1398,Z1398⟩,⟨(R u48 Z2259 48),Z5760,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3165 127),Z6873,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4352,(R Z7793 u99 99),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5113,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6090 u70 70) u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3352,(R (R Z6998 u70 70) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z4590,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1873,(R Z5262 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2731 113),(R Z6520 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R Z7139 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z166,(R Z3984 u84 84),Z7484,Z166⟩,⟨Z1287,Z4863,Z1287,Z1287⟩,⟨Z2137,(R Z5570 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3049 127),Z6789,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z4154,(R Z7707 u94 94),Z455⟩,⟨Z1414,(R Z5010 u76 76),Z1414,Z1414⟩,⟨Z2304,(R Z5797 u106 106),Z2304,Z2304⟩,⟨Z3224,(R (R Z6898 u70 70) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z697,Z4418,(R Z7841 u116 116),Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5149,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6236,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,(R Z7025 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R Z967 u84 84),(R Z4668 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R (R Z5285 u84 84) u106 106),Z1919,Z1919⟩,⟨(R u120 Z2791 120),(R Z6584 u99 99),(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3691,Z7169,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R (R Z7350 u94 94) u116 116),(R u65 Z26 65)⟩,⟨Z1075,Z4758,Z1075,Z1075⟩,⟨Z1944,Z5473,Z1944,Z1944⟩,⟨Z2912,Z6700,Z2912,Z2912⟩⟩,⟨⟨(R Z244 u70 70),Z4032,(R Z7638 u94 94),(R Z244 u70 70)⟩,⟨Z1318,(R Z4909 u76 76),Z1318,Z1318⟩,⟨Z2157,Z5662,Z2157,Z2157⟩,⟨Z3094,(R (R Z6830 u94 94) u99 99),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z518 15),(R Z4210 u84 84),(R Z7737 u99 99),(R u15 Z518 15)⟩,⟨(R Z1497 u94 94),(R (R Z5037 u76 76) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2349 48),Z5960,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3257 127),(R Z6945 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4484,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R Z5213 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R Z6338 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3528,Z7080,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3842,(R Z7412 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1156 88),(R Z4783 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2025 u99 99) u104 104),Z5524,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z2977,Z6732,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R Z4076 u76 76),(R Z7659 u99 99),(R u79 Z340 79)⟩,⟨Z1375,(R (R Z4935 u76 76) u84 84),Z1375,Z1375⟩,⟨Z2242,Z5724,Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R Z6852 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,(R Z4252 u84 84),Z7762,Z590⟩,⟨Z1516,(R Z5067 u84 84),Z1516,Z1516⟩,⟨Z2365,(R Z6054 u70 70),Z2365,Z2365⟩,⟨(R u127 Z3297 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4528 u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1834,(R Z5245 u84 84),Z1834,Z1834⟩,⟨Z2667,Z6472,Z2667,Z2667⟩,⟨Z3591,(R Z7120 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3879,(R (R Z7441 u94 94) u116 116),(R Z139 u99 99)⟩,⟨Z1248,Z4838,Z1248,Z1248⟩,⟨Z2095,Z5551,Z2095,Z2095⟩,⟨Z3009,Z6769,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z415 1),(R Z4122 u84 84),(R Z7689 u94 94),(R u1 Z415 1)⟩,⟨Z1402,(R Z4982 u76 76),Z1402,Z1402⟩,⟨Z2276,Z5767,Z2276,Z2276⟩,⟨Z3194,Z6879,Z3194,Z3194⟩⟩,⟨⟨Z669,Z4370,(R Z7805 u116 116),Z669⟩,⟨Z1629,Z5128,Z1629,Z1629⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6100 u70 70),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3378,(R (R (R Z7006 u70 70) u99 99) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z917,Z4604,Z917,Z917⟩,⟨Z1885,(R Z5268 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2739 113),(R Z6532 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7147,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3996,(R Z7567 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1292,(R Z4869 u106 106),Z1292,Z1292⟩,⟨Z2141,Z5586,Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z6806,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,Z4160,(R Z7718 u94 94),Z471⟩,⟨Z1433,(R (R Z5014 u76 76) u106 106),Z1433,Z1433⟩,⟨Z2326,Z5810,Z2326,Z2326⟩,⟨(R Z3228 u94 94),(R Z6920 u70 70),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z719 u70 70),Z4432,(R Z7846 u116 116),(R Z719 u70 70)⟩,⟨Z1735,(R Z5158 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z6252 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7029 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u18 Z974 18),Z4704,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1924,(R (R Z5292 u84 84) u106 106),Z1924,Z1924⟩,⟨Z2806,Z6608,Z2806,Z2806⟩,⟨Z3701,(R Z7296 u94 94),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z7332 u94 94),(R u1 Z8 1)⟩,⟨(R u18 Z986 18),(R Z4737 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1929,(R Z5305 u84 84),Z1929,Z1929⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6625,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4008,(R Z7583 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R u18 Z1297 18),(R Z4876 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2146,Z5617,Z2146,Z2146⟩,⟨Z3071,(R Z6818 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z483,Z4184,(R (R Z7724 u94 94) u116 116),Z483⟩,⟨Z1447,(R Z5021 u76 76),Z1447,Z1447⟩,⟨Z2331,(R Z5838 u106 106),Z2331,Z2331⟩,⟨(R u63 Z3241 63),(R (R Z6929 u70 70) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4448,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1754,Z5166,Z1754,Z1754⟩,⟨(R u113 Z2537 113),Z6280,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R (R Z7034 u70 70) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7361,(R u65 Z31 65)⟩,⟨(R u22 Z1085 22),(R Z4769 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1971 u104 104),(R Z5492 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6718 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4050 u76 76),(R Z7643 u99 99),(R u22 Z267 22)⟩,⟨(R Z1338 u82 82),(R Z4920 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2210 u47 47),Z5679,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3109,(R Z6837 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z551 79),(R Z4220 u84 84),Z7743,(R u79 Z551 79)⟩,⟨(R u22 Z1505 22),(R Z5050 u76 76),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2354,Z6008,Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R Z6972 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4494,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,(R Z5224 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2575 113),Z6420,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,Z7101,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7424,(R u65 Z70 65)⟩,⟨Z1167,Z4816,Z1167,Z1167⟩,⟨(R u40 Z2034 40),Z5534,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2986,Z6738,Z2986,Z2986⟩⟩,⟨⟨Z349,(R Z4088 u76 76),Z7674,Z349⟩,⟨Z1390,(R Z4968 u76 76),Z1390,Z1390⟩,⟨(R u48 Z2249 48),(R Z5736 u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3151 127),Z6859,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4324,(R Z7767 u116 116),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5103,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2383,(R (R Z6066 u70 70) u99 99),Z2383,Z2383⟩,⟨Z3320,(R (R Z6990 u70 70) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z787 79),Z4552,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1859,(R Z5253 u84 84),Z1859,Z1859⟩,⟨(R Z2673 u56 56),(R Z6494 u94 94),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3614,(R Z7127 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3886,(R Z7450 u116 116),Z158⟩,⟨Z1265,Z4851,Z1265,Z1265⟩,⟨Z2121,Z5558,Z2121,Z2121⟩,⟨(R Z3016 u106 106),Z6777,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R Z7695 u94 94),(R u65 Z440 65)⟩,⟨Z1407,(R Z4993 u76 76),Z1407,Z1407⟩,⟨(R (R Z2293 u76 76) u112 112),Z5777,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3201,(R Z6886 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z689,(R Z4396 u106 106),Z7814,Z689⟩,⟨(R Z1655 u94 94),Z5139,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2514 49),(R Z6136 u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R Z7012 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R Z941 u17 17),Z4628,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1896,(R Z5275 u84 84),Z1896,Z1896⟩,⟨Z2753,Z6556,Z2753,Z2753⟩,⟨Z3651,Z7159,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z7340 u116 116),(R u65 Z19 65)⟩,⟨(R u22 Z1031 22),(R Z4745 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u40 Z1936 40),Z5422,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2847 127),Z6668,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4016,Z7622,(R u1 Z207 1)⟩,⟨(R u18 Z1303 18),Z4882,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2150,Z5631,Z2150,Z2150⟩,⟨Z3082,Z6823,Z3082,Z3082⟩⟩,⟨⟨Z502,(R Z4196 u84 84),(R Z7728 u94 94),Z502⟩,⟨Z1471,(R Z5027 u76 76),Z1471,Z1471⟩,⟨Z2341,(R Z5852 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3250 127),(R (R Z6937 u70 70) u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4468,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1761,(R Z5173 u106 106),Z1761,Z1761⟩,⟨Z2541,Z6302,Z2541,Z2541⟩,⟨Z3489,(R Z7057 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z7375,(R u1 Z36 1)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4774 u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5512,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6722 u70 70) u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4062 u76 76),(R Z7649 u116 116),(R u15 Z309 15)⟩,⟨Z1343,(R (R Z4926 u76 76) u84 84),Z1343,Z1343⟩,⟨Z2219,Z5709,Z2219,Z2219⟩,⟨(R Z3118 u116 116),Z6843,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4228 u84 84) u106 106),Z7747,(R Z562 u76 76)⟩,⟨(R u22 Z1509 22),(R Z5060 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2358,Z6024,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6977 u70 70),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨Z1826,(R (R Z5228 u84 84) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2598 49),Z6444,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,Z7108,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,Z7432,(R u1 Z103 1)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z4820,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5541,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2991,Z6744,Z2991,Z2991⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4096 u76 76) u106 106),Z7680,(R Z374 u24 24)⟩,⟨Z1395,(R (R Z4972 u76 76) u106 106),Z1395,Z1395⟩,⟨(R u48 Z2254 48),(R Z5754 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3162 127),Z6869,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4342 u106 106),(R Z7786 u99 99),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5108 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6080 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3327,(R Z6995 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4568,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5259 u84 84),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u49 Z2717 49),(R Z6504 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3619,Z7133,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,Z3978,(R Z7465 u116 116),Z163⟩,⟨Z1283,Z4859,Z1283,Z1283⟩,⟨(R Z2133 u106 106),Z5565,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6782 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R (R (R Z7702 u94 94) u99 99) u116 116),(R u65 Z449 65)⟩,⟨Z1411,(R Z5003 u76 76),Z1411,Z1411⟩,⟨Z2301,Z5794,Z2301,Z2301⟩,⟨Z3214,(R Z6895 u70 70),Z3214,Z3214⟩⟩,⟨⟨Z694,Z4404,Z7836,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5146,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z6156,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7022 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R Z964 u84 84),Z4648,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R Z5280 u84 84),Z1905,Z1905⟩,⟨(R u120 Z2782 120),Z6568,(R u120 Z2782 120),(R u120 Z2782 120)⟩,⟨Z3670,Z7166,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R (R Z7344 u94 94) u99 99),(R u65 Z23 65)⟩,⟨(R Z1071 u86 86),Z4754,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1940 40),(R Z5457 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u120 (R u88 Z2889 88) 120),Z6684,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4024 u106 106),(R (R Z7634 u94 94) u99 99),(R u65 Z237 65)⟩,⟨Z1307,Z4892,Z1307,Z1307⟩,⟨Z2154,Z5655,Z2154,Z2154⟩,⟨Z3087,Z6827,Z3087,Z3087⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4204 u84 84),(R Z7732 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),(R Z5034 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2345,Z5922,Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R Z6942 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4478,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1774,Z5192,Z1774,Z1774⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6312,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3498,(R Z7065 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7392 u116 116),(R u1 Z40 1)⟩,⟨(R Z1150 u24 24),(R Z4778 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z1983 40),Z5521,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2958 113),(R (R Z6728 u70 70) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4070 u76 76),(R Z7655 u99 99),(R u79 Z328 79)⟩,⟨Z1369,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1369,Z1369⟩,⟨Z2238,Z5717,Z2238,Z2238⟩,⟨(R Z3122 u116 116),Z6847,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z587,(R Z4246 u84 84),Z7758,Z587⟩,⟨Z1513,(R Z5064 u84 84),Z1513,Z1513⟩,⟨(R u48 Z2362 48),(R Z6042 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z6981 u70 70),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4520,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1830 40),(R Z5236 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6452 u94 94),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3578,Z7117,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R Z7436 u94 94),(R u65 Z117 65)⟩,⟨Z1235,Z4829,Z1235,Z1235⟩,⟨Z2083,Z5546,Z2083,Z2083⟩,⟨Z3002,Z6764,Z3002,Z3002⟩⟩,⟨⟨Z406,(R Z4116 u76 76),(R Z7685 u116 116),Z406⟩,⟨Z1399,(R Z4978 u76 76),Z1399,Z1399⟩,⟨(R u48 Z2260 48),(R Z5761 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3166 127),(R Z6875 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4362,(R (R Z7794 u99 99) u116 116),(R u79 Z658 79)⟩,⟨Z1606,Z5114,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6092 u70 70) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R Z6999 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z4592,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1874,(R Z5263 u84 84),Z1874,Z1874⟩,⟨(R u113 Z2732 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3635,(R Z7141 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z167,Z3990,Z7485,Z167⟩,⟨Z1288,Z4866,Z1288,Z1288⟩,⟨Z2138,(R Z5571 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3050 127),(R Z6790 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4155,(R Z7708 u94 94),Z459⟩,⟨Z1421,(R Z5011 u76 76),Z1421,Z1421⟩,⟨Z2312,(R Z5800 u106 106),Z2312,Z2312⟩,⟨(R Z3225 u94 94),(R Z6899 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z704,Z4420,(R Z7843 u116 116),Z704⟩,⟨Z1712,(R Z5150 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6244,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z7026 u70 70),Z3437,Z3437⟩⟩,⟨⟨Z969,(R Z4672 u106 106),Z969,Z969⟩,⟨Z1920,(R Z5287 u84 84),Z1920,Z1920⟩,⟨(R u120 Z2793 120),(R Z6588 u99 99),(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3694,(R Z7170 u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7352 u94 94),(R u65 Z27 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4759,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1955,(R Z5474 u106 106),Z1955,Z1955⟩,⟨(R u49 Z2920 49),Z6712,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z250 22),Z4042,(R Z7639 u94 94),(R u22 Z250 22)⟩,⟨Z1324,(R Z4910 u76 76),Z1324,Z1324⟩,⟨Z2189,Z5663,Z2189,Z2189⟩,⟨Z3096,(R Z6831 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z519 15),(R Z4212 u84 84),(R (R Z7738 u99 99) u116 116),(R u15 Z519 15)⟩,⟨Z1499,(R (R Z5040 u76 76) u106 106),Z1499,Z1499⟩,⟨(R u48 Z2350 48),Z5968,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3258 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4486 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R (R Z5215 u84 84) u106 106),Z1789,Z1789⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6348,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3536,Z7081,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,Z7413,(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),Z4804,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2027 u104 104),(R Z5525 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2978,Z6733,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),(R Z4080 u76 76),Z7662,(R u79 Z341 79)⟩,⟨Z1376,(R (R Z4936 u76 76) u84 84),Z1376,Z1376⟩,⟨(R u48 Z2243 48),(R Z5725 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3128 63),(R (R Z6853 u99 99) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,Z4314,(R Z7763 u116 116),Z591⟩,⟨(R u22 Z1517 22),(R Z5071 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2366,(R Z6056 u70 70),Z2366,Z2366⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z6986 u70 70) u94 94),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4534,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1835 40),(R Z5247 u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2668 u56 56),Z6474,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3593,(R Z7123 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7442 u94 94),Z141⟩,⟨(R Z1259 u17 17),Z4840,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2096,(R Z5552 u106 106),Z2096,Z2096⟩,⟨(R Z3012 u106 106),(R Z6770 u99 99),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4124 u84 84),(R Z7691 u94 94),(R u1 Z424 1)⟩,⟨Z1403,(R (R Z4984 u76 76) u106 106),Z1403,Z1403⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5768 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3196,Z6880,Z3196,Z3196⟩⟩,⟨⟨Z671,Z4372,Z7807,Z671⟩,⟨(R Z1630 u24 24),Z5129,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6120,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3380,(R (R Z7007 u70 70) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨Z1887,(R Z5269 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2743 113),(R Z6536 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,Z7148,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3998,(R Z7575 u116 116),(R Z189 u76 76)⟩,⟨(R u18 Z1293 18),Z4870,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2142,Z5598,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6810,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z472,(R Z4164 u106 106),(R Z7719 u94 94),Z472⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5015 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2327,Z5816,Z2327,Z2327⟩,⟨(R Z3229 u94 94),(R (R Z6921 u70 70) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4436,(R Z7849 u116 116),(R Z720 u94 94)⟩,⟨Z1736,Z5159,Z1736,Z1736⟩,⟨(R u113 Z2533 113),Z6256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7030 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z979,Z4708,Z979,Z979⟩,⟨(R u40 Z1925 40),(R (R Z5293 u84 84) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2820 63),Z6612,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3703,(R Z7304 u116 116),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31099 ok31099)
