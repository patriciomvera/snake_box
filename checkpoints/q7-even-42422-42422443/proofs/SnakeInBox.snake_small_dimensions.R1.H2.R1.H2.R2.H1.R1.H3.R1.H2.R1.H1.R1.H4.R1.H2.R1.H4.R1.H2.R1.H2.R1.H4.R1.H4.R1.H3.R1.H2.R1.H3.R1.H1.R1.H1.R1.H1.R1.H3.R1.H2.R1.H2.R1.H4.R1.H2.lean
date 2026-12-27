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
private def s26703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966985670696) (lf 57349) (lf 57349)) (node (lf 499725) (lf 918839882200645672) (lf 499725) (lf 499725)) (node (lf 630801) (lf 6789068426640514777096) (lf 630801) (lf 630801)) (node (lf 16577650871) (lf 1098986069003108412) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 783705503087001616) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 918833285667848244) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 882796790993436684) (lf 136903762043081) (lf 136903762043081)) (lf 2105595)) (node (node (lf 12282159251) (lf 117653515862040) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 9298140910026889052236) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 6789167512429386874900) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 1564823) (lf 810733700471226396) (lf 1564823) (lf 1564823)) (node (lf 4899512329) (lf 860288695306485802) (lf 4899512329) (lf 4899512329)) (node (lf 15906676941) (lf 828755793951522858) (lf 15906676941) (lf 15906676941)) (lf 3260777))) (node (node (node (lf 1335443) (lf 1116988376039227438) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 1117004865827602472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113170) (lf 7453250292487068925960) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 141303956054201) (lf 8117477227315245695044) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892706443) (lf 7084360451406527102992) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 1098976173398310924) (lf 138003542139083) (lf 138003542139083)) (lf 1056893)) (node (node (lf 3959660571) (lf 918834384642424856) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 1004410478170505224) (lf 516155) (lf 516155)) (node (lf 893029) (lf 7748515297854340235284) (lf 893029) (lf 893029)) (lf 3440955)) (node (node (lf 10805813393) (lf 9298023790048298139676) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 1004410481391730744) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17181819116) (lf 8707809052178392956970) (lf 17181819116) (lf 17181819116)) (lf 3219847))) (node (node (node (lf 107762072748165) (lf 102265520816186) (lf 107762072748165) (lf 107762072748165)) (node (lf 8929061901273753084066) (lf 9150395804158429397038) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 990866690986704904) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315707) (lf 9003074065242245660740) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 9298023783451228373008) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023605) (lf 7527172407557188288576) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869853) (lf 134148203708428) (lf 6241869853) (lf 6241869853)) (lf 3318163)) (node (node (lf 51129237020685) (lf 109956800512024) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 122608700391436) (lf 614467) (lf 614467)) (node (lf 1892519) (lf 1098959680724336660) (lf 1892519) (lf 1892519)) (lf 3195211)) (node (node (lf 10847144907794660253702) (lf 9298275991627431346204) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928551710789) (lf 1004423676336767044) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867093) (lf 9003001997752602951730) (lf 68727597867093) (lf 68727597867093)) (lf 810737552788455440))) (node (node (node (lf 40133852274697) (lf 810727101253746704) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852204085) (lf 7527109350565335220276) (lf 7852204085) (lf 7852204085)) (node (lf 9076798002144061571222) (lf 8707854069482969071624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180253) (lf 1098999263142936668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83418980840614172431630340) (lf 1134986279256752144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 918844280784126024) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 1062964968028782604) (lf 138553297944732) (lf 138553297944732)) (lf 3375385)) (node (node (lf 270359) (lf 138546787287064) (lf 270359) (lf 270359)) (node (lf 14430101705) (lf 1004418175557320724) (lf 14430101705) (lf 14430101705)) (node (lf 16846266603) (lf 1062940778772791334) (lf 16846266603) (lf 16846266603)) (lf 3359067)) (node (node (lf 57728185999369) (lf 1135006070465789992) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871749) (lf 1099000919121363032) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298276040563618513076) (lf 7969939296925250109496) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 102265520603160)))) (node (node (node (node (lf 155655) (lf 109962102112296) (lf 155655) (lf 155655)) (node (lf 1351139265865924620) (lf 1116998268757737512) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 50033618231379) (lf 8707529810309797806088) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926621122665) (lf 990907372917112892) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140957189) (lf 864770297587630096) (lf 1140957189) (lf 1140957189)) (node (lf 101717107957927) (lf 927840484922605620) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221000) (lf 1062940778772611084) (lf 136354006221000) (lf 136354006221000)) (lf 2105535)) (node (node (lf 14429905047) (lf 918829986595848216) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 981902372551442516) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 801722101559345172) (lf 1990887) (lf 1990887)) (lf 3440943)) (node (node (lf 8191210140627507527822) (lf 819740899725983772) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973286921) (lf 1004410480452206634) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 828755796904312874) (lf 7449731119) (lf 7449731119)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 963869287243235380) (lf 1409359877) (lf 1409359877)) (node (lf 12886327440) (lf 1135020364117164072) (lf 12886327440) (lf 12886327440)) (node (lf 48933972369429) (lf 801715504489578504) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121531563521802424) (lf 8117513256112264724548) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7600842263877932630150) (lf 810727103401459728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 918834385179476022) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 972878680487821324) (lf 120410684874907) (lf 120410684874907)) (lf 1056833)) (node (node (lf 10537361547) (lf 864793387331960856) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1004423672310235144) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 9002893894868871446548) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 1400995) (lf 7600977378459460927516) (lf 1400995) (lf 1400995)) (node (lf 120410282221707) (lf 107764957872188) (lf 120410282221707) (lf 120410282221707)) (node (lf 7718199347) (lf 1062942977796407338) (lf 7718199347) (lf 7718199347)) (lf 3506557))) (node (node (node (lf 10134560903) (lf 1135009371618508858) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 7600977388355065577518) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 7748515291257270468616) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 8117540285406610391122) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 8043681215233716191248) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 7600977398250670227520) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 990899676335603724) (lf 6241820749) (lf 6241820749)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 1135017065582231576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 122610042732556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 8707628905994274553894) (lf 66527500509225) (lf 66527500509225)) (lf 3211601)) (node (node (lf 1035927981531652258) (lf 95663149137960) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710733) (lf 1099000917779185732) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434676557187077582389332) (lf 990893079265771576) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 900809545336029200))) (node (node (node (lf 79791760605869319544422404) (lf 963849490866044944) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325524299797) (lf 9297996781644673400884) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973401673) (lf 765693303332175884) (lf 5973401673) (lf 5973401673)) (lf 9445872513900345131228)) (node (node (lf 810733704834072708) (lf 837755296490422296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 981894675970031688) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1062968266563715084) (lf 1827035) (lf 1827035)) (lf 3375389)) (node (node (lf 516111) (lf 864776894657396764) (lf 516111) (lf 516111)) (node (lf 14430052487) (lf 860280998456541222) (lf 14430052487) (lf 14430052487)) (node (lf 16040943787) (lf 7969876236634862157862) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 7181131819) (lf 927841584031383592) (lf 7181131819) (lf 7181131819)) (node (lf 129756131049668) (lf 765686706262343688) (lf 129756131049668) (lf 129756131049668)) (node (lf 1135043461982748852) (lf 8707836081472738623544) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 138549404860440)))) (node (node (node (node (lf 1138821) (lf 119857706909736) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 109956800512040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 747672308961034248) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66527500640313) (lf 1062968266563715132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 81000833945388945089052676) (lf 79170474672144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 1116991671688134708) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 909820588183601164) (lf 51133398278219) (lf 51133398278219)) (lf 2056383)) (node (node (lf 48932092846101) (lf 900818886352863256) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 1135026961187029076) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 9002839851673342902292) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 4362346525) (lf 9150422815860589019164) (lf 4362346525) (lf 4362346525)) (node (lf 13490495625) (lf 122607492366386) (lf 13490495625) (lf 13490495625)) (node (lf 1958063) (lf 972870983906459690) (lf 1958063) (lf 1958063)) (lf 3228021))) (node (node (node (lf 106501) (lf 837769597188259894) (lf 106501) (lf 106501)) (node (lf 63225878470707) (lf 138546787287080) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158341) (lf 7231952413996934955016) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 972885278631592004) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140957193) (lf 7084387473004291375120) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 7600923351756606799930) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 1098979471933243404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105593)) (node (node (lf 14698111123) (lf 900825483422728216) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 122606686879756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 8707809040083765051412) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 827433) (lf 9150503880653881835548) (lf 827433) (lf 827433)) (node (lf 1053962173263995018) (lf 122610042732604) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16443662515) (lf 882803388063383602) (lf 16443662515) (lf 16443662515)) (lf 3441023))) (node (node (node (lf 1171591) (lf 927851485340483656) (lf 1171591) (lf 1171591)) (node (lf 4094074931) (lf 1116988373153251374) (lf 4094074931) (lf 4094074931)) (node (lf 12618104419557713788950) (lf 9002893888271801679880) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727329366109) (lf 9003002015344788996178) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 7896125277042280857616) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 927847081992372288) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 945866977925742604) (lf 6241755165) (lf 6241755165)) (lf 3408145)) (node (node (lf 121506840682645) (lf 981896874993221656) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713432342661) (lf 129757338238988) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751456828358694338600) (lf 8117396146029278461990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277139)) (node (node (lf 2751782921) (lf 864790088797028392) (lf 2751782921) (lf 2751782921)) (node (lf 7315628109) (lf 1004423676739420234) (lf 7315628109) (lf 7315628109)) (node (lf 139104933028083) (lf 7453367412465659838520) (lf 139104933028083) (lf 139104933028083)) (lf 981874338628845584))) (node (node (node (lf 900799099506311300) (lf 6862891436130552741904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322573461) (lf 864790090139303988) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882073) (lf 945837291111350284) (lf 66526426882073) (lf 66526426882073)) (lf 1139548161054703836)) (node (node (lf 810733704834072708) (lf 1134992876326060056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 7896134317226884448332) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1056861) (lf 129749620686860) (lf 1056861) (lf 1056861)) (lf 3440927)) (node (node (lf 1319055) (lf 85767544438812) (lf 1319055) (lf 1319055)) (node (lf 126458200178888) (lf 122606687060006) (lf 126458200178888) (lf 126458200178888)) (node (lf 9224444023324234301610) (lf 8707809049979369701414) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 1053944578863022218) (lf 864793387331960872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714443) (lf 882780298318807048) (lf 16040714443) (lf 16040714443)) (node (lf 16712130803) (lf 9003002001051137835064) (lf 16712130803) (lf 16712130803)) (lf 837759151358033948)))) (node (node (node (node (lf 1204359) (lf 819750800632234030) (lf 1204359) (lf 1204359)) (node (lf 11745419407) (lf 1135017065582231592) (lf 11745419407) (lf 11745419407)) (node (lf 133055538446547) (lf 8707610875103090622472) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775325369) (lf 1098999263142838332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731956875) (lf 1134986279256391696) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418967) (lf 9298140896832749518900) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765696388745191309338) (lf 93465468026892) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1958111)) (node (node (lf 84628054252196339615170568) (lf 963869282075574296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107765) (lf 122604673400840) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 990873288056471572) (lf 7047258181) (lf 7047258181)) (lf 3506487)) (node (node (lf 270361) (lf 7600923335263932383260) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 1099000916571226162) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1098971775351881770) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 565253) (lf 864793393975787578) (lf 565253) (lf 565253)) (node (lf 100617462112403) (lf 1135026961187029032) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672078421) (lf 8707691939896383438856) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599019) (lf 8707854102468317904964) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170760) (lf 7527136352371890192400) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136297) (lf 9298059835337991585850) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 118753161871372) (lf 1810525) (lf 1810525)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 963875879145439256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 105015708942348) (lf 12953526433) (lf 12953526433)) (node (lf 1958119) (lf 990873288862040084) (lf 1958119) (lf 1958119)) (lf 3260741)) (node (node (lf 1368103) (lf 981870486714220572) (lf 1368103) (lf 1368103)) (node (lf 6241755211) (lf 134155384815676) (lf 6241755211) (lf 6241755211)) (node (lf 16846315699) (lf 1098976173398392882) (lf 16846315699) (lf 16846315699)) (lf 89619861536784))) (node (node (node (lf 1122313) (lf 963883580894396494) (lf 1122313) (lf 1122313)) (node (lf 7852171315) (lf 7527091336166825705524) (lf 7852171315) (lf 7852171315)) (node (lf 16577667287) (lf 8117540244724680163336) (lf 16577667287) (lf 16577667287)) (node (lf 114852675792889672121417788) (lf 990910672257384536) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 927820693713305616) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532897460) (lf 981890277923520576) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733389981) (lf 1062960569982205964) (lf 121510733389981) (lf 121510733389981)) (lf 3178773)) (node (node (lf 120957017759898) (lf 1117005965339246616) (lf 120957017759898) (lf 120957017759898)) (node (lf 112163609419908) (lf 1004403881905946644) (lf 112163609419908) (lf 112163609419908)) (node (lf 7449960523) (lf 945847186716327974) (lf 7449960523) (lf 7449960523)) (lf 3408215)) (node (node (lf 57727112241161) (lf 98961684070440) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 1004423677276291154) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028021) (lf 882806689014251576) (lf 139104933028021) (lf 139104933028021)) (lf 10939072536))) (node (node (node (lf 5033271307) (lf 702640712344371216) (lf 5033271307) (lf 5033271307)) (node (lf 1098979476296319124) (lf 7600959377255090946100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426865689) (lf 1098959680723648524) (lf 66526426865689) (lf 66526426865689)) (lf 1007735)) (node (node (lf 5838675991) (lf 109955994943512) (lf 5838675991) (lf 5838675991)) (node (lf 4362575931) (lf 981896874993287244) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 7231871355800711905300) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 1269903) (lf 783712102706954268) (lf 1269903) (lf 1269903)) (node (lf 126458200178822) (lf 1004421475300212774) (lf 126458200178822) (lf 126458200178822)) (node (lf 13429788191944845590604) (lf 8707836071577133973542) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3260771)) (node (node (lf 892971) (lf 981886979388424232) (lf 892971) (lf 892971)) (node (lf 5302231057) (lf 990866690986311688) (lf 5302231057) (lf 5302231057)) (node (lf 16577880279) (lf 945863679390810172) (lf 16577880279) (lf 16577880279)) (lf 927831143905607708))))) (node (node (node (node (node (lf 90117) (lf 100066497314856) (lf 90117) (lf 90117)) (node (lf 892989) (lf 927847081589604392) (lf 892989) (lf 892989)) (node (lf 598033) (lf 666607515668217864) (lf 598033) (lf 598033)) (node (lf 9150697582724241866934) (lf 972888576092618812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624500363) (lf 810727101253877776) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 8043699249423435006004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006221000) (lf 945847186716147724) (lf 136354006221000) (lf 136354006221000)) (lf 2105591)) (node (node (lf 14429642899) (lf 119852807553048) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 9298276018015710412876) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 765693304540315668) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 1826967) (lf 9150395794262824747036) (lf 1826967) (lf 1826967)) (node (lf 57730333745221) (lf 105014769451050) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484301) (lf 7231952432688632627242) (lf 16980484301) (lf 16980484301)) (lf 3309929))) (node (node (node (lf 729663413244969092) (lf 1135002774548742190) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1581231) (lf 1135019264605519912) (lf 1581231) (lf 1581231)) (node (lf 51133264076883) (lf 7969759126551875895304) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315284696) (lf 909834883848290372) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11745222791) (lf 7379508356586416799760) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 9150449851752004452406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 101159096745996) (lf 121510733373595) (lf 121510733373595)) (lf 8658067521)) (node (node (lf 6107144219) (lf 100061195714584) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 1004413776705437704) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 7969876226739257507860) (lf 7852564549) (lf 7852564549)) (lf 3473723)) (node (node (lf 12953329821) (lf 7527172387765978988572) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 972882535221231672) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 8117540263416377835562) (lf 1990771) (lf 1990771)) (lf 3375485))) (node (node (node (lf 1105927) (lf 963872585778118714) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 864786791604420654) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 74773770502152) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 8707836091368343273546) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 7527172381168909221904) (lf 10134659219) (lf 10134659219)) (node (lf 31339638497305) (lf 7600959383852160712768) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605909) (lf 909834881834975244) (lf 68725718605909) (lf 68725718605909)) (lf 3178761)) (node (node (lf 51131384569877) (lf 963880277192015896) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 122609103093772) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 6789167522324991524902) (lf 66527500755017) (lf 66527500755017)) (lf 3244363)) (node (node (lf 10847144912192706764806) (lf 810743593928343592) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 42336231399437) (lf 107764958167108) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 1098976173398753330) (lf 68727597867061) (lf 68727597867061)) (lf 819744752043212816))) (node (node (node (lf 40134926016521) (lf 864770297587499024) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864341) (lf 7600896326860307644468) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 9003001974662858768392) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 1099008059235991656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840616371454885892) (lf 9150548910053085855760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 9298077857433082495048) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763637916) (lf 1098993765584617484) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3424537)) (node (node (lf 221207) (lf 1117010363385823256) (lf 221207) (lf 221207)) (node (lf 15503843529) (lf 1004421474092253204) (lf 15503843529) (lf 15503843529)) (node (lf 15906726091) (lf 1098969576328626214) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 1400875) (lf 864791188308672552) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 1099000919389798492) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135043461982863540) (lf 8117513249515194957880) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 109962102112280)))) (node (node (node (node (lf 155659) (lf 112161125400616) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 1135012667535654952) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 9002677715489687502856) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077785) (lf 115455700910140) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1946296333) (lf 900799095143464976) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957911) (lf 9150512901047276126260) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221000) (lf 828755793682972684) (lf 136354006221000) (lf 136354006221000)) (lf 2056439)) (node (node (lf 963870385950048390) (lf 95663149137944) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 1117010363385823316) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 9002812830075578630164) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 7047028745) (lf 972882534281707562) (lf 7047028745) (lf 7047028745)) (node (lf 1958123) (lf 8707691958588081111082) (lf 1958123) (lf 1958123)) (lf 3482023))) (node (node (node (lf 73733) (lf 981883685752750132) (lf 73733) (lf 73733)) (node (lf 1466419) (lf 117653516222504) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 801715507442368520) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315055288) (lf 945863680867319876) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187857) (lf 9150395787665754980368) (lf 1187857) (lf 1187857)) (node (lf 31339772813353) (lf 9150503894947532996662) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855771) (lf 990893079265738764) (lf 138003407855771) (lf 138003407855771)) (lf 17249050873)) (node (node (lf 12550643867) (lf 918836583665713176) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 1062972116733624328) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 7969939277134040809492) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 1466531) (lf 918820091528314908) (lf 1466531) (lf 1466531)) (node (lf 1053962173398221003) (lf 122608700391484) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577896691) (lf 9003074050948594499626) (lf 16577896691) (lf 16577896691)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 927847087293972544) (lf 11208302727) (lf 11208302727)) (node (lf 3825639475) (lf 918829987132964910) (lf 3825639475) (lf 3825639475)) (node (lf 102762974726248130400518164) (lf 7969876220142187741192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 9002984000946279481426) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 9298059812248247402512) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 918839882737614912) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 107759119400972) (lf 8389369941) (lf 8389369941)) (lf 3293453)) (node (node (lf 85837127663780156267462668) (lf 927853678659469336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 122610311200780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 801731997163995174) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162451)) (node (node (lf 1035923583015338118) (lf 1116988373152940072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241755205) (lf 1004418179181199434) (lf 6241755205) (lf 6241755205)) (node (lf 112434528969722038816768052) (lf 101162049568824) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 918823943845543952))) (node (node (node (lf 110510650499207) (lf 1116971880478343184) (lf 110510650499207) (lf 110510650499207)) (node (lf 7852171285) (lf 7379562419573154644020) (lf 7852171285) (lf 7852171285)) (node (lf 8120901719) (lf 828743699054886924) (lf 8120901719) (lf 8120901719)) (lf 1153060609606975724)) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 1117002666804412488) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1098997064119549964) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 10551816850932691550222) (lf 900805692213231644) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15503794311) (lf 1004400584578973734) (lf 15503794311) (lf 15503794311)) (node (lf 16846250187) (lf 882796793409601574) (lf 16846250187) (lf 16846250187)) (lf 3408225)) (node (node (lf 837765199679471754) (lf 963870381587218472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129757137707210) (lf 801715503818178568) (lf 129757137707210) (lf 129757137707210)) (node (lf 8121147479) (lf 9002983986652628320312) (lf 8121147479) (lf 8121147479)) (lf 89620666974236)))) (node (node (node (node (lf 1204357) (lf 136350381572136) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 963880277192015912) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 7969741112153366380552) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950812216) (lf 1098997064119550012) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1171471) (lf 963849490866176016) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 1135006070466052148) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626206978123) (lf 945849385739436044) (lf 67626206978123) (lf 67626206978123)) (lf 2023663)) (node (node (lf 48932092846089) (lf 918833285130780696) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389140541) (lf 1135043453861691476) (lf 8389140541) (lf 8389140541)) (node (lf 1089999768121016482) (lf 882786895388966932) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3359031)) (node (node (lf 270365) (lf 9297996768450533867548) (lf 270365) (lf 270365)) (node (lf 14564270217) (lf 1004410480989077554) (lf 14564270217) (lf 14564270217)) (node (lf 16040943823) (lf 990885382684377130) (lf 16040943823) (lf 16040943823)) (lf 3277173))) (node (node (node (lf 4630618117) (lf 927841589735833654) (lf 4630618117) (lf 4630618117)) (node (lf 11289920815357227335731) (lf 1117010363385823272) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 46734814781461) (lf 7969822176946659196936) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 8707836088069808390212) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 7527109330774125920272) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 864793388674187322) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 107756703416332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018049)) (node (node (lf 12550627467) (lf 918839882200645656) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 105014769303564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 9002956945263654748180) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 434181) (lf 9298077833243826683932) (lf 434181) (lf 434181)) (node (lf 1053962173398212746) (lf 122610311200828) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577880275) (lf 972875381952970802) (lf 16577880275) (lf 16577880275)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 1135017068199903304) (lf 11208417415) (lf 11208417415)) (node (lf 33538661834773) (lf 1135002771931168814) (lf 33538661834773) (lf 33538661834773)) (node (lf 1540295949653041174) (lf 8117513223126915891208) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 68727329235005) (lf 1062964968028962898) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 8043699229632225706000) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 9150512907644345892928) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 972888576092618764) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 87971467575444) (lf 1117004865827602456) (lf 87971467575444) (lf 87971467575444)) (node (lf 125907571875973) (lf 134155384815628) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757367775272) (lf 828753597881057318) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342675)) (node (node (lf 7046766631) (lf 900818886352863272) (lf 7046766631) (lf 7046766631)) (node (lf 6241755149) (lf 1062972121162809418) (lf 6241755149) (lf 6241755149)) (node (lf 136905641320629) (lf 7748515317645549535288) (lf 136905641320629) (lf 136905641320629)) (lf 1116982327450206224))) (node (node (node (lf 109960357789828) (lf 7084252365015470014480) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 7896071253637961613364) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 972858889278226444) (lf 5973385289) (lf 5973385289)) (lf 1153060609204256988)) (node (node (lf 98966516703364) (lf 98959536488472) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126004372998078618) (lf 9150512914241415659596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585337443753328672) (lf 134148204068876) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3490079)) (node (node (lf 1564833) (lf 1116978477548240924) (lf 1564833) (lf 1564833)) (node (lf 117661570236550) (lf 1004410480183771174) (lf 117661570236550) (lf 117661570236550)) (node (lf 1941613) (lf 9002956955159259398182) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 8633913991695749628042) (lf 900822184887795752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 909801896485683208) (lf 13893197967) (lf 13893197967)) (node (lf 16712130791) (lf 1062950674377801784) (lf 16712130791) (lf 16712130791)) (lf 864780749122306076)))) (node (node (node (node (lf 1335431) (lf 837765199141748782) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 927853678659469352) (lf 16040452263) (lf 16040452263)) (node (lf 119861130453138) (lf 6789167505832317108232) (lf 119861130453138) (lf 119861130453138)) (node (lf 141303956283609) (lf 129749620686908) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731956871) (lf 7527055287578597376016) (lf 9731956871) (lf 9731956871)) (node (lf 135801968320663) (lf 9298276004821570879540) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 1062942977795899404) (lf 121510733439179) (lf 121510733439179)) (lf 1958079)) (node (node (lf 84628054252200188107210760) (lf 1116991671687872536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810909) (lf 1004384089891045384) (lf 68723570810909) (lf 68723570810909)) (node (lf 860261) (lf 81370840268820) (lf 860261) (lf 860261)) (lf 3522871)) (node (node (lf 4362346513) (lf 864776895999770652) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 105015708975160) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 7969876238833885413418) (lf 16040714415) (lf 16040714415)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 900822190994817082) (lf 10000343173) (lf 10000343173)) (node (lf 133602945179827) (lf 1135043453861691432) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076821) (lf 882780298319200264) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599003) (lf 9003002007648207601732) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 7600923328666862616592) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 918836584202731578) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869909) (lf 120952453562380) (lf 6241869909) (lf 6241869909)) (lf 3260675)) (node (node (lf 1286173) (lf 1116998268757737496) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 122607894986764) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 8707854076080038838292) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 30239724216359) (lf 1116978477548601372) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315497035) (lf 1004413780731969604) (lf 7315497035) (lf 7315497035)) (node (lf 16309182643) (lf 7969876243231931924530) (lf 16309182643) (lf 16309182643)) (lf 734172510832263184))) (node (node (node (lf 40133852209159) (lf 1117005968225271886) (lf 40133852209159) (lf 40133852209159)) (node (lf 64324987412501) (lf 819754093865517108) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384919) (lf 972852293282758664) (lf 14564384919) (lf 14564384919)) (node (lf 114852675792886373586534460) (lf 8707854113463434182744) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190542357) (lf 9150512881256066826256) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475188) (lf 1135012667535818816) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053766813) (lf 1098989367538040844) (lf 139103053766813) (lf 139103053766813)) (lf 3277077)) (node (node (lf 120956816408724) (lf 117653516222488) (lf 120956816408724) (lf 120956816408724)) (node (lf 1026932878649892996) (lf 122605479100436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8255266891) (lf 972868784883204134) (lf 8255266891) (lf 8255266891)) (lf 3424599)) (node (node (lf 3825541129) (lf 963869282075574312) (lf 3825541129) (lf 3825541129)) (node (lf 59928551661581) (lf 1099000918718709842) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641205941) (lf 8707746009480191049784) (lf 136905641205941) (lf 136905641205941)) (lf 95668450738200))) (node (node (node (lf 11476787339) (lf 8043483056850111528976) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751380) (lf 900818887158333492) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901705) (lf 765703198936973324) (lf 8120901705) (lf 8120901705)) (lf 1007727)) (node (node (lf 3691175955) (lf 112155286634520) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 1117004865827668044) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 7748380189865518874644) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 1564827) (lf 6862999529118679597084) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 1004423674323501094) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 990883184466690086) (lf 16980484331) (lf 16980484331)) (lf 3309923)) (node (node (lf 4093992973) (lf 1116994970222805032) (lf 4093992973) (lf 4093992973)) (node (lf 647241) (lf 74773770108936) (lf 647241) (lf 647241)) (node (lf 16577880247) (lf 972885277557686332) (lf 16577880247) (lf 16577880247)) (lf 981874339434151964))))) (node (node (node (node (node (lf 155653) (lf 102265520603176) (lf 155653) (lf 155653)) (node (lf 892941) (lf 105558753935400) (lf 892941) (lf 892941)) (node (lf 1513252360850833424) (lf 7231790284410349322248) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2039929) (lf 990902974870536252) (lf 2039929) (lf 2039929))) (node (node (lf 909820593553129611) (lf 819734300642836496) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93696104730989123407855638) (lf 9150503893848021368884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376776) (lf 972868784883023884) (lf 14564376776) (lf 14564376776)) (lf 2105583)) (node (node (lf 12282159239) (lf 136347495235608) (lf 12282159239) (lf 12282159239)) (node (lf 4094124061) (lf 963883575726997582) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 8707628896098669903892) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 1564815) (lf 9297969746852769595420) (lf 1564815) (lf 1564815)) (node (lf 57729259970569) (lf 122606955495466) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 7969822195638356869162) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342697))) (node (node (node (lf 1089541) (lf 819754099167117364) (lf 1089541) (lf 1089541)) (node (lf 1433745) (lf 113255335444520) (lf 1433745) (lf 1433745)) (node (lf 48933972369477) (lf 765686710423339016) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284664) (lf 8707773037675025088580) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706439) (lf 7527082309176361648144) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 7527172402059630149686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 882806686598234124) (lf 138003542139035) (lf 138003542139035)) (lf 1056889)) (node (node (lf 6107389979) (lf 963870381587218456) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1004418174752014344) (lf 516143) (lf 516143)) (node (lf 958565) (lf 8117450179329202356244) (lf 958565) (lf 958565)) (lf 3506491)) (node (node (lf 105563922071696) (lf 8043681221830785957916) (lf 105563922071696) (lf 105563922071696)) (node (lf 113813212455051) (lf 1004421476508172344) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 8707836073776157229098) (lf 7852679251) (lf 7852679251)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 981886984287633466) (lf 2617319431) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 7527172397661583638574) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995510293) (lf 1062924286098374664) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 8707854105766852788298) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 7600959357463881646096) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 9150485886046581620800) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605901) (lf 945863679390810124) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 51131384569869) (lf 981894675969933336) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 122609640030220) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 765703200144965670) (lf 66527500754985) (lf 66527500754985)) (lf 3260747)) (node (node (lf 127005875364007) (lf 900815587817930792) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 1062957277017636932) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528305913909) (lf 882806686598266936) (lf 66528305913909) (lf 66528305913909)) (lf 837759150552727568))) (node (node (node (lf 40134926082057) (lf 918813493921251344) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094074901) (lf 837768492375031860) (lf 4094074901) (lf 4094074901)) (node (lf 5973401685) (lf 1062924286098735112) (lf 5973401685) (lf 5973401685)) (lf 141304224653533)) (node (node (lf 99516339626131) (lf 9298140877041540218896) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665770) (lf 9298086864632337252424) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135028616763637916) (lf 990910671452045324) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3490073)) (node (node (lf 221199) (lf 810733698323644444) (lf 221199) (lf 221199)) (node (lf 13893181575) (lf 1004423673115541524) (lf 13893181575) (lf 13893181575)) (node (lf 15906726059) (lf 7453367402570055188518) (lf 15906726059) (lf 15906726059)) (lf 3490139)) (node (node (lf 3959808043) (lf 900819985864507432) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629957) (lf 666607512983797768) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117027414004498612) (lf 9002956965054864048184) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 113260637044760)))) (node (node (node (node (lf 9518817189505810874372) (lf 113260637044776) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 11142112669538808283150) (lf 918844280247222312) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222141603906) (lf 6272640657369000624136) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 990910671452045372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5167521805) (lf 918813493921382416) (lf 5167521805) (lf 5167521805)) (node (lf 135802102669491) (lf 963869282075836468) (lf 135802102669491) (lf 135802102669491)) (node (lf 16644776136) (lf 93462515236876) (lf 16644776136) (lf 16644776136)) (lf 2056431)) (node (node (lf 31337759285257) (lf 819754091852234776) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977629) (lf 1135024762163740756) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 828743699323617300) (lf 1990891) (lf 1990891)) (lf 3506479)) (node (node (lf 2214830105) (lf 7379535384781250838556) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745161) (lf 105014769811498) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958119) (lf 9002839863767970807850) (lf 1958119) (lf 1958119)) (lf 3178869))) (node (node (node (lf 4630585349) (lf 1116991674574110772) (lf 4630585349) (lf 4630585349)) (node (lf 32439284441139) (lf 119852807913512) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 9002812823478508863496) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410180837560) (lf 9002956971651933814852) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1140973577) (lf 7527091316375616405520) (lf 1140973577) (lf 1140973577)) (node (lf 31339772813337) (lf 7379562422871689527354) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407790235) (lf 101162049536012) (lf 138003407790235) (lf 138003407790235)) (lf 2105597)) (node (node (lf 14698127515) (lf 102260219002904) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 1099000913752653832) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 8117513229723985657876) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 434217) (lf 7896125283639350624284) (lf 434217) (lf 434217)) (node (lf 981897982156300426) (lf 122609640030268) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846332147) (lf 828760191998033970) (lf 16846332147) (lf 16846332147)) (lf 3359103))) (node (node (node (lf 1122439) (lf 981890282822516800) (lf 1122439) (lf 1122439)) (node (lf 31339638579221) (lf 927837186387722286) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8117450172732132589576) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 990907373722501202) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161207443) (lf 7600977371862391160848) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 9150503900445091135552) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 1062957271447273484) (lf 6241820701) (lf 6241820701)) (lf 3326221)) (node (node (lf 85837127663781805736230924) (lf 112155823800344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115943859833552900) (lf 14966128652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004648) (lf 828753594928267302) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195219)) (node (node (lf 1035927981061849222) (lf 819754091852234792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315497029) (lf 1004421477716131914) (lf 7315497029) (lf 7315497029)) (node (lf 112434676543674628493180980) (lf 1062950674377441336) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 927831143100301328))) (node (node (node (lf 110510650499205) (lf 702640709391581200) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716973740181) (lf 7527136372163099492404) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 81367887151116) (lf 5973401625) (lf 5973401625)) (lf 1153060609606975708)) (node (node (lf 98966516703378) (lf 918820090991050776) (lf 98966516703378) (lf 98966516703378)) (node (lf 138001260109979) (lf 9150548940839411433544) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 120953259130892) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 1319067) (lf 918820090991149084) (lf 1319067) (lf 1319067)) (node (lf 15503909071) (lf 1004403883113906214) (lf 15503909071) (lf 15503909071)) (node (lf 16846250155) (lf 9002893904764476096550) (lf 16846250155) (lf 16846250155)) (lf 3440993)) (node (node (lf 1053944579064422562) (lf 1116992771199516712) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129757137707204) (lf 828737101985054728) (lf 129757137707204) (lf 129757137707204)) (node (lf 8121147447) (lf 990893080071340088) (lf 8121147447) (lf 8121147447)) (lf 783715955829489692)))) (node (node (node (node (lf 1335429) (lf 138549404860456) (lf 1335429) (lf 1335429)) (node (lf 11745452175) (lf 981894675969933352) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 8117315064743311228936) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 120953259130940) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3154255887) (lf 981863889644093456) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 9150548929844295155764) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388745191374922) (lf 972870983906312204) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2023647)) (node (node (lf 84626873552489231146975240) (lf 927840484519739416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 122605479125012) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 945837291111677972) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 2214797329) (lf 7379562406379015110684) (lf 2214797329) (lf 2214797329)) (node (lf 119310502109321) (lf 1004421476105519154) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 93465468174378) (lf 16040943791) (lf 16040943791)) (lf 3309941))) (node (node (node (lf 172037) (lf 981884785264377910) (lf 172037) (lf 172037)) (node (lf 11289920813158069854226) (lf 1135024762163740712) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327135158293) (lf 8117396129536604045320) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 9002983993249698086980) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956873) (lf 9297996761853464100880) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023607) (lf 9150449853951027707962) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 111055640952844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105537)) (node (node (lf 14698111115) (lf 927847081589604376) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 122606955347980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 8117540251321749930004) (lf 7986815079) (lf 7986815079)) (lf 3178821)) (node (node (lf 827445) (lf 7896134290838605381660) (lf 827445) (lf 827445)) (node (lf 1679437) (lf 14966128700) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 990889780730888242) (lf 16577880243) (lf 16577880243)) (lf 3539327))) (node (node (node (lf 1237127) (lf 927853684363739212) (lf 1237127) (lf 1237127)) (node (lf 64325524299827) (lf 7084369478396991160372) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564384979) (lf 8707809033486695284744) (lf 14564384979) (lf 14564384979)) (node (lf 114852675792889672658419772) (lf 1098993765584797778) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 9150503874056812068880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9298086860234290741312) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 990902974870536204) (lf 68725718556701) (lf 68725718556701)) (lf 3457297)) (node (node (lf 990879889489084564) (lf 1135019264605519896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311429) (lf 1004393986301149204) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757233557544) (lf 8707691956389057855526) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391829)) (node (node (lf 31338833174537) (lf 918833285130780712) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315496973) (lf 1099000918181838922) (lf 7315496973) (lf 7315496973)) (node (lf 139104664576181) (lf 7969876246530466807864) (lf 139104664576181) (lf 139104664576181)) (lf 1134996725959720976))) (node (node (node (lf 109960827576454) (lf 7379400270195359711248) (lf 109960827576454) (lf 109960827576454)) (node (lf 101167217918100) (lf 9150449850652492824628) (lf 101167217918100) (lf 101167217918100)) (node (lf 8120901717) (lf 81370839941132) (lf 8120901717) (lf 8120901717)) (lf 1056887)) (node (node (lf 1237015) (lf 100059182333976) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 9298086866831360507980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 1099008059235991564) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 1826977) (lf 1134992876326158364) (lf 1826977) (lf 1826977)) (node (lf 126457663258758) (lf 1004413778718703654) (lf 126457663258758) (lf 126457663258758)) (node (lf 8389501035) (lf 8117540261217354580006) (lf 8389501035) (lf 8389501035)) (lf 3539297)) (node (node (lf 499755) (lf 918836583665713192) (lf 499755) (lf 499755)) (node (lf 1071978770998050958) (lf 945830694041518088) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 1098979471933636664) (lf 16712130775) (lf 16712130775)) (lf 900809546141335580)))) (node (node (node (node (lf 1204363) (lf 864786796906020910) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 112155823800360) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055269986450) (lf 765686707470549000) (lf 133055269986450) (lf 133055269986450)) (node (lf 141303956283577) (lf 134148204068924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892722831) (lf 7600842263873569800208) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 837769591886659638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 1098971775351734284) (lf 138003542139091) (lf 138003542139091)) (lf 9445859000902036996286)) (node (node (lf 84628054252200188107194376) (lf 864791188308672536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 1004393985495842824) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 1062930883168141332) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 270353) (lf 8043645193033766928412) (lf 270353) (lf 270353)) (node (lf 99739700883462732043010058) (lf 122607895019576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958125) (lf 882798992432857130) (lf 1958125) (lf 1958125)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 918836589504331834) (lf 13221568645) (lf 13221568645)) (node (lf 133603213615283) (lf 7527082325669036064814) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610181) (lf 945830694041911304) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980598971) (lf 1062957271447568452) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 864770298930003984) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 9298077849736501100602) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869901) (lf 6979813388) (lf 6241869901) (lf 6241869901)) (lf 3285391)) (node (node (lf 51129505521677) (lf 1135012667535654936) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027620231119008) (lf 12818284556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2023655) (lf 9003001981259928535060) (lf 2023655) (lf 2023655)) (lf 3342661)) (node (node (lf 30239321546759) (lf 1134992876326518812) (lf 30239321546759) (lf 30239321546759)) (node (lf 5167996941) (lf 1004418178778546244) (lf 5167996941) (lf 5167996941)) (node (lf 9224480056519836713138) (lf 9002893911361545863218) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89619861667856))) (node (node (node (lf 13745036271621) (lf 702640708586242064) (lf 13745036271621) (lf 13745036271621)) (node (lf 4094107701) (lf 7896026217641687826484) (lf 4094107701) (lf 4094107701)) (node (lf 16577650899) (lf 8707836055084459556872) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245805) (lf 9003002018643323879512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801155093) (lf 963849490866536464) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261814) (lf 9298276011418640646208) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053652125) (lf 972892974139195404) (lf 139103053652125) (lf 139103053652125)) (lf 3293461)) (node (node (lf 120957017759892) (lf 119852807913496) (lf 120957017759892) (lf 120957017759892)) (node (lf 125357748953220) (lf 1004410478975811604) (lf 125357748953220) (lf 125357748953220)) (node (lf 7181262891) (lf 990883183661121574) (lf 7181262891) (lf 7181262891)) (lf 3490135)) (node (node (lf 7046897705) (lf 981883680853491752) (lf 7046897705) (lf 7046897705)) (node (lf 59929625468941) (lf 1004423677678944344) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104664461493) (lf 9002893914660080746552) (lf 139104664461493) (lf 139104664461493)) (lf 98966985670680))) (node (node (node (lf 13624270987) (lf 9150287701274697891856) (lf 13624270987) (lf 13624270987)) (node (lf 134152768102548) (lf 7896107282434980642868) (lf 134152768102548) (lf 134152768102548)) (node (lf 5973286937) (lf 828753594659684364) (lf 5973286937) (lf 5973286937)) (lf 974959)) (node (node (lf 5838659603) (lf 113254932480024) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 1135019264605585484) (lf 68723839311931) (lf 68723839311931)) (node (lf 13060808272824844976194) (lf 747678908983590932) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3326245)) (node (node (lf 1826971) (lf 7084360458003596869660) (lf 1826971) (lf 1826971)) (node (lf 5973286981) (lf 1062954526560845862) (lf 5973286981) (lf 5973286981)) (node (lf 15906726093) (lf 1062940778773151782) (lf 15906726093) (lf 15906726093)) (lf 3178857)) (node (node (lf 7315365931) (lf 1135009369000722472) (lf 7315365931) (lf 7315365931)) (node (lf 647185) (lf 1062924286097981448) (lf 647185) (lf 647185)) (node (lf 16577781975) (lf 990899676335603772) (lf 16577781975) (lf 16577781975)) (lf 1134996726765027356))))) (node (node (node (node (node (lf 548869) (lf 105564055535656) (lf 548869) (lf 548869)) (node (lf 7315365901) (lf 963875879145439272) (lf 7315365901) (lf 7315365901)) (node (lf 1728595) (lf 7748299118475156291592) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 972892974139195452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 42333143932939) (lf 837748699420753936) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730989123407757334) (lf 9298077846437966217268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644776150) (lf 91266444738572) (lf 16644776150) (lf 16644776150)) (lf 2105567)) (node (node (lf 14429642887) (lf 138546786926616) (lf 14429642887) (lf 14429642887)) (node (lf 8389107771) (lf 981897974504915022) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 6789203541226405904404) (lf 1925351) (lf 1925351)) (lf 3408175)) (node (node (lf 1826959) (lf 7527091322972686172188) (lf 1826959) (lf 1826959)) (node (lf 7047159881) (lf 882810541734133802) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 8117396148228301717546) (lf 1957999) (lf 1957999)) (lf 3244397))) (node (node (node (lf 872488965) (lf 837768497676632116) (lf 872488965) (lf 872488965)) (node (lf 1581201) (lf 1117005965339246632) (lf 1581201) (lf 1581201)) (node (lf 64327403610195) (lf 8707628889501600137224) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854497302812229816) (lf 7969939303522319876164) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13892968591) (lf 7600869285471334072336) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 7600977392753112088630) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 909828284765110284) (lf 138003407855819) (lf 138003407855819)) (lf 8658034753)) (node (node (lf 10537361555) (lf 1116992771199516696) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 1004421473286946824) (lf 1581247) (lf 1581247)) (node (lf 827461) (lf 882786897804951572) (lf 827461) (lf 827461)) (lf 3350935)) (node (node (lf 1368227) (lf 9298059818845317169180) (lf 1368227) (lf 1368227)) (node (lf 129207314784459) (lf 105015709335608) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679219) (lf 8707854088174666743850) (lf 7852679219) (lf 7852679219)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 1116994973108994106) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 900815588623450158) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 1098953083654209544) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 1062960569982451786) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 900799095949033488) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 9298059838636526469184) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 972885277557686284) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 1117002666804314136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943860034904130) (lf 118760074313740) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273269289) (lf 765703203097755686) (lf 57731273269289) (lf 57731273269289)) (lf 3293515)) (node (node (lf 819750800901554310) (lf 918829986595848232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688525) (lf 1062972120760156228) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727329169461) (lf 972878680487854136) (lf 68727329169461) (lf 68727329169461)) (lf 864780748316999696))) (node (node (node (lf 79791760605864921497911300) (lf 79170474541072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7852236853) (lf 9150422829054728552500) (lf 7852236853) (lf 7852236853)) (node (lf 48934106603545) (lf 9003074032256896827400) (lf 48934106603545) (lf 48934106603545)) (lf 139104664527069)) (node (node (lf 99516339626117) (lf 85764591550488) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 963880277192114248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297830044) (lf 118754235842572) (lf 138553297830044) (lf 138553297830044)) (lf 3522841)) (node (node (lf 188431) (lf 837755296490520604) (lf 188431) (lf 188431)) (node (lf 15503909065) (lf 1099000914557960212) (lf 15503909065) (lf 15503909065)) (node (lf 16040943819) (lf 7748515307749944885286) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 3959775243) (lf 918834384642424872) (lf 3959775243) (lf 3959775243)) (node (lf 120960038027460) (lf 747672307484426248) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135041812513980596) (lf 972878681561825336) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 10939432984)))) (node (node (node (node (lf 1106053) (lf 10939433000) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 927851479636181032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 6789149491433807593480) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305946681) (lf 118754235842620) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5167620109) (lf 927820693310341136) (lf 5167620109) (lf 5167620109)) (node (lf 101717107859607) (lf 981883680853753908) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 882798990016725004) (lf 1794139) (lf 1794139)) (lf 2056415)) (node (node (lf 48929945329673) (lf 864790088797028376) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311925) (lf 1117012562409111636) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 7969822183543728963604) (lf 1925283) (lf 1925283)) (lf 3522863)) (node (node (lf 2214830097) (lf 7527109337371195686940) (lf 2214830097) (lf 2214830097)) (node (lf 14564270277) (lf 1004403883919212594) (lf 14564270277) (lf 14564270277)) (node (lf 1958095) (lf 882798990016872490) (lf 1958095) (lf 1958095)) (lf 3195253))) (node (node (node (lf 1409392645) (lf 1135006073083625524) (lf 1409392645) (lf 1409392645)) (node (lf 32439284424723) (lf 136347495596072) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995624981) (lf 828737102253850632) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 8117540277710028996676) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 819734302656217104) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136309) (lf 7527136375461634375738) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 1062950674377408524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050817)) (node (node (lf 12550627475) (lf 1135009369000722456) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 122605478772748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134156258156740) (lf 945837292588253204) (lf 134156258156740) (lf 134156258156740)) (lf 3506497)) (node (node (lf 335877) (lf 8043699236229295472668) (lf 335877) (lf 335877)) (node (lf 1053955576194228362) (lf 118760074313788) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16443662547) (lf 9002839868166017318962) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 1135012670153392192) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 963865983540953134) (lf 64325255864371) (lf 64325255864371)) (node (lf 1540295949653041234) (lf 882780300735184904) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 70926889558109) (lf 8707854110164899299410) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013756563) (lf 918813494458548240) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 9298077853035035983936) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 1098986069003108364) (lf 8389369933) (lf 8389369933)) (lf 3375377)) (node (node (lf 121506572230805) (lf 963882476215304216) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840344261) (lf 129755190755340) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282128667113555558440) (lf 7969822193439333613606) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227987)) (node (node (lf 3825541159) (lf 837768490630152232) (lf 3825541159) (lf 3825541159)) (node (lf 5167947789) (lf 990902981514461258) (lf 5167947789) (lf 5167947789)) (node (lf 112434676557187076642734132) (lf 1098979471933276216) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 89619862028304))) (node (node (node (lf 79174032212100) (lf 6641530507245635469328) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025331) (lf 7600923348458071916596) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106505241) (lf 882786895388639244) (lf 48934106505241) (lf 48934106505241)) (lf 1153060609606910172)) (node (node (lf 98966046916740) (lf 85767544340504) (lf 98966046916740) (lf 98966046916740)) (node (lf 855786745484361882) (lf 927853679062138956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761945) (lf 1062970465587003404) (lf 761945) (lf 761945)) (lf 3522845)) (node (node (lf 1319063) (lf 927827290380107804) (lf 1319063) (lf 1319063)) (node (lf 15503908999) (lf 105014501015590) (lf 15503908999) (lf 15503908999)) (node (lf 15772246187) (lf 945847188192903206) (lf 15772246187) (lf 15772246187)) (lf 3473761)) (node (node (lf 1053937981793255562) (lf 1135007169977434152) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 74770817318920) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 8707854095871248138296) (lf 7986667575) (lf 7986667575)) (lf 819744752848519196)))) (node (node (node (node (lf 1138823) (lf 810743601377476654) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 1117002666804314152) (lf 16040452267) (lf 16040452267)) (node (lf 133605092909203) (lf 747672311913824264) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 1062970465587003452) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 1116971880478474256) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 9150566944242804670516) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191374874) (lf 990885382684229644) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2023615)) (node (node (lf 84628054252200188107210772) (lf 98961684070424) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 122608700391487) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 972858889278554132) (lf 7852597349) (lf 7852597349)) (lf 3473719)) (node (node (lf 4362346521) (lf 7527136358968959959068) (lf 4362346521) (lf 4362346521)) (node (lf 118760746287240) (lf 1062972119552196658) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911055) (lf 1062942977796046890) (lf 16040911055) (lf 16040911055)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1135007172595253302) (lf 4630683653) (lf 4630683653)) (node (lf 102816619602099) (lf 1117012562409111592) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076869) (lf 828737105206640648) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599027) (lf 990899677141106756) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 7379562399781945344016) (lf 10805715081) (lf 10805715081)) (node (lf 31339772715033) (lf 9298023806540972556346) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 115454224334860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 14698373275) (lf 105558753935384) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 122607492284428) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 9002983966861419020308) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 1315106070263562244) (lf 9298086840443081441308) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 5167996997) (lf 129757338239036) (lf 5167996997) (lf 5167996997)) (node (lf 16846315731) (lf 97863514685490) (lf 16846315731) (lf 16846315731)) (lf 95668450910254))) (node (node (node (lf 1368199) (lf 112161125466188) (lf 1368199) (lf 1368199)) (node (lf 3557187605) (lf 7379517383576880857140) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415315) (lf 9002956938666584981512) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658288700) (lf 9003074072938827055186) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 9298077826646756917264) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 963875879145603136) (lf 136902151184565) (lf 136902151184565)) (node (lf 139103053766861) (lf 111057654333452) (lf 139103053766861) (lf 139103053766861)) (lf 3490065)) (node (node (lf 990879889489084564) (lf 113255335444504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125358017413317) (lf 1004400583371014164) (lf 125358017413317) (lf 125358017413317)) (node (lf 7315742795) (lf 882796790993616934) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 57728185999399) (lf 927840484519739432) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468997) (lf 1004421478253002834) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028069) (lf 8117450199120411656248) (lf 139104933028069) (lf 139104933028069)) (lf 89620666875928))) (node (node (node (lf 109960827576452) (lf 7526974222785304559632) (lf 109960827576452) (lf 109960827576452)) (node (lf 134152768102578) (lf 9298023803242437673012) (lf 134152768102578) (lf 134152768102578)) (node (lf 5973385241) (lf 1062930883167813644) (lf 5973385241) (lf 5973385241)) (lf 1056879)) (node (node (lf 3691192343) (lf 105557411561496) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 963882476215369804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 747678906030800916) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 1269911) (lf 7527055294175667142684) (lf 1269911) (lf 1269911)) (node (lf 126458200129670) (lf 1004418176765280294) (lf 126458200129670) (lf 126458200129670)) (node (lf 8389501005) (lf 972868785957175334) (lf 8389501005) (lf 8389501005)) (lf 3162467)) (node (node (lf 352269) (lf 102260219002920) (lf 352269) (lf 352269)) (node (lf 647245) (lf 972852292208394248) (lf 647245) (lf 647245)) (node (lf 16712130743) (lf 909834881834975292) (lf 16712130743) (lf 16712130743)) (lf 918823944650850332)))) (node (node (node (node (lf 1335435) (lf 95668451049518) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 981896874993221672) (lf 131403384971407) (lf 131403384971407)) (node (lf 133055538421906) (lf 7231889363602151653384) (lf 133055538421906) (lf 133055538421906)) (node (lf 136905641107641) (lf 1099008059235991612) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745222795) (lf 783705505637187600) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 97860561813516) (lf 121510733439131) (lf 121510733439131)) (lf 8658067577)) (node (node (lf 1269787) (lf 900819985864507416) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 122604673794056) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1098959680723976212) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 532513) (lf 9150449837458353291292) (lf 532513) (lf 532513)) (node (lf 99740291179273090748661770) (lf 882810542673657912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105581) (lf 8707746001783609655338) (lf 2105581) (lf 2105581)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 927843788759089210) (lf 13221666949) (lf 13221666949)) (node (lf 6863008549520194945170) (lf 810743596075876398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 972852292208787464) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315739) (lf 1098986069003403332) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 9150449830861283524624) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542169) (lf 9298276008120105762874) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369947) (lf 129749620326412) (lf 8389369947) (lf 8389369947)) (lf 3293443)) (node (node (lf 33537050976269) (lf 918844280247222296) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 14965768204) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1062930883168501780) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 56628540153895) (lf 9298140883638609985564) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688581) (lf 1004421477313478724) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 9002956961756329164850) (lf 2007157) (lf 2007157)) (lf 783715955024183312))) (node (node (node (lf 22541666230281) (lf 79167521751056) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639445) (lf 7084387492795500675124) (lf 3825639445) (lf 3825639445)) (node (lf 16577650839) (lf 990866691792273416) (lf 16577650839) (lf 16577650839)) (node (lf 139105067245789) (lf 1062968266563846232) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46732801187861) (lf 981863889644453904) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261812) (lf 7600977402648716738632) (lf 136352328261812) (lf 136352328261812)) (node (lf 138553297944780) (lf 115455700910092) (lf 138553297944780) (lf 138553297944780)) (lf 3326229)) (node (node (lf 270363) (lf 136347495596056) (lf 270363) (lf 270363)) (node (lf 125358017388676) (lf 1004413777510744084) (lf 125358017388676) (lf 125358017388676)) (node (lf 16040960235) (lf 91266444918822) (lf 16040960235) (lf 16040960235)) (lf 3539287)) (node (node (lf 7046766601) (lf 1116991671687872552) (lf 7046766601) (lf 7046766601)) (node (lf 121509793849541) (lf 122610042863704) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135043461982863588) (lf 8707773031077955321912) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 100066497314840))) (node (node (node (lf 11476885643) (lf 9297861653864642740240) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 91263491948556) (lf 8120901657) (lf 8120901657)) (lf 14093889000144529899582)) (node (node (lf 5838921751) (lf 5637472280) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 9150548943038434689100) (lf 4094124085) (lf 4094124085)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 1237135) (lf 7527082315773431414812) (lf 1237135) (lf 1237135)) (node (lf 7047028805) (lf 1099000915765919782) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 801734196187250730) (lf 16980484325) (lf 16980484325)) (lf 3211625)) (node (node (lf 7315218445) (lf 900825483422728232) (lf 7315218445) (lf 7315218445)) (node (lf 630857) (lf 1098953083653816328) (lf 630857) (lf 630857)) (node (lf 16577781943) (lf 107759119401020) (lf 16577781943) (lf 16577781943)) (lf 95668450738216))))))
set_option maxRecDepth 524288 in
private def p26703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4a3c4c7890f251d263d087488de71e7c37946b78f3e1ada3a5c79f0e9519fe3da867e8ef71ecc33f47798f6219fa3bbc7ad0cfd13f63bc84fc8de71ddc27e46f18ef613f20b5c6f302d51afe378816a801b1afc00646bb8d76003235bc6b700193cde01f835e85cf0c84173439d86820e721d0c341074110461a184109e5706a47954f25833e3c9278cc3291e313bb61938eec9e0706a47814eef86523bba75fc5411d7d3cd63548ea89d9316ec7644e9383563a4a742c4db1d090886196822083d706a40f541ef835207ba0f6c1a903d912be27484ae8bd306ac2f4429f86560a7a151c32b05450a9619582a485ef0ca417b42f186520bc2177c32905dd07360d381cc8393069c0e441f1835207c211fc1ab047d090e0d58242838f069c0e3446189d6118214ec32b05390a8619582a0848f06ac123424183560902122c1ab048907ce0d481f2867b0c9c19e4e818b1e3a0225bc4e9096d12ce27484b2896313a425844b589d212d26c2c1a91b091e76275879c82bb06ac0ae4e9986563a62799c03f0e8d3cc608b8f2f8eda1b8e3cd86e2839715040e54f2d88da2a523aec7730eb91c563cd87149acf04ac0a947958b960d2c39d879499ff359c67f4f2b842a01ec0f74f298a561ae2793c57b0afe144a31bc0570a820de2051c1ab0c7a18dc123409f8146027c011434b867e0d2a792c6a909e53bae78a85a09a5734ac2138441087a3482695cd2b086a10c46914d2b9a5611247134a9f953e3bac47c82b313c93bae1648eea9e4718ec26d866c953f24c454f82b713fd359e7918cfb0892359a791c435086233e2790c3111e3f13347824f1d886a38a278dc449086a38aa377c7330ddd3c160cf8f04892f049431a8409092d3c6631e82f09e2f00f41ae4f158b1a162c2894f13824e008a788c76d0f331e6c3cc4f0f832613342794f0d9e1a3c3c47b82b511e93c3e16682bb13c53c3616782b905962472785c03b00dd3c2610981ec9dff34a471a84291c5935ce69e8e3b08663942629c33f006e0384629834a9adb16ec7844aa395463bfa67fccff1ae610cc6b64f0981a61072783ccb718da10cc6594f058d5213cc7568e7c9e0715bc28942f386520bca780c3df06bd2a8e55182c9056627b2551ca09056e2a8a77fc927120a0ac449d4efd8192107a77dc03b01d63be600c806e9def13ac2434ef589d213ac20c4ef38a7e14ec34e4ef181921072777c63d05e53a9e3568ea69ddb1abc19e4eeb923e0ac44984ee98f061b1e3b386c69ce31a5c34a8e709dcf00ec0394ee5812a084217ac32905e93b8e194863d05e93b8609581589b0b15bc04181f08b3314642a845958b32165428943c59186022c4d14113878a044c0878c6a878b32a40868c72878336141e28cc9078233ba1e2cd85078a0efc6664edf870a14641a543c5878a361666c8cd507ae330a680c3d3079e0ef47104c1b983634040878d849dbb1a2c340862a98c70f1c1e18e388e771d9c39d46dd8ece1b72629c73d0dbf1c9c36f4c4d98a6318c2188c4c9db7141c28486489db3140428186489d0715047414ed788ea13ca76ac6af0cdd0cd6350831f033e0c4c19a43338d460cca769ceb50d561a72768c4ed09d60de2767c10f08820382766c22100fa029c1d747118f3e1c42765c09d01713b260698420850b0c8c1424ec78d8a1cda762c46508da2532754c31f1d513b0e01683489d83014405383788397069c02b821b03953afe1448e829d7b119423689609d7704b409483ac9d731ca4382c7af0e0905ce0b9818501713ade3b586eb8f4e1baa75ac6391d6718dc2894eb1834e072a741c1a71d053abe31d84db0cdd0fd627680a707e93ab639787718ee61dc2755c32305623aa60cf83368c8b0ca43228ea78b161a72752c4e90652191c34e4ea3807e0d6a0aec5bb01a6090a0adc15b02da0572750c2c9056e2a8274fc51b036d3a7603386f70d8b1e84362462d8c7a1a72314c62d0d0618a274dc7570f5e1b8274bcd8503ee32a23cbcca90402371a3c3c7970f0d37a674b8de88d7b1af43c985cc9d33180408482a08e7f1cfc3cf87349d2f08146544e9580220d72749c5b90c8e0912748c435017e038a3cec6010212118236dc0e30df203ce3c486da81db1b943b9879c80ef03cc00980ec80eb01dc0078074800f0eec0034e798dfe03a23a8c56f01060eba37fc0c501860622339c7510dfd0fd62cd83f48ce319c43408672873f06ac1388e78800f001c001839e9d1f13b41fa477f8f3e1cfa000c0010a6e07023a8c79f0ef903c600e80f08e9f1af43a846b987ca0d7a2abc6b90efd0e7e2ab839e8e871d0c3cb874e8e8f14b41af46c18d821d1a746c79f0dfd3a2e29b85509d131dbc36ac78b0da9041e081810700453a1e082810100453a1631d812d09653a0e02b81cc9d0313a41d183f482d305a40b2863305ce196473fc71d0f5e1e8a73ec31f066917a613680c7048502ce04580b28bc717a428185e29cf711dc23a846512c52ace17f8ab29cf3031c2d882429cef05bc0bb815895ff254c2368afe9ceb04a409683b09ce71a243438e71829e05440c44e6f82e205e40ac4e6d84ce37c2734c44308563792733ce691cda399a64fcc9f04b23302736c261049636e2734c25d1cd139ae344868102560bca733ce671cd3099c1288dae9ccf36b412c8dce9ccb00ac01a803117c9) (q (ReplayFast.packedGroup 6 0x3aa7d4c4cf09a213244de48db88020fdc46d44c58d4618c42628f649f4f0ca409581889f4b04ac17a4fa3899611dc7824fa181fe17bc7af872c9f2f07bc2c98f969f3f0be40f28f4e9dbf092453f8e668c6b067c0f282f90c6a049476f82e70e3e1caa7a8c56503dd3d2e75c820e9e77067c76f4f3989ae3ce2462c3f708020ffc4624f2d82563bba789c5b10bc93a9e29485e0953701140e14a9782fe0a9254ac16305cd2a4631886588dcb1b9438c4a8b89a6133c4d84a8582020a7253ac4cb033229d253fc0c7047d29d623b8a6789e61ed432b416983ca05a2520c3a9026a12d24efc7a9023522ae2e380df1a7920b625a81791d1d1ece37781488f5f04843198f5102911ea637186be8da3155c39b44958da212543d487af115606841138a7505f21eca3d7c7a90da2290454d87af03463cb23d7c6d1092a1ebc3d9cee114cd1ebe18387a98da2125441687a913be2a2c3d98a9b15222a141ff8a7f013a0684765815b1cee056401d817b02521eba548c6ad0edd1ece3d487b3150a133c1ff8ea714fd1ece3d489df151602742c78e8f07321b4424a822714ea067c76f872f0e4e068474081590f662a5c08f8f3a93bf1b440d08495105a0fec53f876182b639bc0ac876101711ea645587a914822a6a3d4c8ab0da21ea40b881a314ea067476f872b0f261cbc39387710d420ff4545858f08022a147408e8f152e12fc7a58f248f531ea445547af89da06241b28f128f531b4424a83fd1516100c53f882d02b605643d98cbb024e04a40588365004600ec6204761807601ac7c444958da212e43d48a8513be22ac1138a750f5e3e7c54d84db152e2a441ff83f7033e1aa453f8a8b013a163c747839906c22a54204846509e61db43b4875b0ec2113c33c84948f5f277c455822714ea1ea454284b907ee2a2c1ff8f050f5e29fa4efc7a908022a123d4c6d109ba2a6c3d489df1f3f089c7964f7b8dfe03ba4efc7a90da2137454d89df1e5b0c4c53a4eff86523dea755c03b008e008a4efc6d10f52137454d88ab060e299c09581a3064e0ff454584ed080629fc0a98eab13be0f941cb8f9f090d277e4ef820104063bfc5fe47a9952212e43d48f2c9f3f0ff41b08a8a8f531b4411386b511560ff4545858f0f5216827cece131a2e11246fd4eab8076011c03747a989ba2a6c11388ab07fa2a2c2c7840314fe1a84416857d0b020f8c3d48e8f14ce05e4795836305ea260e320851292371ed427946d193063aac3688a750d52246a7cdc03d06b13cb653a8f2d1e093e66371872d0645246e54889830da229d40c88f2d09e61dd43988ea91236277a7cbc56f1d1d29063568a408da3089c3684f2f832611dc06d8f2f1e1d1b4645589831f2e1b4454d4f978d6a29061fe840115162a143b7c58f0dab160c2d046d181160c7436884d319751b4625c82231482025418e808b031e100c3508a7f1f2e016405986d10daa1bac3b7814d09e60e44659843f15213e5e18e808b13be3bfc5f74f95807603ba7c9c5010a1a17927c8ce7d02923e3e376872e9f1b3d6c1a54f8b8b6a180a7b6c1211ed93e26093812900453db61848f6c92370b2448d4f87825a05627c2cf2302ae3e0e2d78ef0852b062414a82209f0304ac7714f2f9e5e04727bfc6830d1619ba7bec5f90d393dee32082f31ef316d434e4f778b12083a7bac1a31dc13dce2a88f718aae1bda3d9c4b9097e1ecc0ac4f43862a3d0a7b7c1211edb18cc1734f6b8aca07b27b4c52d06b93d9e3518f659cfa19647b1c7930e553d860f282e68ef31de47afc75b08a53ce631d812d1e713d760db8f5b8dfa1cf27acc647096d3d5e27384b49eab17bc7a9c0ff08a53d4632c86ef8dde1eaa7a7c1250c6a0b9a7a6cc95040a36927a5c39907462a5c31884950cae109c5484ea79d4e246a3d7c3610f5d3d260258eb08f5318cc2b984b909b2196454b8a910f520d84393849715293d1e29583569e8b03e408d4f438d4639f27a0c12d09693cfe2a083769e7b05e405c4f3b8c62126279cc3a309693cb623b891a8f470e8c1fa41698c6619640b487a30e0a083a786c3a31e1304dc32384b49dff017c48d4ee58b22168236bc6d70e5d3b7e3548e7c9daf3adc0a44ecf813a3a02761c12102913aae2668a909d4f0fdc545822714ea0d847968f0498c71b943974aa389e619643dac7930ed51ebe3d78a948f6704b454b47b180f6020c7474047808e01240c4400d801a1bc23d7c46515211eb629187948f4f163c2d047a58d42134c27947a181a616ec122479f9a563bfa3cdc0291d9d1e2e3528ed68167063c05943c98792318a3b9c02d1dbd18e631c8ea68ecf069c7844765864a3b92199cf0d15450c7e18f83328e670cfc76143378d523aaa191c31f066d083e192820e850f0c8c1434211864a0842106c32504190a0e191828285cb0c841724331863e0cc2197c31f065d0d2619f8348868f0cfc1a3434d867e0d32207c343081d10361a1840c8e631ccc398471b8e661c6a387c7330e1d1b9e39986e682d71dcc0b546ed8ee61bb2393c7730ec91b5e3b986d68dcb1dcc37246fd8e4e1bf2366c7270d991b2639386c8801b1d9c00646cb8ece1b2a385c78b0e151d6e3cd875a8f271e9c3d247638f4e1d8a3aac7a70ea91c7e3d3871e8e071e9c38147778f5e1dda3b0c7af0ec11d5e3d787568e3b1ebc38e47138f5e) (ReplayFast.packedGroup 6 0xc741828667157d2cd65978037204a14645a4843f06961cf436f80bd1662092423f80e096632cfc81f8b2e8b9b2d348128519167e2cc459a85cd165e00dc81c834b0e6e155c8138605208102f627584e9017602fc05e8b45166e16ec2105041806e40e41a5873d0dbe40fc5a9826913b140fe29485e30bca199c2d785b116962d1459b8143017e094c07145cd966a2d342e680391662409428c84eb02ea05f42748077090e05643028667204e137c3c183b50e760d222e6d03d168a2d3459890250a3213ac5a9803908620d2c2e68736a07b13ac274903a966b00e459a8b4ca07311242198b53168a40d62d78ef4966b0924598851909d606dc37b85cd8aae17348134b31a04a146427584e903ba2cec81a82490072074c0ef8b311632012c59a8b2f04e609b45a98b370b4e40e42188b452077032420d503989d617343ca4b35967e40e414481c7042607d459a503981ae13ac13d90378c3e121a81ad03503be2c6281ac03903ba2cec59f90250a3213ac2749035165e099477b86050c3e2d4c22487950b4a169c5a28ec9166d40d60ee8b3b167e409428c84eb0076121c302861f16a603bc13380c9168a16942188794a06709ac0db50318c0a3bda817c637166140b627484ed2057158c1d5502589d613b48125029809a0dca813c51909d613b431b8b310a6e1544812c37b070a0dcc0268b188cb71a8432d5023937a408625f89b8a017191c09b82f49ecb0c5418489289e7f1a8c3188f649e23015c79f478b899617043c58f110c253cf6358862a8c5b1ab43164e918da2153a731c16d1e79238e23f88e29cb701e41e3900a984f07dc6134d3f89f6104263ac50d03e1319e358862318131a4c2d044af83a6153a203c407097212bc24883c715f11e6e2488af88ea715942c246dd84263d422e6c605090d14562b183ae889b11fc4a6435583de141c75843538ade0ec202dc03d007e14b4295835506a6016c22684350a2a33d421a85758406330228ac44d086a13f610282011c3d122624683430d621a72226c4fd040a11321a1c48d0bea121202dcc7500b60d0c24484fd98ee080c63644899a7e11361008d1c868730241028be480b7145427f8025001e016c22685a5017e0d0c2448bfd204609ac3a9874f0e961bf43c68e9f0b9a172c2a2857509f9122613585a509121d4c3a586df0dfa1e347488e9f0b9615240478ae08913169405f9022889b169405f851518ce09ac0ef81b70dea1bec37c874b0dba1e2420784110f363a442e685cb089a123c09d81410c96181424484e5040a396a633c5a5017e09ac0ef81b70dea1bec37c874b0dba1e2420784110f363a442e685cb089a123c09d864b098e1814272848919c92a6e29b8a9a80b7016c5ff81df0716284202dc0bf0a2a00941a1820518ce077c02d82651c3d016e633805b036d34fe1ea838b15c1021e144824280b71bec36e80e1010e016c5084087810e287263acc751a7e398c1028cf29a7f02fc28a84ff004a003c8108c6519e209ac81287530dbe1bf40708e91036e023c69f50258b4a02fc0079022a043169405f851509fe08145fd90212047103c2268376a04309ac3a9874b0dbe1bf43c680e1036e17342bb8d3f80ca2b8263acd3f040a31d280fcc65040a2fea789c5dd0cd52fc61b88379009a0e5a0dfc03100562fc20dec2711e2500360de81bf00193e460c88f90a03b03042d4841096672ccc59e501b8cce2d3e29485e6966707d41018b331fd22d3a80cc10f00d1405e2b18584a02b187c2f150138d4e0c8a808c0c901d5403e280850d0bbd4036281850d0b09402e24883a09fdf0dfc1a44fd180ce3ba42a74b6996d23f440b98feea01306dc7ad8348a00f16bc2895005805a0d2c7638066a007141c2c24bc38a36149c5e1500184fa09dc194832b1fff031c1234ffd81da045a7fdc5290cce177a7ebcfd713993fe6007801901dd3e367c681b69fef0ca41968ff58ade020c0f94fb19ee2153a57fcaff1f62253a57fc44d08d62bfa7f9c00f06bd3dce28d8f731d3d238e471846d10d5021e37a86fb0d6e1b7404380e29fe314ac1af4fef865a0c9c1144f8f9f1e051a5b7c04d06ed2da65b48b6e9fdb16bc2ef4feb86520cac06985bb048d2df601e835a96d3080c0fa8b688e1f1c3c33f4b6996fa2da47f4c329065a3daa7edcfdb036d3f9e29583e506ad3f962968f169fc711547784fe1819203ba7efc52d1fbb0e5478b4fdb8b961e2437c4fd98b4e172a7ebcfd705620adc4874fd791e60acc4e84fd586560c9c16c4fd38d120cac34b832705b218927e8c32b065a3f3e02581c69f7311c47dc4f798b723de27e6c6330cb13f2e03e83e89f9306840ac4fc7870616627e2c5eb01f206647e1c1170eaf1b843ab84529f8304dc32384b294cf1a8453340998132026c01146d781661b5c1914fbf8bfe0a927dec5ef01fe0a1a7b7c31d03ca3dba7ddc4d302913ee607c85eb08a11c8638a87209f6f08ac7dac5bf04f53eb62698a308f5f0c243d747758e361dd276bc1930246130476b84f29c8b0aec07b85ed050d11ce7d6895f08e6251a576caed08fa39127d9c19902352bb67d98aed08fe250a7d9c46b08da251a722c47b08d2258a710c12702a50f6e1e083c91c420f6c7224fb188fe2bfa068c0d1019a06227d7c4cf09a212f44df4aeb88fa11dc5754fad88f611d44a04fab8076))) (q (q (ReplayFast.packedGroup 6 0x10b401f868f0d0e0f4c828852b0cd22f4c1f5865115f902ee2058407166a173481e8533067e146401983d9017613ec5e58bd5085616941a687350de613ac2768537027913ee59a8519067e40f427584ed0a6a2f6c27d8443070a1dcc39b855703be18dc5bb85370a9d14d61ec80330856396c39f834c89f740f429a40bb8816101c2e68533166a40f405d8bcb17b601e427d853581fa2c9227dd03d01620f6422180330a320d3439e86cd012205145d640bb8816101c2e68533166a02ec27d8535164504f631b8b74815f0f64019813d015e024229ac38507b200cc28c842b069a1cdc2ab84f709d613b431b8b7503b2153a27dc0fd0b991036373867e81fb13ac2768b308177102c20385cd0a660f640198b350a3210ac1a687350e9613ec27b868709d605d40be86950922407420880bb01fa2e642068b2d00760e4c24587810c49103639b85570a320e140ef854e81fb13ec203840b0b9a14cc21583d900662cd428c834d0e6a1d2c2488411081a03f405d877f00f20e7439b85570e721e2439e86cd09ee14d432685c90ca62c7c327c519070a077c2a8464d8c1a118c1f384e91f8a254229ac07908c613a402c803b0a6a181c30683e712a21d5c08c45358b960924074813b07fa0242299d03d08c62cd42758bbb17922ef428b85a50a66181424583930aba14d41a08e5b0d821bc22aec4eb09da14dc31b8b728a6b2c5c59a86070c1213dc1bd842d0b4a145c59081df0a6a1d342ab854e8a6b15642ad877b0eba1244206841101fa114a299cbc9207a2ef421685a5166a145c58b84630d762dfc5c9853309ee15745c48b130f1e155c2a881d303be07745b98b211742012c1448213038d14ce21684910b4a145c1a08e5b0e8a1b043c4874f0de2172420684110a6614d4326864f01fa1de25bfc42d0b4a40743a5878d162717243298baa8d772f2481e8bbd085a1244343869506f61bf4312903d177a01e4275817502fa13b41b9800f008600640268b21004e1aec5c9878184da056407446bb8682407406086ba8b9b102c2038b350d0e1a5431185cd17762f245df860b08721bf4248903d17791bf62748b0e8b9b1a5420386870c46102c59a851900662dfc5ef873d0dfa1e04589860b16f22e5459381d9008a17340589004972b00ec0e98e9f049209645da8b9496f313ac276863716f11e065bf8bd50d2a1a1c3118b1317a21e0428484eb09da2fc25e8cbe109d613a45ed8bc1892211ac5844b7f888610dc5f04b7b89d613b431b8b7e96272c4c5ea8be1086e40f42748bdb16531244587478189d613a43c04b138d1e1a1c2748443161e12fc3368b12960b031c122440b880e102a43dc4eb06f6122a205c03117c640f45ec85a5166a145c5e8807910f61a648138bc108620f0c27584e909da2bdc57c8aef069a102c1cd8b7b0e691a6634c86870b4121ee5f18b3507d640f45ec8bd110f62f0401f852b06ba0dec582838f17b92c162138b0490f70d141f34407a09e21ec2038b2896f70d0435b86f300864132594c2011765101e59490350d1e0f9c5bd840704022eb2203c42b080d2dee1e390350d1e05d40be84e9177a124420384cd02b226ba594d03517962f445dd83d908560f9c0ba817d09d22be42608159135521ee296803f06ba0dec81a8b3520a6415443d8bd9160a2f7459a818709d605d427684650c6e41045bd80b9165207640588892960b01e41a0818709d605d427484ed0c6e41045bd80b9165201140ec8b05004e02c403388df0d86102c35b487ba06a21ec2778bd690f71244583842310f602c48208b2690f7061c0ba9043099a21ea583c491030e05d427484ed160e0ff482188dea0ab2f342778bd0a0a714b401f9051871e0d7243dc17502fa13a40ac887aa09f40d40c3817502fa13a45b28b5f02aa2d84248904f137210ac2118b5d16c63f7c58d80b9016221ea827cb65028a2d6a80ec491203941362988ed0a09716c4063827104892e5e1cf8b96969b11fc275846d16152cd659a8b4c8d771d3c35d504981f2066423686a1208f3cc42795045809a3b42821c0b9208313ac27690408d7b1af439c500389fe400a820c04d07220dca81fc3e5204f14ac79b502587860d327bbc4e9137a13045884f6389d213b47a5c0830ade0eca754c5b104890eb627484ed075a0eac008850106bd19567b1865497bf0f641a64bb5818e03ba59dc17502fa056204bc0971eed2cd61008bb496630e4c8144b0589d613b458283fd11b9173e3548ea9012e16247a545cd88f62f7c1c58b26817b2d342e68b49017a173c59886050c222cec139818309d61a5427682db166a18dc1524b358a5206f2598c5cd169202f459a8b31169a409428c90270f061cec01c834a966b109481e8b4496632cd45a645cf817a17345a48b4d204a1464343869516a6188c21e860b0b9e092459880390f292cc627584e90b4616945a287818192108236fc7890f01173e24a8267167d02f62e68b49169a409428c86870d2a2cbc01b843f06961cf439c86df0f122cc45a986230c1602f424a8269167d02f630580bd0492173c071831d167d2cc65978b4d0b9a2d2421f8b310c0a00dc812851906961cdc2ab9027166b13ac27681d3205d2cc65978037204a14645a4843f06961cdc2ab873d0dbe2cd481381dd16762cc405e80370d1e05f4124826f01c62cfc17981431696) (ReplayFast.packedGroup 6 0xe1402280af0ab2019a4a8c1a102a524060d084e0919301341ba40018a6e0dfc2a7877d0f063a3439d8001069122ae748834890f7282c18e89688f37005c0f746d780fe07ba28ec19b0dad070628e81c08e7f1a7c39f479583263eea3c7c6a114e9135626a88aa8f170cb476646b7819e1ada079c51b01e518b6194862c8f1311fc57547618a4e1d823c0c1d9153506fe01c81be8ef706447a147798d520cc23b9c4e91d091d8601c83488177146405d475d87fa286a3abc51106d2008a3a7c1a10ec11d3602683931dcd1d162d8826f0bc91cfe23a878a8e7b17b41424739825a12ca37ec6930d1a16f478a46f980aa0dca379c56707651bc629c83748dcf01440c446df87fe100c1fd88cc8137068404d81888db7110c2248d388d9b0b4c0e446c184da055a35dcb6903a6073c5d346b782fa05ec34ccf79048919fe0cb81168cd3069c2a08eb48ca711dc2668d348c9f193c3298a7101b224da329c0df01b6243a327c8eb12fa03744cd45938b26144a326c5b10bbd182604084a30761181e35586228b9b068476545cb83460cf22e4c46b1455166601a86db036d157603c8b188a8f2eac1008b408a8b2c7c1008b188a87141c0f644f98d4a3b5a214c25704ca2e4220dc4911a7e396a207cf290d310dc658c82051655092e00e83b281c3240423288fe80d313b427586370b3208045b840438a6214dc02190450c11010e0ef804301c214dc087806901ae05d40be859902a604fc47340698a6e172a021c0430a6e01a45bd82670b9501a629b8b7909f614dc021818309d61a5427685c9081e2dec034839b049618dc151839f16d501a629b85c90a6e103c5bd81e116f20dc42ae8385005a13d481a8ef700d21814219834b0b9a1cda1b8c53106e1103e130804281c314dc32740438a6e14c40218b7901c215741b8c4eb09da0e3c1b840f383be06da070c537081e03cc224843301c22dea079c6070a6e010c5bc80f316f6187c77b8b7881e7103c01b84f509f203ca207c53700862de430384f509f20e6c81e84fb007201a45bd843101e703cc3ca834b0a8a3d72079c4f509f2150c2a38fda808703cc29b804316f6182c23186950d0e188c214895e81e71a5423186870086188c2148b4c808714dc02180e1a06a01a2021c42909d60384021846d1519010e20790410a6e182427a85310056077c0db86fb0d8e010a070c40f0852181c29b84f504e6106c01a80bf0ca6038407986f9036e077c3264653821e19368208608881f15741c184290a6e193c27a84f9017e00dc629834b0e6a1d2c236840e885314dc326842916f5193629b84270882193403444298a6e40d403484290c9d181e29b86070c9f01e42cc464da07a0e6a303c6070a6e2de42e481110d2a1a1c315861109d6258c232895e80d313ac276863716ed010e27584ed06e23b441bd804300d1182627584ed0c6e2c72303c5370b9207742758ef7090a18143038039071e1572303c37b09ea06dc37b85cd8aae15522e5c4eb09da18dc5b845c989d613b431b8b6c8b3313ac276902e8ab709b45da45599d1a1b0a2a6c1d303be2c72299c0391f190e861cd807907422d2a27dc61f1ded12be27584ed2051124e249824b04ba2e42249cb9d04a22e3a206c0c7166d02f61cd903d0a5201e405e83a116822d145a5803f1e660f841ae840d1685113e21583bf0f3510361c78b4908462c1a205c46b08fe246205ec0790179101e2e586df0a990e8605e903f16810e6e03c8b2e867f007400880ea838319442e4407980f207dc1008f63170903f601d8ef901dd02ee1c28732815f14dc02281d9038101e603c820504022eda03cc0af00f200c41cd8b350a361a3c0be81f7040202ec09e833f076a3fbc5c282f30e6e0dfc2b287670aae2dc429b84ae817708041cd8b35207e146c81e80bb17722cd428d87370aae40f427584ed175a10c420381ad074218dc5b885370c9e3f1c58f80fd1761101e81e8bad0b4a1ce43c485cb074318143058ef717610e6e81f820117550d062b281f0867f13a433384de81770cfc05d8bcb08622f5205dcb350d0e13ac34a83c301760d24311837b09090cfe1e7834c827b16c4138901a81770f0c09e834910f602ea09ec3c307060d2207dc19f0d520c8c7568f2481772efc5e68be117ae10c481240af84022d6a03ccb3509d605d40be84ed080e02ec5b28b5f162a05545b3834100f20f1c28b813d16ba00cc2218bdf0e6a1cf439b8e8d0efe1b243668557067e118c20d839b074215642ad863701fa2d5458d8045070a02bc0ec86b70b3201a40e180fb0c0e1834304840d022d0e6e20d84430a2e00cc5ef87390f121cd41a08b1509d613a4248849316c23b245ab85a70816181c30486f30ab20e6c3bd875d089e13ac27684c11369106e27584ed0a6e18dc5aa440b8b4e17243298b5a867f2d9c5b28b5d08862cd4343869509d22d8c311860b067e2c3a09ecb67166a1a1c34a813d16c6188c30584390dfa0cfe26089ba827b04f45b08491030e05d4274838f20822c6c05c838b09f504f627584e91dea106c28480191da102ee203840b017604f419f8533071e14d627584848a6740f434386950c4613bc2748be117ae10b4594433f8816101c05d813d207a40c419f44fb8162232219fc4eb09d20cfc5f08bdb08462f0219fcb350c162f5c2168b06827b415481e8bcb17aa)) (q (ReplayFast.packedGroup 6 0x42166c283e6a10700f4794411b8236318c1975081809614ea83fcd0303ee31b283ed075040207d46498431193941ee6c781f71965402629380392011331621a8cc4a0f32b2c18889aaa0ef08040fa8c7b03a632626a0ce550866350283ac1f50402323a839c96d060a27d2838c431089241be0e98d2e99f333e40e98f1b1c7d358e70e81d31ac541b66ab81d31bfd33e667c81d31a4d41ae64081d319953d3680e90049b4b3d346d24c15982a077c0e88d7aa0d327fc50b82cd11f1419e73d906591fe11fc51750638402326a830cbfb03ae2f9a82fc8fb14020acc4f342b59442280415a89e6983341740ed81cf1831417661c81d11aa9362e65781f71b15416e62d81d318253fbe1028feea0b30eec1ea83cd198536966d281f719d1334e1ea83bb19a5319682c8d7d03a2319282cc1df03a6306282bcc330716379a82acc2f1a9a07646e55051833e064c4b44c7b840207d463d4d91997207dc6c8504f83ea2fa262bc4430856315a60acc1503a6317a826c1d1190d411e16e8c0aa08b1a34342866ca05f410c0fb902ea0872f9c0e98bfa982f305c16e504191f628841668a00a06b011467f503184fa3d7413b4d5384fa305e144827a9817354c60581dd039e305a605cc0b186d354e0ed81df03a2354a29dc53b1d61302e0e98c0e980f074c7b9455983b21562602d031180a301c2188c0aa06340c4224843318ad40c6628843518913a760e88e9ca05f30940e98c0ca05340a462181d3182140a60e881df1abd14860e885209f8b176424645d58bba175208ec68d0d0a19ac08e85d58baa3c5269cc2fb1f8911ee23d8d38a04b353c6f381d91865407623d847d1209406e2ec8606a00b285c23a8a109a8f077c0e88d469b3b367460f837f184936761c58d9c9ffb3ff4621837f18753ff61c583811bfd3fbe0fc8be89b5307dc6d44c27984e2ff274ec0451d393d360fc8f4c8a4301142904fdb8a363a72290c5211d3b00ac74e81b6914316ec4504fc789822be27e2c1211f21377e65783bd1bbd3846708820519713eee391870b012d3e361028cbc9edb32fc0fb8d969ec7079404b4d2d9a5a10c46924f5d818e03aa6cec3811b39194e06d86529e8717643124b0b961611b44af4f318a6e3dca789c1e51b013bd623f847517bd2f0678c8bc11ddd3b5e0b7817f01712afe761839694cf299c1e583b91bed299e70283b71bf9051e0a386589323299c17e83151321299e4e082fb157d0f6e43888c08793170423a84cb14cd0f061e083db07920f741ec8e24914f229c1fd88a295870ff4561487190e221cc18488b0963b0b1c23f8b1c97ab2f547b64ed18baa09ea38bc70b0e2d21c617e831510e12286069841e90c3218445088bf058e218a450c2bf058221aa430c49511420b344304ecd918a1b7c4614bdd846e2f741794ec9806231ca48dc4d3123526d609589b505e5263e76489b305fa263a764cb5d05f62af24c6c2fd13193b1e29c83789d870d842434daf8b62090a6d6c19f032606644754ae989821334574425384a636ba12dcdcf1a1a096c6d6475d8eba223c1fb888c9d5b003c00880a89d370fec4474e858ad207ba72dc9d707ee275269fc4d1143934e62348a3298a701fc0c44be3899a1de25efc46b12b52f760bb82a097b70e145fb418d857606325ecc2cd08fe13443bc478f8c660c1c3c74bd59cfe3f325d3c01706e92d8e26784bf15051e562698b630f292dce2b481ec831b1a7c0c6498981b203744c4447988f22e9a0c6c18d08f2036c2e08b7297a7036c4ec423d847a258a5e8c1bb1f792ef63508bbc8b7b104c2de4b7381ee17b45b94bcb857e12525e4c2a1053e041475846d785e21b5c1794bc1826607ba58ec6a101b2134c58e4bbd833211dc06e84cb208d2eee0cc873e976b04ac11b82f2963b0634279876d0ed61b8c3758b1d022d2eb634686850cd5164e2cb8592975708f41794ba781ba17145b94ba1835616ec2894b9984760a825cac4770332036c7988f0e972717142e18a30972301ec0f74b89960617145434b8581ba25c25bfca1d01ba2752377ce9b1f65051e377814696f7171c24a4b798b8617044ec42e58c660b9248dc91b1f992d9e06e8b6696ef133c0cc845096eb066439f85c10cf21e3a44ec3f711392dce7fe861294930ff42008a4896e3007400c80a896db08dc74c4b6b82120a923aec4010eb9114648d865a81ff03fc2284b67899641224f5c0f701f227aa5b2c2d50c492d8e75b84f296c31a8426584f296bf3a6c08d4b5d89a60c543bc4b57846e3bba5aac17705491cf607b873c969b064c1828ec2968b318c33f44538bd6114a0b0c1610dc12cde38a82869663120431b434d80720d32597c6ff02151ea63d48116965b318c08a4b2b826e04bc20f40ed88fe1a9408d80ed0c252ca608482a2964b1b8c08c4b23807206da3d9c02b00622ff20b0c713050d053609187b31521052e0a5815f0299047634686851e25046608e816102312c760b181468f431e841524b19826e0bda58bc0571d612a6e0298a9a8e6701143994b158a6e02bc339854e962717b439f478980aa116c1bb44738f1211ca36dcd270db63502587c1ef160f004400b807295d7012c02482a495370a3c0e64a75818e090a3bccf251d5a1de24ddc0d1084126d613681528e6700b40338ec70e65258e09582f281771cec05d4559805a) (ReplayFast.packedGroup 6 0x172a07ad11f05a2248c11182a70bda03d44b0869f06de253448582270e1e23fc433895b17be06ec0ce8fbd0e0e1c64496877107fa13cc4ab84b9097e3c344ae47098d6643fa383c3070c660794383816502ce0b9c390828686df089c200886681eb03d488f4283825a136c0ac40f584461abc0d18eed05a2248c85b895f064e03d4113886681eb242c38b892d03ca23fc0dd85ed054e02ac04a820d0e121c547de8283050e256c11580f509d61c7c59b8e6f06dd314e26e8670966f137454ac40112990dbe43384eb031204a409387e7212a2a5413d80e7029e008c338866d0afe0dbc75a4a9584e6056c26e8667129a023464d471f83d601ec62947178c7a26d2387c6b50b960a9c4b0869f0446242c1138867012a23fc0d18327223e0b4449185ed03761c3c4968707860e0794319820d0e121c1c38a871f152a0a1a387c09502561c3c3458fa505e6078c115820d0e2e0a0a387c12b012a13ac322870f03c63cac10681890e1203d459b470f812a3e94317870f12ae0d842018940a23f23fc0d68916a23b0b542fb862aa237127420c4b7996f22782720ce4119ea0f3466750c1a182125416789d4a1830b0c1638a20971343045bd8b88a2330e547cd4f999f322f2c4a94f9985820b344894ecd8232065c7cc4ccd87a60f4466640c181823b32720c3cf07aa390271ec3cf07aa38f288bc69321020a8a88ac5630761444e0cb8322965f2cbc0c44dd18a1e14142c24ca79ba232941db8ca69ba30f3c1de8dd0a22307d464d510f87ce429c1f6475b879a1d6a55ec31305f22af2886c5270a363762885c425087a338a723c3d5079a331a721c3bd1c8d334e6698ce9077a390a850c1a9214144263ce8e829c4b2aac58b4d9f8bee0a825e2cf8902a52ea67128d9f03ee33325c3cba9040607d45e28fe9170d434e194832b04da08fa3adc3cf079633ba140c6ff1f2908d6396875b08a5070e4d584d315f9002629b828103ae15443be8e8d0e22070c00482349767005c8694b4b86fe2cd23b1cbb304022d2a228c6a108a11d663b18758a20f2fac12c8bfe826304d409851058d5a18ec33751038d621ab42ef51019d3222843ce50f3871e43ca87fc2d50b9543ee09b8f591ada43ea87ec13721f7191c17950f98f561cc473e50f782de054a87ac5050a22177a879c52d06ad439629490e4826304c40114f59826e3d62321c63f0c86144a878c58f1d1d43be01f835ca1db005401080eaa1d7084c55550e989360fa2873c03d06bd43962b18512a1c7167434e50e18b1e437e35885a0a1bb1ac486dc5f50c45433e02690cea1b3006407550d7872a01d286ac03d07224012869c01100dd434613580f2a19f0e4403950cd8192008a865c03f0a560f841af4ecd8b5208d23d8c58f0f623d42462cecd118a0ff456f4ff596e63fd474750c9865617dc34e435381060d4a862c0572189431e2fa8624a18b15041ba50c39ef209025bdc5c116f516ce2db85b30d39430657e8a810b862bea73fce7f05cd230e49f88c300be283285fc5ad0b561a7285ec18f063a022c0a450bb81ca039c04f4ba585e60354323864108312e8e5d28ba303111d962c481bb0ec942e62f985f10a253ee61648fb8a16f1acc16b85caa16b1ac479385f10ba218926f0cde11bd610c46ea4fb980be3ecc21acc631e690c8e07c85eb0d4e0c8c39686e30eb61e6433f8fb9086a184a229c0f908e2114a303c68b0902181c2eb90b186ce3ad2856c2cd1e692e2e356858f0daa02742e6804d1716163c74786ad0b4215ec73a8b9f9dce25425c5c58f0d5a16841b1836106ca163c04e8e8f09da1ab40d085830af615fc1138b8b08c617341c890ad0a263ad4858869d065642cc16e833315fe2ce41e78b9ea16717443034ff786560b7435d4b8b8d5a163c0d0857f0af6160c1b1836106ca027474784ed215a144c75a80b903420e4c858869d1fee2e2c0fb8b46a16339d434b85b30bf606243b9810b215f00741d850ad8b1e160c04e8e8f0af60d8400f83b10ee61444010841ca1571ab42d050a981ce056a853c5630765428e29e869c97272e4c85150a587d60f9c295835c9cab10ac2218e548db7350478d86daa147125451785c7147542860d382208337066c73e470f864a1624387821095672acc18582f914c92ace5598a709a83350471f5005809a01c25ccc18f063a022c0a64ab1807e0d62346c68d0d0216823d0c1090f3a2aac3d0496785fa259a4ccc99915620c2456a49f192d2282c18489f0933b133425d899c965317ec5cc473d85761cf2079c02b01e508f6320823c962f18045944aab8a822c5a14ac32d05292a862398796856b0ad45558aa115992aae15882cb15552a8615c8aa088f711ec802509f9bce074c6a7509d8cce09f284dc1dd039e35da82cc3d50776329a820c1d31be5336682c8cd89edb410484d8f6d1599426e16582cf1265426684c83cd07aa329284ccddb079e32ba6c5d0951b15425e35284f29aa335440e98dec9edb0b244a94e7b802600640394b0b9cf62c2c5efc47f17bd397e84a8f6c9af3397c0e98d789c4b08140fc8c8e9b5336a46784cd999b20ef41e78e2499b333341db8cd8a12b080c10281f91919424e0e98d40a12337ec8449008a11f01343784da399ca07dc6d1508d8f3e34ac21f84251a65422e65e81f71b29422670781d31ab5421e4cd84c115b1)))) (q (q (ReplayFast.packedGroup 6 0x213c1838838892f069c181c69f20850c0663e81d117d908c63e882f70f8908be053859b214107a63ac8496801b00343ff81e7834e06c463f81d3197906c60d381a903ee06366a280ed83a63652006c00d103a0be4189881b22e2208a074c1ab0043386412c8db4801b1ffc074801b034e06a400a800d1a8a074460e822700dd00360d781b10f6e008440d80e901da20640f481e7031a074c1808231045e0032180c1ab1b6d06363ed80e90036069c00a82270f7e01bc02f8c1081db03b4168818d102d03b60d581a7053e0a743418f2481d3008440d80e905fe205a074c22706020b4440c87db01ee0b5c41085ed0ffe0a9c07487bf032a017c07642e3984a0b8c61543018042206c0d58301102e09dc13a830310460c243f690b721e90c0e8a490ec8603008440d830106061fb48a4882281d306ac2df80e91cce09dc40b40e9854e03a42df8021103606ac0c6881704f60b5c16880d71042206411387db01ee1ffc00d81a9002a1efc037805f103e1b84389873d1c8a0b8c0e98c24903f065402f8114831b03a401082ff103503a600d81a7002a1ffc113806f205100860d581a922aa1fb401082ef02da0bc4340833d0fb6069c0bb868b054a20648b8882305ae20840c6881e804306ac0d491550a22141440b8f1905de05b40bc817d004203a42f381ab152903a619380151cf1008640b81ab004200540748b3685ef04dc17b5171835606a478c516f8352397a8a5d1630c5217dc16c508d85a2172a7dbc68b0d06452c179479981b603744bf46138bda03dc37187150f32045c39e861301ae3eda714c6b11dd519fe236867e8c37185430d869c8d7300f435c45c988ea172269bc5370a36074c2a84d2b8d261a14311479f9a561e7c8468d36884f10f42138e28a2db10e421b84231c590bde0d581a90c8e0bda8b5c4d30cb145a68b4830f061a26f28b4ca93062a26028b3c971140a2d7451851658a460d2a3bac7751f79458e3588622a2c317dc79e40ff8bde03fa8afc6670b093d0e3558f429e4b05bc19e4c279fde309a73fc5f70545382635084f2952317b45484cdb879e10c466d4cb59bfa10c47044bbb8d1619b20afc15f1cfd2a4615d8bba881332cc1df8cb481ff102407f47b58d420c4c79287b5152145762b98f66992b32546c8467f81f219fa27cc08b09f13fd616182cf09293e3e1658b5c97a30aac5e84de59fea10f42128de49b1b3e3c0cd4cb19b1a07dc65843318d460cc232bc6310d46195a64ac20103ea32528adc17d0d39456613980ee9647149c59151578bee0a7a8aac12b05dd1c8611b829f053a1a2c3904d7783a235da8a9c1dd18b5454625f90489a6f34dc2198e4aa11b118c846514f966e2a528a6c291039930a612c8c28a29705b419e514983463bb28a3ce6f0441413e8278beea28b382c70a842b1bfd39267248e2f086239726d3cda71c2e07e46c94da783ea080c6d351438b6e10628a0c48121b944fe34e84a71755199633286610d3944f61f18e8ea277176c314513992da2d745115137846e0b7a7e6c2fd1f9926e625e84d1099226e289ac53d0bea2dba26aca1d1446275426a896c979f0f641e18bcea267133c2648a30a00f163c84749e3857e0ab44f1441786ce401c20b455f8abe158434e513187960f4c663512f88fe03dc15d8fb2a25b2d74436512b858e274258ec31b163944a651283f71439448e2e384772245449e188887ea24b11d44ec512389961142832c47520c9440e29485af22054486355862a9ea7126c2704e4187ea2f7a1e6c3cd0c1639025afc46d0bde03e45af8f52a23f2dac069879c8ae301ec03e8570a23b1a4c342862aa21717442eb8512a1ff1acc88e4f9d9f3a43fc689843d1a3d43fe21f84411c012dfe5bf88faa19b23ec23f8a20a09b17d430082da9feb374c2138ddc9a4b34a421c8d2499bb442c66e843119d538f629e85f506f10d261e7803306910f3671e8cf11c7a0f346654f7d86f2141c1d944178bea1182081c3670206105a44eca491139000628c8000882f118420b85129ebf00cc786c5190a6e22aa774c5290c9924de07a89368a67149c2994d0b88e203e45af84528ddf11ac16780f90dde114a64dc58f1d8d016e1ac805b06ad169e04e90f08013169c127800896d718045b54bdfa21218da5d7cee90aa115be041856f03dd2eae2d9841e972716bc5a3c49b083d2cde12c826704d6342254aca9504ae09946dc4a959a3e09446854a6984922e4a0a4c121061205220a6c4c70299257e0f580a11fe9256e280850d0bcd248e53482f914ed23be5a38201175d1f9e2758f7c8f5f0b440e6479b9ef2091a3cac2191d61117e22f83788edf3cb417986410bcd1d5601d90cc8e4305dc179444b89e6112c3aa876a8e331a8c09184c71f21058e2fd82a3054a08ec16f40f5844e219c07a83fd12ad03d607a822710ce058c4af86b30f4e160c54a40f5844e219c07a88ef0116058c4af86b3031e1f9c4b086a109a60ff44ab858f080225342d085730b0215f45cc87af21722574752892c82c7058c357822710ce10041fe894d0ede255a0b1c16312c11a7e0ef904c82c7089c43383fd0806255c4a080f511de134c18e869f044e219c045818f06c2256c5ef85eb09e61e543b681631ebd1c5e3208baa81eb03d44af90b7223d1c3e0e481c70a0e1e6a383c6b30b9503d607a836f8d6a) (q (ReplayFast.packedGroup 6 0x3c6423c8840828f06ac0d480711e321f14006801b002a2014037805f037608b2076c00d034e06a40dd805f181903a6074800d03ca07d40d581a900e23c640f3880481d306ac0d480711e3203a407688390f6e06a40d580711e32063440240ed835606a40388f19034e089c3fa8c8d20ee2012074c0ed060a03a400681a9028e06344038f3b0c6a1ca44088705012e2034767880b011e32320a3c22701d103b607481ab035201c478c81a7044e1fcc3db8d4501da1faa074c1a900e2425407487bb028e10040a585830fed052e0d49062828f01c40d48e5f191a160c04687f681d301c40d483051cbe3234045808f0b061f2a038c00d041601c4114814701d206d42f08071001a057c0cd81e50295066e26987f082bf134c3f9414b8bc2051c07487ab029606d4339800d1e761ca4382871d012e3b3c41f8f6f0ff1051e07484b90ce61784038800d0352051c0f286330a0a3f2408f8c8d05ce06c438e88070e520cd20a5c67303521f420a3c1b50bc203a4265884081d306a484a867303521f440af8071036a051c41c80e90ce617840a5819183ee32ea0afc071036a051c41c80e90ce617840d48d931b2e37440a5c4d9108a067c79f41478ce6178400681a903ca051c6c987b91b2e37441f283b5191a363c0d885271b2a14dc1bf8e910ec103a60da86730bc201c400681a901d21fcc3f881e5212a18cc3518fcd02be3d9a074c191036a1784038800d01d220e40f281211ede1c9439186ed0e1642f43e3820905ed03a60d49095001a17843bd87290e0a1cac381871d1ede066c3c9872f0dda19cc32d83990ce6178432d85bf036a03a40fb814b104d0e66339916f036a19cc0d38dd107ca2104782843d20da2012104c6730352027474087d0833706440da8673001a06a404b883f0f72365c1048dd11d9e1fd20c8c0710bc219cc0da8191001a1fcc3fd87f10c6207947cf81250e4a1c8c38e87270e161ca424c809703360e642d387f8832306d433985e100e200340c8884d108a1a8c0f28bd5040a34e20c8c1b50bc201c400686310246064441c81e51ede1c9439186ed0e4e1c2c85e84990f8e0e642d382f7812e212a0c8c1230ce6178435181910f923e420dac6730bc206ac0d482f705de06d4095873d0cb220d43f78191098e1c643e4c2051e7d1eae26987c88cb31cf42f086a3035606a417782f10c5e04ac17b8673212a1f347b3865903221eac3f5873105620cc23e6c6a31e761cac3c9916b0f9312fc3fd473d8ce601c40f388068ce7178403881ab03520c4c18e873d22aa1fca2f0c071035606a442785e105f20c4442491550ff9178600681a9102a17840dd8837036a21240f280ec8bc3069c0d485c39a8a07dc63f419b8d46066c3bd87ba829706ac0a5865b01ae3ed2282c07109f3003419bc20b045106360d381a9031901c61138070836b06ac0d381a905e20bbc3458b54828f00340d381a903ca0c1c6a2409383463e1a038c071003600540498147029b01bc19b4147803600543de8815033a1a840a68147100905363de81ab03520bdc8aa88110fd64254045814c828f01bc3f2409380e21ad4006801b002a051c049806f036a423411684f903761f3c40a44f9906e0c1c418422d834e06a40fa8c0c836b06a43e9904f060e1fd20a3c00d0356069c0d4915505e20bbc345817718f60a940a38815037620da0a3c00d0f9e0c740dd87ee80e306ac0d480710faa051c18e83070f99051e3eb87bc80e306ac0d4819d0f9220543e787d900e20454409847f028e201417b9155102213e43f541478c660f2440740718f9220543e787d90d420674038837b001a06ac0d381a9100214143028147100a07946a28d7f1b2a08b40da87810ce615520a3c7cf035606a417b915505e20bbc40887eb0c5e047c263909501b2051a282c801102a003428881ab0a0a06a440985e1163a170c3f58d9922aa079440247c980be1f5c3e487e88faf016419b47c9863a0c1c3eb81ab035245543f04759834e06a424bc1f51a8d01c603884970eb2202402f87e28eb301c424b806300c21f6224bc7bd0eb21f22038c7db002a006c03881a703521fb424b8403205e1ef23fac7f101161f123f6c1ab0352455400a801b00e21f9441d84030f891f9600681a9060e079460e47db8faa100c42947d38faa06a43fe808b209d1f466e88e5e8f9f06ac0d4831d060e20148aa87ea8f9b1f148aa87ba85c706ac0d482e28dab426c84f4115a16e045219bc1a7205108c65b58486822b06ac16b90ed04e9024e0498827060e20ba049c31905fe2122006c00d0126089408a83fd0f790456117880c812700342c88223044a08bc04987cd0f8e0fdc0cf86a90f96045435885a1053a15cc3ea8313066a1cac3c9823109961f3a08ac225045e164408a83370fa908c67e68f3f04610cde11282230f8e067c3e982cb1e6a1cbc3b887cf08ea2d8208ac7cd07ee0a743e54093801a08bc0d382250b2206a41118221012605e40b8817f00360054200840307fa2154428806f02290a7635686d4822b212c0d581a7022a2dac14e82a510b20a9c2fb8f3510b608d43f24115909620cc3f283370e5a1b8c15886a9033a017c89780f70a3a216c08a8fb90ff21ac42d080d708c60e5c1f281548f7f41046aa47b98352425224bc7c90fea202404584968f6f0be418887f08eb3018c03287b88e7b) (ReplayFast.packedGroup 6 0x386070847708da28aa17eca0f07ee283203cc3f51f2d01a6014847906e9010e7d786ec805300a403c8029075a010c1d08b508087080c59f4029966a00a40e9806880530bf4014803700862cd428c834920720d2a021c7370aae0bf40148b35008614642a742fd969600a601483ad0ec60bf42a3437191b62bcc1fe88d485fb00f42074175926e258417e892c80531514015817500522cd402181df1dee14d41bd86051ee505d60ba8b2706e22cd4014804303be03cc1ebc51b1f610dc61bd84af166905d60ba8371070e2cd21b8c74b0052181459a80690a9a010c7b9872300722c6c59083ad0ec640fc1b841758e9618140ba8029166a010c03484e9073700ac7b9418788ca11dc4a1418395ce11b44a04175871a2cd20a6c3fd140502f61658990805305d439e8183005202f4132839b00f210340a640bd817a2edc1028b3e817b060c12483ad0ec6199c05e84290b622d3a05ec3ad074100a60148b1f04ca1572014c029030605d405e807909f62d2205ec18302ea13ac1329037176100a659a838d030601a40ec80430e7a146c01480d70c4e02f40c385510efa3a343c0827f04062e5a0c3c1d909d61722014cb35071a0f5c02184eb073600a477a8bae8307060c5dc826500f22d4a0c1c26704d6189a0bec01d03e105d639386950d0e189424984eb030e060c0ba817d1616121c5d1472789261cf45c781830d2a01a40dc82a3073e1c9a39ec251045610a4313446b90d211ac435462780f22cfa249c06909260a9c3934493854e1a540c181b905461a1c24986251dee0a9c34a818303720a8c24986870e7a189c3a5c4eb1615124e153839f09251cf61308be088371dfc3a5841a8e4f1c9c5ac825d16b51c9e12f826517391c2e4a284bf12911a3e34782c3057a24c2347c8f9057e27fa257c38b095e2c9a33bc677134d0d3659185271eb60d322a6cb3500d213a60dc854c875b1a3c2748687097219bc2748583075913a638584e90e4e3dda274c4bb09d21cae26684cb137d1c9e38584e909a64082392c3fd15a11c8e01a8c068e33004400e80ee8e1b160c86f470b89722cea35fc8df099623921d6c3ad0d7d113e7cc8acd12660b1c53643ad897205d40be83ad0e1a113c0ab43ad89d20eb438c870b097606b450f4719950612ec540470d875a13a4381470b835a2872276cec5129e11dc57b444f875a12e4347868709d613a4276866f0cda40f481590270bb22bfc77b8bbf17ae113c5e647038e06132c25d8b008ddb1bb44d984bf135d1c0e57e84bf15f11bb626084d316011b9e5b18a868dbf12442178af88d7f0eb427483dd87ba13347e343dd935e12ec4d543ad875a0ee41ee43ada05a0eb21eec3d316850f5e0228068875b0eb41eb8bc707ba2d021ebc3d707b22d4233dd15d0b41170e63d85c28cef26344ca46739eca23a417e88ea8cb70bf43bc465985a23edc5ee82a10d023c92318c59f21c5184e67a81f71b55180e2be85810a2517862ed85d30a2515568328a2f08ee24122a9c3270d6a16ca287c22706651416063827101dd13e6805824682bb04dc323900b05e615bc0ae8f58841f083c33d8f6089eb07947dd8f6e898f29f42328a7a89332d3c311447980aa1b9a238c4c71731119e09b86471f8235b4179445f8522180a213c1a30d5e04b43b984db1f09102e0528022879306741e4439995560fd486243378c6212fc3bb87691c110cc634986850c490c8e06e82bf08ce03e45a2832e85ef00fc7f042e78aaa13d42a94029805240620f4c539214503fe0f480fe85c706b4141c40b092908b62db849d0841082688e90de83cf35240fb8c888237065c08d41b58bea120479e41b198fa074c656419b8b3a167c0c6c17b22b501c60c9807082d70c4c198415f8872109a0a6c03b22b1027604e913c82971b7c46241478a7a117a092c5b7223503b62f890b281d3031c869409f8416003404f40718d42246a00fc6a116ed006e630810f1a75005600680ed002a07940c6801f00e2006c3de4071803e202c1fb87bd01d201c45c5880c803f10040a3880a803701c435680e90b063abc26e801f0a1e2e2c1d983ea802b06ac0d480711e320494076801b002a05344024125824a051e07681a900e2160c72f4125835606a40388f1901d22e2c09240ed81da06a40d39076824b20fc1fb883c81db06a403881ab1e3203b440282f9100d03b611380ec822b027474740ed801a0cdc0a380710d5a03a4006801b002a03b43de82ff0f82423403787c303761d6411640ed80e203a48a482a70d5a068c1418147001a0c9404a80ed1022079417f81251002423408a87d91006204c0ca80f702d61afc386820f0cee11fc30940ed81d201c435681a3050645240a3800d034e06a4076814b037631ea0a5c2ff001a079400d81a703520054037814b211a1f7c02f8c0d03a60b8a0a5c00d012a0a9c19281ab034e0b6c41584950fba2dac092819500be20a423880f913bd03b607481470036005408a870900de03b417f882481db00340f282ff01da1f720a3c1ab035201c478c8147108e13e408a8805035a209a0a3c1ab035201c478c87e10d4a057c0d581a900e23c643e28147029620c20afc0e9035606a40388f19054e0b348a48838829706ac0d480711e32069c5b588430bd603e423f81950d5a03a40a58827211a20e41918840829706540d581a900e2))) (q (q (ReplayFast.packedGroup 6 0x1b441a44b5583f2081464c4b5383a61f525a8c02d0fa50cd650789c513fe0cd450c47d383b21f4a5a5ce5f040244425a4c8fd144e0b345014b4583ba419a54ac993152a01ac5e24acd89fe14242ef4335812e3ae419a41d187020742399c73307020e246cd4733983e0df461141d18a4e07443994ac5859e0b245624aa583762a924d0d07d1565264e566899313160c1c4d04b438656144c415853517912d0628782dd1b152cfe07d8a6c9677180424345cf9402286c2e789c6966f23fc47b8f2111cd2cd682c8dde965f2fb41028c38964f08046574b23840608146514b21892a11fc489494f86520ba44a74a1391f211b45094b1f83ee2e321b9c47906e6062258ecebb12a12c6e6d28e2515d91d2e195874a858323cc47b82c112092c661028bf69603278448382c714751d2e084874b1d312be6814820318c92b9e0848601046e0a924c9c2f90626264a478c67311e12b9655e8aaf060e2b3a566c311063a0c1455b4ac983da07ac2838ba6952b2a54563830715592b0e356866a952b0c4c17c8ab894fb153429a827a94f70c2c18b8319134129ce2bd857f1d6a237a515c8990996224241ac82b054104460888834943f20ac15249df88ba0eb23abc07f03e1040e0818756937f23dc2368a0693771e7c07a49af887634f24d2c329075a260e2148982932b42e431148e98d5a23a41d6498d876e33524a7c1891293032c3de46478c8e2c624a2c55f0c91250e5d98f5092731534753491b910a0ab442f4823802e208a475c47906f123a60f483770bf23c9a472c54f0839238e1d28e8e8ddb1acc37648e180a6071a46fc82b0759232e16985e10c492316695911d0bc20b6245bc5e10c4522c61cb84811d8d22ae2fb82d31e8521ee355854690e721cc42f48758b22082c006832d0d6242e41d6487385662212434c9751416241c51d8bd91445216e24981cc90b30eb4249882b0399215614883ac90a7069416e828f03112146222872688931c9c2248d72909f22f443382b3115d21362b089829097037439348498fce17f428940099c6a37546dd8e31001235a2423c48d218e12121a5c34b126e11b456b484590f222f45ae88e09087100439fc3fd15910d2e23b834a8cf3066489143c9833a0f2433c873e90831644105800d065a15fc3ed46bf8d7e12ec25f88e0907f442c1984113865a07a4760411182262f940888bf68b7b190c2de483d87d213647a5460d999e1834665483b88661124671483981a2107241bcc6f18f210c4638483582262fb2419c4e71ea60fa2418c449088e38ba21dc43f088210ec71d482f83d20dd2415c5ff0bf6144a235c8e308d520a622c86368ad715ac1d648278c2e18741d648258bc2158430d4823803a042a410c5350bd1207e30c86210759207603d80a89023204440e8e1d0c1e383a40ec60d0c22384a019c0330fa9041e08386f890373acc2c248198d62178440bd0b90c492056047808d10e9204e6738bdb198d20466e78dcb0c16371a407c8b1060e2302004c60d0a2e0022406c55f0c5a1612405c45b072d20263a88cd89007200c3458f428fe714fc8a647ef8fe61fba3e8c7d11979201e0dc8b690a6a0a5c2af8512900b010c68c46df9bee37f468986df1bf1200e2ec86ab0cd520066c28e7509d23c0a3ffc3fb11751ff63e3827a8ff71a2c34086248faf1fe43eb89948ff30c4c18889a68feb151475284de8fe31fc4189831113791fce18991268fe32b6c18e899a8fdf21cc18e88c08fdb305c16f47eb90f60c4418989748fd3232c18988b68fcb042c0c447e38a52457a3f0cdcf0fbf09ac68647dd891a3e723edd0b908c91f66331854c8faf0c74563437388b60dca3eac51911551f4e02285371fa11f463068cc08f9f3cf4314852921711f363e18469122103560bc817f01a91f2e32187b68f9304c425947c78196042a3e2c525006a40ca3e0c7c11b091f0e5398919056629723e0cfc11e951ef629a82428f77099c1288dbe8f7312b43dbc56b076512ae255818c8db312b41d944b591160ff4507441b958622da071c8cb07fa2b9205fc643096900be05f8141005e106c36c80e280931424025804900320b641958fbf0a8e011c17682448f57080c1008ce889630ea425847a189a612fc4d2479b88063a6a3c9c08107611e0608080d48efb026405c477b8162311a32cc2370cb11dde1d490030c7618c23b9c09f04411d8e109856e80a7014c02781888eb3145c745474b85d2062239ec03b081d1c9e393873d1a66110c690473d885610b469447279a5a34f238fc63d0cd91bfe2c78e8f07ea2e42376c5f716c91a760d18d668d332d3c2d585ad0c611a562fa84810c551a1e30081090f42447c0118099026606222a9c6930a7a04541ba40298052154a23cc02908f107a601481e88c6300a4318461b8052186a332c0292185157e014855e8c8b00a489f463980522eaa316c0290cc9189e0148b2e8b9300a47bd45b380521c7a2aec0290f350a0601482808aa300a434c454f805216ca2a6c029217d151e01490c8813700a404d4545805218b2244c029091114d60148f7889f700a47d340d180520342275c0291d550a56014829489d300a477f40478052011a257c0290c71124e0148ef288cb00a4769442980521912207c0291cf1103601486fe875b00a434e4189805206221d0c0290b6626ea1a5c4651271) (ReplayFast.packedGroup 6 0x32c430583930f2d252676f8e670652252427d4147828e01cc0f38147160e400c4a88299825a445460f4147802a08940f390031e92403402480b5016e167c2ce806b00da1d3c5e28f8901ca3fec011814706560624575872104ee3dac14c80850abe18c4250864895d702dc035801500da2f140f3900d0b3a167c05a80490e9e3e2481f80e51ff6051c19581890212400c1498631090e137c5f884a10b4d051e11382dd04ee4004123862703120d840a387f4809302dc0f3859f0b3a089c00a8aeb0af615fc5c590b917ca2fa41fd82d9065629cc40680491dce056a1fdcb070a2a2c6c89086250cce19741fd861a97d300543a786671fa618b25f2c0b715d62e2c45585d917ca39ec606850911912f960f380150afe15ec85c839320352bae5f281e7201a02dc2cf859d1cf62fa4611832b0bee151c2af8aeb025630967ca815295d70cac2a8864915d604b4773815298472fa40f3900317ca40342cf8227002a0b646118c11a26a18925f4c1e72006167c00a8be903ce400c5f2900d002a3044611d0e5183f169c4644c1183ce2f9473d900d016e30366038073807601340394c0784f6359c1234be583ce403405a80b7044e0054035806d0e9e2f147c48be5180e30261958280980f0b640da8627169e3f4a5f2d0030b3e00545f28be98656232e2fb855f11952f9626f80e5201a400c00a8be5036a107431386912002439425b4be581ca167c1399141021639c41c9862297c323e450c89e513a6284407b8bbc97bb30d40ef8dec96bb282c551c6a115452b662608b5d16212b5e56b893715b6454456c4bdb802a2f6634c881692bb257425f89608cb727dc502865b14612f5e7f98e3c97ab157c2f046dba2ce1b6c81a8c04979f30541e983cb20d523ae73181731d9623aa5e6ca3508da241a1a4cb3306922c7a1dcc3d307720f2c6614bc9959613b407d4bc7881a03aa5dfcb1f06fe2ee61e78a448fcb011c3f246dba2ce30147ed86da93731334265897487bb26e41ee4bb7976203ec50083f714051a7e34f8bf297632ec44b684c912e12ec62668d3e93f319ec79f863313f12ebe51d8907141628c451a82cd22252eae3d88f51002e0de25d4c54d0bbd2e8e4058486973b0d9c2434b9999622cbc5348b4120112a961bd8c331bd6379c741851700561f4c6a74a45941a2a9452243fb970e2ccc35d8bcf14360fec17e4b8f80721f525c6cd8903ee32b249dcff5168a0af4162893a968b2d1424a4b778102208c5d181891fee419a5adc03d219d2d668988da2968b0b3c165890e96830f2c1e78caa965f360c0fb8ca4963714ac5be4ae98b224202564d1391401269e57e9167159626ac7c78afa8f43138488746f186520622363c479116201a2344c7a115d2269a343c96b13fe3c848b3444d8d121a6c2d044178a361f4a15ac44d07160e046ec41e795921ac43d385a10d0e2b2435885a10f4e181415a8225155602ac76b841718ca36a4613838b05ce1e0c36386f1008a079a378c02b00cd105e2c581a91d0a005c76386f1090222c420b91408d0f16342c582251556089c05b804d200e3b1c03683932282005434d85e10d0e2312564c2b51696089c58d82df04920b7415a8b2f1dae2b22597c2250ade169c0f18b2f044e2c6c15382b515562d6c1c9839107d2336457f8d790b9d2cbe1138b1b05be092416e82b502122d2c564c227044a2aac2a18b65065602ac5bb895f03da02dc0d08ac9095e0dec4c98e1b1ac2311428d8e9c96370ad42a1822515562cbc58b82a31dae2d046d48d8b16360e4c5a28da49637122c58d4b418a8608945558b2f05463b5c15a82270ade2d6c1c883e919b23db45ac4b2f856a0894555822701562d04287856f1aaa32bc6f98b350a3600c45ac8b2f07161f4a5accdf3044a2aac6aa853716b60dec1c88b531bb5150e3418c088a43398c0b98b9901711136618837f186d0cd62268afa856b425415a8ed7066a163c2c586850d2608940d48e85002e1bc476385211162120431184178a5a105a290c2b5044a0cd42c78e85002e1bc45b9856f03c63b5c3498aab044e2d9416e850f181641645c783e9071e2ea215ac3350b1e16342c582251556089c05b80b5200e01341c983911d8e425434d81a903c615bc74283e919b201fc0c48109118a0ad416e8b8d0b9d0cd684a85431dae2d642d086b10d5a1a2434182251556089c2b785a7066a2e745d582dd15f22aac1c780ab05be2ddc5b282490342264c2aa8b190a42356a5d5c225044e168434186ad0d622d642a1856f0b4e0cd45ce838f1dae2aac60582a30a1e2ea62aa8de8973b15bc0f18ed715560fa466c8b8f054e2be42e74b9988f23cac5cbc50706f12e3e60582a3056a173a19ac1e31dae2aac564833516ca411a2a1d095009a02dc2d086b10d121a0434182251556089c0f1856f16b6169c1c883e919b23db42e78b8d05ba2ddc0bb810905160de41798542971b08140d84b7796ca16ca5accb5916ee3fbc1c58b5496ef3b5c1bd85a10d621a243408683044a2aac113856f0b4e2b245b2850f05ba302c80e84891bd12d96151913705492d8673180b900d2141c7954b2f844e143c16e8b2e96b30dec0268b5b16b200f40394b5b844a15bc2d388c90a0e2c3a5accb5506fe2ea25a9c03916a52d461dd8cd68da32fa45a88c8e869314dc1a4454b807214dc5a943498a96)) (q (ReplayFast.packedGroup 6 0x92405585c311d6068427383491fc61adc8149167228a06fc7984349849209ec6b686db0d6e40a209cc333194e13aa039c5290bbd012602480b5016e079c2cf859d044e0054039834906560e845838e7b0bfa0b7c35c857b0afe29cc41585090c62151431d8139048a0ec40c48e990b4e1be235cc073044e17f416f81e7044a0e841a490031e922c5c5b745fd874239ec58383490656012405a80b703ce167c2ce85f70a8e157c2fe85450c7604e41d881890b4e042437c45fd86920cac0f3859f0bee157c1d08b072006161429487c70c4513e627c85c2874302dc02480b506920cac0f3859f0b3a08941138015074217f42bd857f14e620ac318880d0a8a197431d8f6b0d710b8e17190668bfb0d24039822707420b7c11281e720063d2458b806b0bfa169c1bc45fd872617f2303c4eb165e0f3c65145fd8692079c112856f00e6089c1d082df20063d2458b8b0b19290e860368073016e012405a834906561cf40f3859f0b3a089411380150bee151c2fe857f14e6181c2a2862d0cba18ec1af83631ed6189481583a1054e268453383dd0dbe11245e445fd844e0d240f3859f065617dc2af80730b0a14a41c9914a87f704d4099864887070cac74380230312033c152434980e6079c112822705b23f3c1a48b1b160e3d442e1838307f6143c3c98b8d165e1f6c2fe8ca706fe29122fec59f222a17f431d81e88fb7079c80187c7983e17f605a80b7222a2dbc3c48459031212b431843fb87060d24113807305b2079c2cf859d002a17f42bd857f216a42e4242836d07f517f60f38349044e01cc16c80152006403460f859f21ca30421c1c1e7044a0d245838f5116363f3c113807305b2167c2fe850f07062cba2fed1350c550d261c9834889d7170c5c6854b165d103e273807707ba2014782864e8693089c03982d9016a02dc0f3859f0b3a08941a4850f081e15942b78f511ed601fc4a784e91dde3a9c2c28e670a561e5c6538b20881f02dc0368073016a01241a48793081e143c11382d903ce32545c684eb0afe0d7c0f38227009201cc16c83490a1e02dc03680b50f26103c64a8b8d09d615fc2cf859d002a17f475a8f27075a17e458544eba01a3a9c658860b092a29ec3ef4349844e01cc16c81e7002a3cf431487cf0be215ec5a74073809202d405b81e70b3a0054039857b0afe0d24195882b0a8a18c432e863b0f8e2c1c73d8139031213ac13e828b04f51f1e03983490656079c2bd857f002a20ac318863b0cba167431682250a8a3dac2cf8a731156012405a80b7044e1ae61c9832b06ce0e441d08b0b1b222d6483e90788693079c039859f044a1ae43488fe90f2617641a4866d21062e1c5998bbf16d11e4e0f38fe9044e143c16e8b39173607ec5c0434980da0dec0f386b91fd22da4039857f0c0a0d7c5c38bc306911ae61128fcf03ce01cc2bf857b009202dc2cf859d044e1ae458d8b071cf63d443c9850f05ba2cbc1c18fc50e9a09f21c1c50f044e0b745c682251d2e3d341c185c3177206c23c9c0150bb2265485c8817103e151431d80a3027213ac13d46b983ce089c03986670afe15ec2cf801500da1ae41af83930bf91dde41181888bfb089c16e850f06c6089403581c706f614c405a80b703ce167c2fe8367194e07a457f863d1a9e379c7b58b2f194e2d4a2fec2dd0a2a40ac5bb85fd0eed1ae62ec83931329199e2bf857b0b3e167400a87db1d6a3c9c16e83ad0b6a16ac13b4073809202d405b81e7044e0a64039840d1f5513e60e9908a80e7079c11380490532400c2cf859d002a13e4465866703ce00542cf9003044e012414c84f9119616740b582a703ce00542cf9003044e012414c84f9119601cc73d8b07163602d405b827b05160a3411b81890c62264c09c84a5095a299c23987dd134d13e60f3822500e62c1c7a88e7b201a400c27c8c1e8d6f41f43f844f9802a439488a84f904f501ce0f3822700920a6480180b5016e167c2ce801500d601b403988cb0cce400c8068299002a167c465859d0d6e05ac13d46b78b3e0a2c14682370312157c31881310c9101ce0f3822700920a642cf859d00e60b74333c27d02d714a45d4407380da01ac0f3822700920a6480180b5016e167c2ce801509ce01cc2d3816b028e209413e429986523fa44c98281967a07dc5c1416ba006167c2ce8015028e186430f881f02d6157c13d81890b0a04c41768ed882d7187c24087fc828f38f42af88b680e7403480180150ac643948a0827b0f8e35b4039818906521a4412384b3215d01ce09887928093051c5c581e70afe15ec02480b5016e167c2ce8225044e0054039816b00760a040ac804d1f110a0601d82df0cce03bc14080c71fee399c72d416b8092089c0f382250b3a167c05b80b5028e15ec2bf8b8b00e60b7c00a895102b62c740bb817b02561adc25c86670cc218b473388350d7221242878ca716162cfa039c16b00e625440ad817b0cce4274316827b051a0b720b5c01500d601b43a78bc51f12136c33080e52056008c0428fe91ed618b40c48b571092042a0a3c16b028e02dc73d8c25160e079c801829882d7051c05a80b7002a01ac0368bc51812079c00a874f016e01ac0368bc5207e035c0a38049044e0b7c8068ea7016a01642cf859d0a1e252424a8aeb194e29b452c8913150e05ac07b819716592bae112856f171a) (ReplayFast.packedGroup 6 0x26c318801500d601b41c184c5010a0f8c24b44c582ee0fec2dc82a485033fa414042e5844e0dec0f38015044a16742cf80490b0202dc05a83b50afa026c09982e5092f06441c9847b89de3252172c1e7002a08942ce859f0092160405b80b5044e0ed42be837b013604cc1f1809d09f204e41c9814682cb3e24313414783ce0054112859d0b3e01242c080b7016a04cc035857d044e32543e782d9028e0d9c070413985ba04e2099cf511ed6007409989a506ce1f9204dc015217220ac19982dd013335346e5854b1b8901a60fa8d47184101260f380691e8e079c0248e6300d214ac04d832b0b3e16741128227002a0b940b2857b14e620ac1b185450c6218b47b5865d0c7611ec04c90271aa6125c18582ff062e262a24bc6b70cce0c144be40998b4e0d9c1c79163013111ee1ee819085cb00540d0874f207e054a0b2c1e700d214ac2c285652006012411281650b4e3fcc758416581360cac0f3859f00d214ac2c2855f0c0215942b0859d0a8e0e3c04cd067192901a60f38049044a01a42ce857b013600542bf882b0a8a3dac39e832b0c6218ec11380990c0e02e655585a68133079c0248ed7044a01a42ce857b013600542bf882b0a8a3dac39e832b0c5a18c431d859f14e6089c0558363155640ac2d385c305460a9c04c8a6720ea08040fa85270da2326204cc9c713ea07942e7406983ce012473180992006026c1958227017201a40b2420d846e0bba0b2c0b903ce012476b809901360cac2cf859d044a089c2b98ffd11f228644ff89c5141a065c3518e7d098a1ca450a87050e3a11ec3188ea505ca18bc4f981b903ca3d840b2820c88f7026c30085f703ce02e404c9003044a2cec5d5847b19290b961528ea5045627cc0f282e481730894555809903ce400c02482250b4e1ec45d38f508133026c0248397013208945558b171dae39fc2434099844a01240f38aab072e400c04d82271dae02642d38f6b175612043008b648133079c0248e63044a2aac04d859f044e005424b82df01321fac0d0815301ce03943be4099844e079c00a859f0092026c1128aab092e0b7c76b8e63054e0e5c231832b0ae62cec1528631047209b4317804112a2026405c818b159221a42678aa2892f3b5c153839708c60dec801832b0156186446584810c3e0a946b688eb0342139c59b807722ce212c36d42fd892e40ba04dc1e701363d1c2ec82fd013601240f38225044e00540b98e630742143c15a86350f273a0c605463593fe2834653856f1dc617f417c89f28bb3079c17e857f0af6026c0248227002a0b7416c90b90bb218d4751835b02e609ec00980a30c6118d611382dd03ce0bf42bd80150afe42e40f38049044a0bf42ce85451ed61cf42bf809b0b3e089c0b98631101a18ec3038e830e7a170c5e78a448c0f27cc4ff89c50c6a285217ec1e70092026c2cf82fd0a560d6c2c28173001e158c2a9855e85fb079c02482252006072417e8c0b0136089c0b986071ffa1cf43f587b103422d82303ca1913fe283454f8313194e15bc303473d8e7a3ff217ec04902e60bf239ec1f51b390bf611382d905ba079c801809b0092167c2ce80150d720bf42958ea306b61614731827b002615942b082f50ab91a1e50c831313fd173613d840f9ada1e7a17ec1e7044e0b7400a859f20060b6435c840f08c6012473182a7044a072404d873d05fa01a63f581a10b9a01a217ecffd0d0e173417e473d80921b7e81486cd84020c0a207c1e70092089c16c82dd044a400c0e4809b081d1ae630b8bd4881f079c731859f044a089c86e86230d16103c13682f31ed6325407085a7a0ee40a2207ce6312a209ec6b6879f0fe23ff48148a108137026c024817282bb0bb406782468137012404d815d081e169a35bca6107ee298a333c2f9062225ea2fecca303ee36022dac3ad1092121a207c1e70b3e0894113801501560e3c55583a11816143c207836703d2419c32e8aa48b4f057404d804903ce08941138015072e2aac60583a10a1e2e74207c57f0af6167c2ce80150cce3ad479383ad0b6a15343f38bc11cce2eac4e789d113860be478943a18afe15ec2cf90b5102e19740f4415d83ce057429585850ac6169c2cf855f0092026c11290030392302c1c78bd70a5616142b285551929057635b804903ce0e5c231809b044a400c0e48c0b201a167c2ce8227002a1ae475383a108b217f43fa815d0e9e1fac20746b98d6e143c02481e7072e026c11290030392302c806837b0b3e16741d084590abe18c42c2852904ee09f406382470fea0bac5cc43a183ce012411290030392089c1d046b78092079c04d82252006072411381b507432eac1d045fd8cca399c47989cf13b227444f082f91f450e8660588eb0342139c3f58bb1032306446c9409b8092079c2cf859d044a089c00a82a705ba0b6404d857b0afe176433390b9132a0d8c318862d08c618ec55580150e9e2edc1ee8c148137089c16c82dd03ce089400a9003013615942f091411755026e112822705b20b740f390030d9a167c2ce83a10a5616142b0855f104e207c2fa81e7200614ac2c285630b4e0de402a80190ac24034024859f0b3a089c00a85731cc623ac64a82f50136062c4c98247205209ec5e689bf207e02fc02189f88743089411382d905ba079c80186cd201a1814153837b00920e5c240861f08c6))))) (q (q (q (ReplayFast.packedGroup 6 0x75e0ed81cf1825068685a85f31e85066e2c5858d0bc20cc20b9cb69092505a6356901b01da16842f98f26827b16843d386f2821b128426f40bf95562daa05cc3e1202d02de0cb8322816b2b1449882cb128d027628b87d280d734046644049987637140868d1280772d9416e402f83ce00ec731806b005e01242c08583044a089c555809d07ca3f243f581690b4d02761128aab03ce00ec0b9806b005e01242c18227013a1ec45b081a10d9a1faa04ec73d0b4e1a1a01dc1e7009200bc2be8225161e02d405b806b005e079c024857d0b0616741128227009a2aac83b87eb00760f8c04e8553027a066c5cf406b805e079c02485810b06089403583e50172398c7e480bf02d33a547a840bfa116064405f810703be04ca05fc38b026502e60f3804900d600bc2c08f1680d708940f3806b009202fc1f3856f0b0600bc7fe8e631f92064405c81079432134c4b540bf83ce01ac7fe8e63050200bc024859f0b3a089411384b9013a160c00a8573155640a44ff89c5141e2864351858902d227cc274860303d218bc0cf867a810b35340e98dca80d70894555804d016e079c0248583044e02141f3856f2116170c0c8803b020e01ac0eb84ef017d041e112804903ce0f9c2b78191009a02d405b8281005e15f42cf8ecf075220bc36c837308f500ee00a815902b600ec7c44085844a079c01780490afa2c3c83d804903ce160c2be802f016e02d41f1859d013a0134140859f105e0894587813d15560ed404284a509c1021684588c90a6200540c48085020e0dfc01284f90fa904f64648509002a1364324812b09f602144a8803b020d00be1128aab005d04ce5f781f7183902fe055908715b2408a019c20103ea325a017c1e7044e01242c180330b0215f42cf859d044a00541f2874f07c22d6c01787eb13261fc460a8f09015712ec395402f87c20f9400a874f06a22d6c73180ab2052142400a874f05320e3c0f48367017e3d4409c801d083a03ac0708d171c1a36cc7038cb91c06095c217802e817f038464a40ab802a144c05f84e91ed6264c2d3819100d701ac04dcfad12e101ae25d84cb147100ce1bd81e7009216042be8583076a167c2ce8225044e005403581731dae0e5c2318aab013620ac1528631054614d4301853106ce04e42d380ab0e9e1fac01940ab83ce089409c85a7002a01240b9859d0b3e14d43018e630b06089c2b984b902661fac26c8951024a04f4136907d01560c64518413985d63daa099c5310c5e0ed4814822d1db60bac019d07b21161f54019802d209d02ae4ee89e10f6a274204dc22503ce01ac555837b009216042be85830b3e089c09983e70ade04e4284853106ce026c00a874f0b4e1fac1cb846302e60dec1da80ab07060a9c30f82d907363f8c1a443838c0a169c5ed824920120e0c6ff439b8c0a118c15382d922ce09248a2900907070e6c61d4139844a01240f3813307ce15bc2c18227002a1d3c0358aab0b4e1fac0c8839708c605cc1bd85810afa167c2ce85130a9a026c40b82a7103e2cdc8b38643097626747d18a38826708940f3806b072e398c0b980490b06167c2ce8227013a04cc284853d06ce07a409c83fb0fd6068426c8951090e14841c18eda87f7027455585a71ed6148475289008273079c2cf806b02e604cc0f4862f044a2aac1b385310a120e5c231837b0092160c1da82270ae640a41168edb0272143c16e8dcb171e371209cc1e70ae6089c2ce85830c5e08b404e84b91cc604e4270818b12a214841c1c2ef0bd204f43fd422d8972136482881399e0a2d72099c22503ce01ac55583971cc605cc1bd80490b0215f42c1859f0b3a005428984e91ed6026c2f884810c6223ac3218900813701241da82270a1e0b74275406b844a2aac035406d8a120fec2528023025e3b6a035c06d00d602d405b81e7009216042be85830b3e08941138015013604cc195882b070618c42628189021204e42b78f6b07ce190417584b9053e0a9c1c9822d092e1fac8338bc5175e035c18988f72092281a24bcb0b05cb080467381d3190908ce100906a845b079c2c0857d002a20ac24c414794f625f41898984827304cc19580b5016e079c02485830afa160400a882b0c6201ac0368383098a062404d837b076a089c04283e30e9e264c53d87eb05de0a2c11b839309d61f3c5a24133813601b403580b5016e0dec0f380490b060ed41138015026605ec1948b691fd22e1c14c8a950e9e0f8c042802301ca0b6435d8b331ebe2c7a099c09b00da01ac05a80b706f6079c02485810afa160c1da859f0b3a08941138015045a18c409982e507c6027411981390fd6051c5e28f890902189a172c1e70b0215f42c18227002a0f9c3a789930c82402c4d2836306ce1edc00e83fb0fc908ce0f38015044a16742cf80490b0202dc05a8227076a15f41bd822d026641dc04d422d816a02dc00a868b109242e419982dd09d63d4403f8776813701b403580b5016e0dec0f380490b0215f42c183b50b3e0894113801501360a0431882e50706007426281890212125c2b78f6b07ce1904175822d053e0e4c119849905be419c12490908933160c24c4233853e3dac170827f20da126416f82490ec21cd4388823303a6382c0608db68467352c6ac85a9046512661698498892f079c14082e5016a02dc02485830afa089c1da858106f6) (q (ReplayFast.packedGroup 6 0xb94249823301c10b9621f82e5201110fe070843f084a41bc67d434da122199c21f84251a29067e1da819f0da20d34249c201198d0d36172834c869705ec0a9419f876a15cc1bd90910696067c18f86b882271e940268b5b07262ecc11486b10b3a29f420e801502d20924741806f004a0dec8b1827b0c4617342f982470226180c110849305d212cc25c866317921b443db808d198e0b9429946d186960c4c35ccebd1619198e30286628ccf37fc68986b71aad198e5e486670cc641b2333c4011121198e6b183cf0f5a169465b45cf8d620d9c35c90dc844f1ac42fb82d3044e151c8b185830b5a2d3a060cdb1018237e22d7cdf7077a32ca287c991133d136e331865d0fc912a683581d3077a388a207c35307e90fc609e83e880f301e401787a517660b7c16e839316b608a42c8829d081e09bc1f8849b07d21a341f684a9176a43f427044a99616361464a449b8b3e16045d443f187260d9c1b0879d16d616bc20f83f10c0643a2207c079005e08a42c8829d076a01347858bb305be092416e839316b60dec6a9827b051a08ec11b849b081e2c2c84887f102b6136425483e91b0a3df41f98220895315f4324863089370d9c3ce86031142126c1f4447b961a12fc58443f187da173c88743cd82ee43da03cc04d005e3c2c16f824905ba0e4c5ad837b0452164403c826f079a2dac58583f10cce1eac84843f18b3e14a453e822d175217fc39f43cd87e201e401782290b2201343d2801505ba0e4c5ad821910a61fcc10983cd005e06941b0879d0b5e11ec20f850f220612a41e0872687e30b7c03c826f005e08a42c8804d1e16092416e839316b60dec0ad83f116d62c2c26d85a10cce1ab47358ae52121136e2cf8a7d1ff5124e88a900307ea2fc21f8c04d005e3c2c03c82290f4a005416e839316b6084c24983cd8c6e2c2c1e683f50cce167c1f8449382b60d843ce8b930b5e3fec66c8726879b2bfc64a4079805e08a42c8804d1e162ecc16f839316b60a9c02c80791b5a21041e68b0b0b9a1ff48988848879b00bc16f824905ba0dec153836706c20424300816316ca143c26d868d15860f3424944db805e00541fd851500d6124e3688493212101e601782290b22013478587a517660e4c5ad884109b6212c0b7817f1ace08846c28079172e07c2425cb0b005e0b741538163083a1e7c0ad84b91792212620087b689b700bc16e836102121e743008b6b02c62d94450815b168e136c24e863119b21b343ae86d1157a4222420c02f009a3c2c3f647fd95ee25346858afa879b199c1e688da8e4f1b446d2450f86ce139c356873f0b4111267208aaa857712543fe8495139a0aec47940cb8196143a217c4490e4e111c21742a991ea0aa447b47fd859e1ff2378c9d3058e23e22b5c2c313c512ae2b586f08757159c1d5447b895611ea378c913059229b2120cdaf0b62033e06780cb0de2090241ac567076120c61558926905f3fd415689ec904b0b0c15e82ab1239208e35586248d1f29c448b82c913b115ae16182bd1265159e2b3856a8c0f03ec53843f18a8218dc87283f10a99154e2a9868f0c0e29aa160c93b0582208c1668bca904744ac50448178a8e216a2cac0ed0b2a0dca404c31d062229da402c54705b1200e15e82c3126d1ff615c890c87770f541dd8cd48fbb00e43ee47e78d5619b23f2c32b11bd1f7e355899489b7136c0ad47dd806200d463746238d161a04311449b89360fb23edc42b1c950ace47e89e90566280a3e3c315155913e627c905e86e71aac1b947b781f622f23dac27d1dd209d205ac0b520d11e960098ef8844f1ac419590ff0bee151c169822722951df600a8bc48533158c14c476f888220c23a7c57b108112c60c987a4826b04d4258471f8d5e1c7a301c0150c0505762dc815c8e7f15fc2bd80150a2505ce0dc81728e6b00bc114472b831e3632394c3b719b51c8e095876e825f04bc5d246db83b22c5208ec0150239173e00a85410c6e173c20986028db30fd455546d18da20ff4579847f12951b46432847f11a91b3639f88b88d7735941de8c808d6f14dc391467b859e22fa132c26504ce344233ac3b51011199e7238e33079e33a231ac4370c69195657783fd119d10ee32a843b1a4919567178e35088e348a31ac43d135d13e675084f88c0f0b2448843b987a60f2c659406b877201aa217c42f10a238b22f4cf6d1591176628380171d61173e1c98bde8b130b2c16489588aa71a3c4e9452195b60c6c4cd44a5968212941e98ca48a1f033c0c444f992660ac449044eb91ce259415f896889d325ac50c831513fd13163588624894316c41794493931e124a24cc4a1093112965a08dd6894327c418a82fb13f912664ba896712d10c7e3518655063d125e17d8ab889272abc4cb8309159d11266b984491e3a1c9a0e1cfa9038511ee06886388387070c26584cd136501ae0358d0113190fee2bf86ad1e4e3ad43f3439b9e2a0eb21c1c849075901c6184807086e742e44ca865d0759014e0298eb082f704b40bd41a18342200a1adc0e501ce008a1a4caab0647416c0ef8d7682f705ec0c6812b12890a6629583e10b0a0d6c31d801122290a0607c8199172a036c33a8fc284af095c0ee81db1885095e6e581df185d021604281dd039e357a116c631044f157c294865d0b0908962be858117b1079e6f381df1865) (ReplayFast.packedGroup 6 0x75c26383010e6a082c324905706662c5c19185910bfe088414c868305460a7c37c82370da10a662c885ff04422c5c00a854b0a5615943f2882b05320a8c1fa86f88c9302d4324430184921ad42e583230602088c35a854b005e32543d8879a8a9700bc3d3879a86030c8c017888b12d6022c6738c8506022fda263c1d701c2152c39a820b098d152e35a82230b960c8c2a58813005e1e6c0fb87a70f621cca2a5c02f111625ac200808b19ce32142a58cc6814f029c11046499866353c82b8de70a361b6a263c323005e131c05a84030bb3217c44b82cd1111131e6198d4f20ae379c88686da83af007c12480e1098e176419987350b220e5c0eb85ff04421cd42c88333005e005447785cd0e4214ac2b283411b0a20ac00883f505461d742c183e5093639dc81845d9803e0e5c07085d90a56167411186b5002a23bc64a833d1ed615940b687170a2614f40f485450272161424d82768bff2c5c0bf8ec10bfe0a8a2ecc0e10b99131e1bd8c331a9e40946f383018a3603cc29b8fb083ab0c0483081e103aa321a070c0e1098e2c2a2e2c21308961cd432c81ed0bb207aa263c0e1002a19242e2870f098e16742cf852b08e60d9c74188071d311c3e1098e250895192600f80e10aee442423480150c92389474c8b6d0c0207142c8870f0b3e29cc4038631072e0e642538ed88e1f03842bb86491c4a084c263c555098e362a324ce830b8b03842bbcc0b0aa9147e3248afe81c33cf42fa85f70f260382237c31305f224ba229c46116151146776816d1dc5112e109870e85ef003c86c42e390560a7a163cc19039e076c1028be6857b41d483d4133840204ca157c5190a3e37ca01bc02d006e30020f3cca51b8a081c6ed411196462c9c3d540dd8db218da00fc01f022203740f382c105860c8a06ec11101ba00bc00f82bd10be23cc482819d0d4a0e5c228834511fe1714157825f08950abe16084cb099a0abc58042c384462aaa088c0dd003e0af4088847505860ff4585836112ad0b0e01788668223037400f8495035a241206ec01f01ba3fd401782bd02220b1c44182c31fea00bc163888305760e5c16086b5002a0d3c1fe822313ae163c1b187a70afa2d0a088c2bd003e03747fa802f112e0444161c401218104460178ff5112e1254417839705821ad400a834f07fa289c2c783630f4e0f842be83f51685037615e801f02220b0c6198de703be146c015802f06f60e5c17188830fa6114c6a7910905ee343c06e889088a700bc44987d308a6353c3af8aab0e62088c856888885c702c465442c39866379c0ef8495005e225c1fe8401144e28842c78361053a28cc5178b671475044600f81110586007c15e839705c6302c88490eb05ee11bc60d411185823fd48338111055a088c712456b960a399a228c7970587007c2aa42afa292239a156c2ad120a0abc47a42ad858e20ba088d1250929007e2b58629223a0b0c30282bd06f600bc79e85f10be617dc3e1801f13aa23cc441808d055a3f5c22889e1229201dc08844518aee1edc18e836f12c90ab66f38c3305ce3dc4079401fa23a3cf42f885f30f8617dc017856b0c5216fc76e82c30f2e0aa448d801f0f5a452447f88fb00ee239c04680df18e5007e017891b033a0aa400f831706320dbc4ba401f803e241c47d8577099e114200fc2ad13de279c2bb801e8f87180c86f47b7833216fc22884cb13b11eb643d82a9229201dc156898904ba345a2b5c2bd058606d407042a98ad60aa2378c2171d090ac641286f1121e0ac448646f185920adc52a44c783b6309a237c1f504ad0b0e79e85f70f250aae3db846f05560b0c48f42c5805e228a15ec2bd058a131c2398841005e1ff415e84c7058a11cc42086f1005e2122378c02f058e154e2018896858b0af426386f11fea251c1628910898f2a8415ec553057a1e5c79e85f5142606b426347258bea3cf22a9c2bd20ae0af41c48387186d11a61938724857b20c44208831057a154c87f87c30f6d0af6418911d1dba0af423486b10f5a3cf2234c6b321fe18ac2fa8468857b0aac16182bd0f86458448e47c38d6643fc31585f50f8521060ed9152906320c401787fd005e2104424c40310bd210676e911d108215ac3588546908343fc201891a9063154c4e988f9055a43fc4f247fd8806220a378c6f1142d1f3647c8477142111be47c82ad13c911a62378469123111be23782b714b91f0e16182ab123e11a449247b794ae244415b89d28f5b151c2fa87ac8197032c12247ad8f8611bc3e647ab994608146e6475b9fea0b144184727985e08045f6450f8a1e2ad41848adc8a4345a42908a7080f301e4392c32d0e690d3630e854d069918d631a843a8da336141fa46bb9f1a386a03cc0790a6700bc03a443f99fe10fc29946b9860e2a8a331c75b0cc5199e20083f71175198e6668e3907aa3322324c40108d5173e58585cd8f563842299ccf919fd12ce524889a89531c9445e4493a12a2d2a21fd07121250b9606f80dd11d9044e64d85a080f300bc03c82e50c3a044c114cee504510d36324882685cb044c03c839318cd08ce432846d11a1089e46e886708da1eda089c02f0225067e25486ba82d303dc7dc4113809a3c2c3d2801500f218141c98b5b06f60a9c358859d044e3a0c16c824914fa05a42e7841d022616fc30b8827045a18bc1da819f069a))) (q (q (ReplayFast.packedGroup 6 0x4e4024c049005a00040cd83b50d62172c27384a48337302c39a844d041637146178dcb070a1462024c001002a01240cd81d588d20e820cdc001027201220bfc0150b16163441f4049805a0124605844d04e901260008015064e01241d0813981761fec56140bb8d6200542e885d71dd5012600086b10b96302c13a85ff00920c64511404980021ac405d8625066217c42f98603009102ee00086b10b960c9c03b86990446302c13a802f0092163c15a82c703f9012686f8000805b00b4000824922ae1ac42fb862504e222ac73f816f067a08dc6058015033605dc0bf8153093218ac58b848506f6176c2a384750e6a0a5459b856d009220641da900321bd00b62348139005a182405d80010d6218942f985f10c0613e40178c0b080214c205dc0010d6218a439a8847056a082c28c80010d6218942f985f10c06431c017801503423b04605827704fa07543ae80c70fd60d940858e70805b182400086b103b2000401780150272174c304802d181615f430187cf056612141b680ba85670d8c01780ba83b308b430a801e81770acc1fe8530805b182415a8139000200bc00a81a10d6211d460580bb03b2185411683b504ea00b43f440bb9816182415a8001027200bc00a81a10d6211d41cb8615045a0ed40168a2b01750af646083fd15a909d66e58dc5185e0e143c9413980021ac4111833d02da182409c90c70c4a1fec2f885f30cce2eac17a41d5856a12940ea41398c12302c000802f002a066c294801f0c36158440c8139090a0db424d4139800200540cd801f0c361ac430a822d076a42dc111837b049204e480482bc82733d4409c833f04e90c06180896d01162232304c0010b6b00540cd90de8a6321cc4444515833a382225ac889225a22620ecc2b51baa32a41e781d8805b0ad401640018002123400f449b8f3612d20eac02f005a223205dc02f005a03ec44440378802220a000c001072e00dc0ea4071944625b403889f481330d8c3ae4037800202ec1cb859f0b3a11a42438c0b005e2c5c1b0809906661ed42e5875d0b0200da0fdc3fd1331079e4b7831d1451029e7618514805b029c01680b118623d7c6074099802a0d9c1fd402d97da3294016809918f9029e61b80b1195900de2c1833f006d027e1b3884d0705026629b8716806f15f400a836106ce0e0c3d0863f0c05000623480bb072e167c2ce837b002a00041da8ca7094a158c30480370132302c017809f0e6a19d410587330a31027e01782230b9615bc18085fd03ea322a01bc469072e167c2ce8015006e02662bf86610b6900de3f18469072e09dc13e84e7018e121c1b7815101ce202c39a809f0311000605d859f0b3a0dec0f38c0b0132000424d80a70e69000604c8c0b08d2167c2ce802f127200dc39a820b0e661c9c00080b1113100de234859f0b3a088c19e85cb02de302c04c85ff1cce14d401b8603062e25b201bcc0b0a6214f40f482a302721ef40638e65006e07ec38b45ff8e4227820f3c37b0176167c2ce81e709361cd410585191816029e2c180a714020c444b6449b8b3e0cf40b685cb0446160c0178c0b01321d7483987b11dc5079e1bd85ff0e6a082c28c849b1816079a24dc0bb0b0215f423483970b3e167400a848709360d9c1c182770b72180a2ffc0bb0b3e088c19e85cb02da17fa38bccad0faa32922ffc37b1816026438b85ff12da0c74511471781323dac2e19075171a14dc5c745ff872e1c5c2ff475b8fb21974342c1e90e7d14666e58dc50a321d6a33ac401113117fe5ce8602889b1ccc505830b13c1029e017857b0afe160c3ae8363014e20041fa41e794020c4c51141d583ce0ab2000c1d5195a000465242af901e0c4c3d541e7962e121a05dc269005e08a439a8685017608842ff83331b1502ee1348735041600bc11486ad072e0dec10a844d1d8619d40f38f6d0175079e41e83ec8177079c05d82af0eb6081c0ea8cad0003000463e444d889a11d40178abf034a19d43d68f6d213206943d685e920aa417410381d48f5b0e5c1f48d851e9643f41748ba3031109a611186b50f4e1eb212ac25504d2341a3d6c02f09260b1e2b783e9058d1eae46082f9116907f601b81fd0f5500de6c48d83006e350a3d5cdf31bb6355401bc0371e191e4e6e58c2f1b8a35340168f0c8eb7372c61786db1a991c3e38788908e670c6418989d08e6303ec50242bb833a064c42e42ad855a1d6c15d4049a0120122163c2c70eb91c8618e89648e1f0ff4512447588c6007a237c46f127a0c1c4944335866a11dc23a89528e0337640ef8c308df337946f0467b8df20b2433d46f990c60b2c43546cd8b1224d2333c2771ffe09f2156c2ad05750ac633386cc830f003c1bb4183830e060a154c2b105523f5a368c64309c119ce23a8494881b02a4206450f8ce611fc28746738ce623c449e82fb125d143e4c8850e8c931924047808d10f119264d5808b119d014e0b98052817732bc6ed8df31aaa02ec61c45598d6a1e9a2a5c52d1fd90b1e1638110898f2fb40ef8cac87033d4464a4301811e023443640bb815e1564380808d0175075e2cd80a681c30a64506401f81c200540eb8f3d003e44ec85c819b0d6216842b28c94853f0a7c62d837f18950a7e1c583811c6107666198d4f1bce32a46ea81d91ebd075e070801f03ae171464a42998802222a0ebc0e1003e) (ReplayFast.packedGroup 6 0x12e42c0857d05a23a0c35a8327072e118c2b9801504f60ce42ce849d0d72121c07280e7029e0d844058383013e01ec31785a70c661b440ce907d07fa2a8c51446d19132217c44b8a9111091ae61938397002a1ae2319c0f513ee18cc51846b9890e0d9c36883828c67066431986b88f5f0c74551417b85a21ad41cb9003201a0ce42ce87d90f5e121c22c817b02b11ebe7418397090e0d8422a875d0f5e2f3c3048c15060605144d547d98672139c80682d11d060c9c1cb80150fc20394073814f090e0d84405807b0b4e1d723ddc5a720cd1ee660a830320520e240a2897b060e261233cc89910be220c33c889089a32a2c2688b028dcf1b9c5b184bd153109d65668fed04e90fde1fb840111b1134654584d11381133e2678a8109962a1a267c4c9099e2a4a3d6c0f91f711dce3d684e0843b087440e46c7a172131231ac6f70aae0b9c2c4c2f50b1114660ed81dd18bd035611080d50ee509763dd825d0fb11036555800087af0f5c74f40eb867e103407544b7896e14622b5c4bd099e2c42285c56b04c901b6285806c8ad30cac40343d188c618d21ddc3d10775087e2b4821e8d3702043dc43c189720f022f4c69b0d8d145e86685e885570aac5f041038a06040a203c517080d01b6283806c900f1ab453948018356201a140c46d0501068600a81a0815702ac8114653912221b4329885e8f573dd40ac81290681166e2cd83650f55183e308860f040233ca15dc2bb212d1ff61c783e68f5f40a412b80570f5d1fa601985c518291f963db842d070d1e061b484551f12008c11c80e50f0119ee3e88ca28aa30c9c822871f0d5e1542210c981063a2a4a185cf8902b1020e04183e681e3004407842ff86160bfc18c8ab6810736140418fc1214e0d94011423f811604b618e8cba824f055c093812d0841031e063823e8c5739a46ee423f94ea19ec11f40a7867e029a304c62b0c110efe100907503ea0efc64847e19c42301a0bec17d0759103e20781d68fb70a540ef8c04894b228420c841f16d6086406842bb83320aea1ecc08d10dd087e10f8b90832312941ec403380660642339c6730d9b1b3448b47d984c23862132c25f04ca1f821e2c6830789113e4308401089d1f5681387c7872e013478547bb9cda372212fc25f04ba098468f453183863c1212dc531189907f60fe825a87b72254443888501fe224a17dc3db10e222d417d887e8f6f30f40588cb68ef732ec0588c408b273b0431b8220830b061434d8e8e870f1dec66041818cee06047f58386881716ec069840b0b263a3a194c329109a207a3dac329047d1eb609882748f57008c20588e28f3714f47c540c5818a056a028c05101511e4e1958535152e3a3a377c05f0ddd1cce4dc809a8e530da43be47219476134c4b94717946212fc51646cd88fe12521e1cdfd078638120b2c0e702c919de8588382893b153c24e40ef84da43f2062c0ef018a0562322cd6d0bb609ea2d7ca1f05b9125e22a863686fb05e40b88152853f0df414f430985160a34176818d03110b8633b84970f8e0b84184867688bf442422f443d920e12fc481440b8142102a1dbc6831775060e0c18322871319148144387878a1182128c3870b5e099c1284387879e0edc21e437d87120df41c38c4e8d3f0cac10c828f0d2f05440a7818884a309443dd87291b79067e0cf83cf076e1a7a24ecefd093a277c2ed467f9d06072c3f2443d8e523342212c425087909666d882591c0119ee2dc8fa485db062417680ca8ceb3a1c15246678c76450a293c5270a4a146c71f464584a2099c61681df1b8518fe60a862b8a62077c17a4609989a077c2c445db8a9e3bc22ecc41d16e220e217ace550bb1057e17a815e8bb338ac2168e3e892f125c56345899cc238dc2188e4c8a8f32d470c453198ae31242168c508a332a4c25f8a8e87b32a3c25e8a80878f0f1c1ec8df685eb45b428c844305e914668b687db1c6912de25d84cb1531129626484bb150511ee56b847b1e6a318c33f44379282284402f88c6884b109421b84391c01109670984431bf50bc680588a105e1057e724815f1c761094728443d9c1a386421e8dfc85e30bc417785b7165508c611882dc88af287489987308043115c010442b84a21eec133842b1b7911d616b807888af099c1288dc0878b1a2c34986970705033e067824287433a0c0eb438585a201e217ac42d1c4d0b360f48512858f34ac3de914e856b125448a82cd14dd0ace2c48ad3059e1b3214acd411e3634bc2188d2682fb15b4175817d0ab909d632184b684d329a45bc8494806f00dc4ea4263906e20ec6628cce849f02c43e9422d88062232112caa707fa22b20fec1fd04c6093c68441fd9a3e09346dc407b88f2062403d802283b3275c1fe8882817b02f40fd419b902a0f120b6c3291f820eaa089c67b0bb1012622b8644805b0c9c34c4001805a0004358804922ae39fc2fb81010c4a3aa42d8817f169e000402486b11cfe041458b811280e31ac401782288093012401680010d6211d400a8c0b05520c9c111801f067a172c0b681d90ae616741d081fd03361fec11282f500e2199473384e70bfe27842678190844b00bc3d8875c83fb0054154832707421ac411241d9805a012413482a882ff05fc2a2419b8d621854116413993aa279c47d8a2301ee2ef450e40498002005402481d50002)) (q (ReplayFast.packedGroup 6 0x12e409287db044e0a9c303914f051240a455982eb07fa03ec0eb8ad08053010c1cb862101ca3f5430c855f09020a9c1bd82d51d0600a404180cd0e3201dc30282230b3a3d442ed80c722aa046401080a705ea0b9c215878304b21cec1e58760814f118c2b98093014d04660b289d8819b01dc0d1871901ae157c25c814f08f2189c79580c7013615cc23184b922aa18cc1118631015204941f98251027213641ed907d0f6e0e1c218825881372784479904913b5020e03b81a30e3201b481482230b3a3d442ed80c70c7e0e2408c406d829e11e43138f2b0b4d00a602183970c32120423180e51faa0dec03681270672088c318859d0c5e04bc1b187b1013610bc0148d6d0f86020a04dc573019a056c04d412f8e1e10bc01485d8824f0b547418fd50972149c2b986310c5e0494066829519fe3014732824f04c503364ec80f51462066418c8aa280db010c16a8e83072e18840728fd50c32157c240833900da054460a80150c6216742c080cd085e055c1b187c30c8616e41c484b6819b00a46b68127083a1ee4066812e82af40a40b18389062e0c640ae81571379058e54483fd1151054660a815b038501b67419029044601b4318414d8f62169a036c04105fa2eac79581ef06d601b43bb40e580860b5c03c8397090218841bd814d02a20b4c74184630492181415380150b0615fc0b187e7208a1a4431e8eb50bb60d8c072816522510396814863f0562039417c8a9d02d224b20b1c57f0b06010c1698e83072e186400a816308d2167404c846482c7160c60a84690c6218ec0ad83dc82a3010c16982d700f20e5c240862106f6053430c84630492181415384690e6a16740a8816301ae176c0b2816b91fe1cc422b870f0f4611ea0b2c52704b600ac31a81b682c7167439a846904f619140be842f07421c3a0a8c04305ae01e41cb837b08c6120431082d31d0605342ce8469103e1cd430c82a7182a054406b85db205218240b1836307420fd46c284670c821f0c207416389520c4c072896100be13c476641519d06167439a846900f209ec322902902fa0574304822102e21b043f8414d85ae0534330857b0afe21d439a414d85a6188430c82d709723a0c23180790ae60a9c00a8527029a11a439a86310e62082c317812502c6054425c8dad01f605ea0b1c29519fe1b6c602414d80f21674741873508d20054814814d02c6054685d814f02a211e40b2416389c23a944c9414d9d0611a413d817d0b4d010e2ce8042820b1a4c5b582a5020a326a021c59f08d2010c3ad804308d2167c0b540c181f60532021c59d0182058c02183930f8e11a42bf857b002a01e45d987a505b6088c7a8882b02ea18b42a840c180860054060859d0af615fc356818188d219da0b6c4690705058e0b187c7008615fc2bd86ad002a09ec0b6859d030105b60b187c7072e09ec1c2804d00861ab464d879b0a8a11a43d2855c82c7010c356859d08d215ec2bf80150cee121a09ac9b707fa21fa021c1350f8e05b402182de8107453c26780328087020c1118943067204d42ce859f08d21f1c0b68bb30f4a0b6c0ba828d0c62010c29a834b1d26058a021d00d048a0d2c805804282eb453c05f8283192905b6041838505ba020c13d8385064e1ad45d987a5067216741118f510aba14d48058c070086058e30183630f4104d61c98082808713940218032823322a4549830707fa299454487b122a9039645788dd1f423cd2053ca31145a12fc319408381060b7c05381a30d6a0c9c16d859d04462aac07280c10c020d84405836916d61c641d680a90a6a0bb2072c08305be1ad40538223155616740d1832705b603043008b6b0a6a0d2a060c487072d029e041807701060b7c35a82db072e118c2b980a7090e18041b3836108aa030435a83270c060b0c5b5859d0a69030621781c301820a2460a84d50c6605b403540c1a29e0fdc54040a7872e005402084e70b020f8c24e409f862e0c644ba4083872e118c153837b002a092404f82dd04fe0cac0b180a70476035c13680e501ce149c1188487051e2aac02b854106c211543c090bb1f1206240c58517076a180c0418135047a046430481bf036e402437a871120fa030208cc1190e2e196a08cc11909521b44197895d0d7e1cb402f8b24823305d43f486bf00be0464371872d07fa3cd456845178a2e1d7430486548a2f0fdc304875c8477058c0ad80a782c6027c16e82a7002a08ec136833f072e121c3008367014e16042de8602814f0e5c243845508c6029c03589a70c12145a35ccced03be2fe211dc09f072e1ae439482dd090e08c41b3823b0c051ca604f8c168b7b0d842de910e8d73058c04f82dd072e354c0e1848706c230543ae417b94161ebc4b44163813e0b741cb817b0d72121c1b3880b0c06058c11d8aab0d3e09ea368c77909511ae600a817b0b020f8c1cb86b904da010424e46b9813e05ec00a839705ba16042be882b0462121c27085410b7a180a0bdc09f054e12e41cb8463090e0d8407d82b0813f05ec04f826d0d6a0c9c1cb848706ce180c2ce8a7c813f027c1cb80150d7242a40d1848706d20c2a35cc09f02f609ec2c0857d064e0e5c00a83e7090e0cfc1b38361078a1f2c318409f872e027c13680410d72121c0d187288d7305ec04f826d00820f8c2c08397002a1276243836706d211543b9409f82f6) (ReplayFast.packedGroup 6 0x32fc0a08e1682a7068c0a943c388761dbc1e884451cb90ee6017806e87630f1c1e140e581ca459204ec38b01390e6e6368d1b013a33da1c4c35321fa3612143c4730645053e1be814e842303dc0dd809500be02cc36986cf0e2a1c14143867d04210e1e1ea8b50820714340814385805e250a074c0e910410e0e264856a8333132c0cc404f809e1e5210ec04f043906e600a81b916d21ab41cd43818a7217a2196c32d0b290cae19584a486ff068c3d5434d8bf61e4a0d3c1a70cfd06a629f845e80930124472407b835201ea081c51102050cde350833686170054185434b8356102a1a3c6ad0eb50cbe29484da858b29e41fe82c48333066423b8e08861b042416e423b8476282c4f0830d12e90c9e1e290b909150c6e0b48f6d115613e2187c02f029600bc461807504461ec40994309861241d40fa820106fe3262184d08b06fe41ea147c4351e89062e2458aed02d502e629580b8830b11a479582130dba112c39a807f051e062a0bac58f0d62438401485810afa0f841f290b90ffa0d8c0c2817522c626941a642ff9a260dfc68d42e185f6100c17041158b2e04541b1807485fb0ff451342f983de0bd6111807885df31e41008d1e85db163c24442eb8a6e0f5a0aec01502b90276058809c85d3100c45342cd9d32200458b42cb859618ac6f842cb8596378c2188dd6859739a42168dd284431cd42c88220858f37141008ca4852b080c65e42918eae054a146c2ff12460c1c1898a5e8273073c0ee8138818f04ac06382ee819f14d40674289851208141018c7e826304c420f42899ac208046444285850a2e144b2428581b22f4a0abc68b0d0605cc0ab42818a52096430d427f918e1004570426386e20ac4165875c84b3158440d425589a61eba129c52b1fb907461e780b103a109462fb8822849f0b5439a423d994208046dc423b84760c6c18a89d0847725941878968845720d400e863883fb07f412a82531a21089e2319101161502de33886971ce602da0e4c2df0391086e16f8b5705b9075e20188ce83930b0458584870f2d06de030888c831b18f4337418786ae0d6427f818682f71ac40bd418b86720622053cd5103ba029a073c41d02bd0106073804082fb01b440840cf8612033a0bdc6250b4217c42f9860282eb0e8c1f3882d06c60d3c321416b870217320b4c4ab140223ec15f89d482cb31a40fc8c7682c701d400f405588b601520aec36d07f5055e14881c8826704cc8274155943228442618a1482a307bc0f5856d12c5042e73b8ee10b65015602a810a829f0f342d983cd09f5032e14580cb0311051e22a848681ff03fc4e94119810204640c6413999fa35bc2198d6a825f0e8439a41278a5a43ba092c51917b9046625683b08203086c42a40cb80fe0ba463a80ca80db29ec03640ff862e25aa076c9d5147a29640dd85c2813f027c2ff40e58a461af2053c0a71aa10376249844b15f103365aa8da8816f1a4433540a7839e35ea04dc1f919390266752828d21f9020e7848efc80db20240a34043831605546d6402d8f6a1ef2014c043002a00a4294861f0c3a185c016865d01da11a42af82cc805b010c014861f0a520e5c23a85e712b616b443a873508ea00b2014c04301ca00a43558fd500da188c076868480db0e4c02180290d5603947ea83970902186403680990b0615fc318859d101a18f431d8669228640a431f8ab280db010c01486ab01ca3f541cb86190abe120416a808300da026600a85830afe18c404c8eb480db01dc21381a31d0601b438f8c1514fe0e242c181908107010c16a83970c321204231802901ca3f54153809b0106029c8a78d6d085e167431640a791e6276c4e680a713d617bc7aa84270ebe277438d84bb01fe0a144e7822b1e59029e47989db0502259204dc043072e1864240802901ca3f5404187db0cce18c2041c2d50c321aac7ea80150afe18c42ce8eb50c7a0d8c332914f02c500a6021802900f21acc041848121b5020e021802900f21acc16a80e501fa1e947ea8605054e0dec04180a7044616747e788e50f7a10bc14a8cff229e12e435b809a814f27648a7859d0f79020e021802900f21acc16a80e501fa1e9402c8fd5054e020c69582c71d06239421f89bb14b62a34454819516bd020e03c86b305aa03f43d280591faa0a9c23186190446167404188e50f7a10bc8a780f514b628fc54688a9032a06ec7de86e51e89020e25c82230c6216747e781250f7a10fc8a78a5b147e2a4c54688a903761dd428a402981ca3f54021839708c6120431080290106029c2ce85db054e035c39a816b0ae6113433c80b70fca151a05bc44d01ae12e4398809b070e171c5058907016e28d2053c0e5010600a402183970c421864240846306f63f542ce85db0c621cd403b82d90a4e033430480a701ba40a41c48ab305d6451a06ec7350c6e3afc10983ef0042455417f82590772327c1a387370e9210141c380b11851033603b869f0dbd020e072802900860e5c3108fd50c3212042318573054e020c22686790e6a18c422680cd01ba10bc6b69143229e129c1fa81d881bb056c8b340cd897204943988c0501623c1a041c2d91faa1cd4318859d01060b647ea80cd2052037431f854f1ada107408082a481bb056c29040cd9faa037475f914f014e18242a784a70831029e546891711521eb45384083854e)))) (q (q (q (ReplayFast.packedGroup 6 0x105a123c3e919b204ba122cc6b04023432121c3e50051089e1538227017606848a482510551089e1539149044e090c16084dd229208ac73b815b16520a8415182710c06314a121c2a7229200bc7b68401022509062ce811c84573dfc26a83b6844f0a9c8a48332841f132c4a641cd8d5a18ec7918eaf09aa0eb2090c12103ca083a0cac21b048504be476812f044e26b4017887712da017c0e681951a1507360e6812e844f089c01783610835080e253822a82c30b3c2f6912f01ee06ec0b0412f91da26c4097824112da091410189a90b1e1ac43fb82270d2a43841b289ad03aa400c236825f044617dc4bb8eb1130e0adc0dd8d4f097e303a113c02f044e21da122c02f10ee017c4764241805e21dc476824108da11f44d689a306c21062120c02f10ee089c0178877025e26c44b688ed00be0b544c380f7054e3ecc3708713136204bc4b682d5130e0b5c4bf802f10ee0ff44d4822306c225dc5e889ac825f00bc43b89b1040626a4120812f040626a44cb89b10fee43840ea89b3062614c2121c58f0d6243841b2873507ea0d8c2b1825f0e9e1f3c34585f701720e4c23d412f840626a44d887f708c6090c8708f3d0f9e17dc2b2812e8487080c4d4802f10ee26c4120c21b044f100c4d1421b805e4384014873507ea0d8c3a780b8840700bc1fe887683e311142c241cd91da0b3c4b641c98c6e015c26141ab93fe1f34782418d9fca18a20b9cbfd04062fba095c2e90589032e13780cb048100760b98eb0803316c400c85010bba04ac122801d03e2124a095cf81003214b42ee80bb0b620634095839f1f0200642ee850101760b941458f2b09f504ae0958f81003214b42ee80bb0b62063434e821a831b45240e487350426000458b87a50485006605d85b10e8a17948a48019046e0ccc0884019817616c4356818d03563c5432f83ad0e8a13740e68019048e1ab432f83ad0c023abc05d8227090e173200cc01300321d1c0378000839b0a5c29f81cd003210ca0c6c18d2096056a151c4050545136e32e844d09ab1a4c1a340bb8bae02ec32e80150af642e4226443ba04e056a1e8c0151e29085e10b8b728787005471441d387a210ec1e181d31a6909fe13f81d787fe075a252c7fb0949133e3588617088a187c29480150ba23c541b944c5a0520c4c204447b88f60002067c0cf229d0f2e1c78f6885370e3c1e5429385360a4c000425589da06d419a4175a1d6124a07cc02f113e242c0ca84c5001a03e452186b3080610041fe8a471496293426a84cf0b1e15cc2be85810b06293c85c8a5302ea11b41d6862f04aa172c4bc40f9805e227c2018a4701f2133c52744d5898a00bc44f83fd21c2293207cc02f1216227c07c846d1f722722262c90b098a293c528802f113e1bbc4e444c5898a133e017889f07fa0d8452644c5948e00bc201889e8987008c20a87c887570eb431d83aa898308140b244bf805e0e4c03a41b1897e06c20e7c1cf03ba35f225fc1cf03ba321a234c6f10b41107e017841e85db11a417644b788d22f1a0aec46902b90a062348280845711a4115410b88d2042a0a7c469029d032e23480ca819f11a4067410188d20402075c46901d512be23485da895b11a434b404988d201221a3c469068d01ee234807a80a711a402944ab88d220d2254c4690acd0eae23483aa894b11a440b43fb88d20fea1b9c46906e512862348938893b11a4429448988d223a223dc46910b511e6234882688cf11a4470446588d2203222fc4690d31115e234847883d311a40f4444d88d218c2222c4690abd110e2348638887f11a4316443588d21722219c4690ab910c6234854e885f11a42a6442b88d214d2068c46901a1011e2348046884f11a425743ad88d20eb20c4c4690311107e03a839500522ecc03c833b1dca16847428492883721dc20cc3fd1351103e2348858881719a40d3440988121ffc20d44098806106a055c0ab098213342698b1083a711140e94405838a1cd21edc4691ff202a42e4439b8d16260a0a5c02f02950bfe58c8c5c85cb0ce416f425f88d23cf414084c481b704ec03b80d91712178c17740d9827603644a682e51225036606c80db1501074e22182ee83a3074468e820518d907460e88c0304be00f40e983b51fe1097e68983db03a7074c17f81d304be0f9468c815b0b3a0a7439941d383a2300c1cd802f1a3607740e98d0d19ee0f74025803d00dd0e6e017839a85ff344c63680311a360bfc78681f719ee43ac681439b83a201d4601425f9a360e6c68681dd04be056c63683e7805e0c021cdc1d10736300a12fc1d11806097c686839b87360f7429590e6873707446018c6d1a362c6c17f8a0d061e074c39a81f719ee084c681425f87360744601837b04be420c689425f9a360774636900903ee097c68185650fc50e6e68d81d11806077458d82ff14190746636907f03a20bbc68d838b004e43ac1cd41d18162346c1c581d10a56146c013907f1a360f9c3e98cf687cf159400a86dd0a821d9c03f8513109a12820e8cd1303a233dc875907e87bb00bc01443db879e31b21ebc02f072200a21dfc4fd0aea33d21d8c033077e0ec420440f5807e0fb206fc0f511ce037c47943cba1de140c7f1424f849e071a0a2c6b11dc904fe09f8d1d18ee051469d43c79186018c032886482872eb4855413f878e050c09f8cee878f) (ReplayFast.packedGroup 6 0x15545178905054e066451d86ad0366132425d8a21146e160c75741b381f628242008a210b06137415041af942e00bc2a94173945e3e8c482412d824e0c4c51d41278b061ab4017889707fa1e9c513412382461aa40178897033a0c541548f050e56110451740ed805e225c0768a3b062a3c1420183fd142e289c1b0906681db160c26b9104808f011c1dc40d9a0161d4487d40a3814604ba016c12f00ee00b2051c07706e900a647d8029035a244a014c94d014600bc432802912a642dc16b812f099a022c0d0895509ce04b2014c0ed01461ad4017886501b2049c16888fb1242100c49f802700521da438282230f4e24243b2894a80531a940ce84f309720a82013c0270051049e06c86a501da028c35a802f10ca172c19e812f02e2088c266808b1e1e1dac3758b4d07fa24ac4a590f10ade114206cc02f10ca067405186b512aa132c06c85cb025e139c11f40d9854e0b4458989208147036415380a31266253412a812712aa132c1898f04824f0c6c06cc0a3005e219407683fd1296163c06c90ab004e15fc2bd80290f2e1ab41c9840b0001036649980ed01b203ea076c4ed014600bc43283fd06c2252a06cc20f12a9028e49f802f08062192044c03f096d00ae017802a806b113c3cb402d81b20912013c027005a00d40058628806b009c2958015005a0754801859d050200d2016c0270b3e14ac0168617099e07c2016c0151e8e009c044852b06be004c008800f204e45042cf859d0146088c376824f1ea200b48a780ec81470654051900306f1028e2ce852b0af6002c1b940898a560d7c009902722820b5c13d82d304361cd404485072006028c43a40898a560d7c007837880df0bac63f4027805e009c015c00b21aa007a013c0150b3e14ac013854115563a0c12c8100804f3d1c005802f21aa0dec00a859f0b3a14ac037857b068e060457f8323111a009c5fb8cb919ce3214675802b04ce0baa037c00b005e435429587530b4e433464a4035a1ce007a012c173040a08046224007a07e0082002c73905ee1f22001c031000600d403781bf024e00ac0028bf506c23e0a002c02b17f600ac1f7905317ee049c0128747076a0dec2968605035e2fcc0038bfd1e5202245fc8beb084616a400241af97ee3c042778bf8800700ac001418d805e0692001c06f037e00d4001803117f240fc0b94007800e1d042ab81af05cd000e018806f037e00d45ff8003087210b45fb829b17e9000e03781bf006a000c81390e0800701bc5ff84b9037e0fbc01a8003004a18141da818d17e642941a781b317ea169400241b397e62ffc29283ef06962fac8838fd90f1a1dfc1ce848f06c240ea0c6c3b5004a181486583a30f6606345fa8efd2076140c1b0835c831b16945fd81c10f221e1c32885250af206cc0d784f7080d00160028003092210443a1839c80df14cc017802506ca01ba08ac0bb12b5029605283f3022a0dda01ac2530fba39940c680351fbe0dfc19890de84a71f74732818d04a600d20c6c3b706fe118c3ee818d1cc90ede3ee83911cc900d601a8ec8873f14b42d883d086ff39943ee837f0b1e0e44847438d805e435a1bfc6b10b4239943ee8025005e435c295847506be14ac00a86b10e1a15f422f899486eb03640e8436b8022005c38c877c82431c1438e812086b314ec2d0430b9f9602040c442e989020b7a172c37509020de2162c3f70ca90aa635190f90cad07d684581f504023262151c2a3087a01840aa42a380be018c38542a18d1a3b5214cc41f010902761c68758811300fc2824021805e00a414c838f00420d9c2cf8029007e14ac00a857d078a144c2ce84310206118473b833e804300bc014829901120e3c1eb803f0a5600541bd857d0b3e0a8487589951e5602245858323013a09b4010873306fe39dc2d7409d85ca10d2044c27308bd009e0448201013900860108ce51cb231646ba802705d50a862ce802f00520a642cf84af0afa0e3c1eb803f0a560a84014838f01720054224873504a2088485d845f22960b7a150c01504460b0c19c82a106c60dac18580ea8543144c21789950f76325214cc02f204e00a2135c59d0ad107e61ec812e83ef07dc2bd857f002a198422683c503aa121a0fbc7970af615fc00a8661089a0f140ea8b0a836f01dc3278244830f167c166416591860f1c0db88fa828313040b281f71a09033e44e84b281232b9420082ae80b7092406782648017061c0fc800b071e3f9c02d8ce1012207dc6d04091871e43cc0fc8187001644641ac801100b63f9c1ab8501156234c472b8e5318aa434437a8e8d03de082c10980af1ae1002e1c78f47071e2ac40c381f921e60a641508e571ca6002c7cd8c548017077c2928ce1006234c4223814104d61f142cc86fb00161b2c05883d301210a861c7805a8533061c0fc838f00b6393a0c3c38f08aa061a145cb7d09fe2dba12fc3ff053107e61c790f306ae0d6402d8ab12232399427f800f06ee1154145825f054208146718c7104d60bac64181f921d6324a12fc2a103be097a145c38f00b644641ac800f06ae13fc1bb845505160a861028cde85170e2c12fc20517e905f6132827d02fa125204ece131ab6383c65c809d187d0946014825f07ca094403c8c150fd509461bd8b5b04a1097e1f083e501561ccc784899316b640a2128cd5d1c2a32ec620877b0062)) (q (ReplayFast.packedGroup 6 0x56c1288185006602543994003814a000c02183e1005e01d4024829f074a0e8c1f185810afa160c2cf806108e605ac64a82230ec60c8c3438155035501860178075002a265422f82d705a609cc39a815b074202ac07c81e480930e8c2c7802f00ea0f8c1f085810b060054176848d090a012403080331b0a0db4426406185461afa024c01506da0ca48428132808700bc03a80a500060f8c1f085810afa005424d8043091a0c9c30f86b10b3a1134024860900c24314062904280930124253824a808700bc052858300060f8403a829f01c6126c1f185810afa005415385730b3e1674050899508f216fc22f862f0d360b5c13980430812056c3fc831e814300bc08f84730ec63252001c0f70b3e03d4052857d0dfe1b64299859d0b060ed407080a10202000c16b85a70b8607d402d80ff1e1a02cc83d4101805e123436c8583023e035c47c8a1913ca2a4450840a1a1e202841fa834d05aa180c1b6818a81ef0e6401780f70936123408f40f7805e02942c180f701c6126c299810105ae1312080c02f014a160c07b80e3093614cc0958319205103de017849b0a66041a052c59f005e09fc0529003201a3d1c0a580e901ee040403a8485053e060a080c02f029603a47a380a5201a400c13f80f7002a040408690e521ba047e03a8286821b00bc07a8075053e067c1874101805e052c0748f47014a4034801827f01ee163c03a812306860bb408083f502990406101810d0c1103de2c7802f002a1b6454d804f21ca015c74182c315561fcc08081190312080c03a86090fb61a7c0d240a58296163c00a857b0afe0294231837308e50296017814b0b1e1ab42bf857b01d20294802840b02ba121419140a5805e052c2c786ad0afe15ec7a380e9002a003c052863b089a05b420790b9090601d419140a580260044007827f0d5a052c2c780e9002a445422190f109120d1c0ae80a50cc21822059c52b06ae00bc07b80b3020f03840c286de818b080481440b38afa02cc1f280b9005e03dc04a80c501f3061460a40c58d123c2406240f781d2126c2be83e107ca1bfc01980e1020d02ce01780b301d2126c1f080f4816700bc04a818520521f5c20187ee812b07d4032c1df0265018e0318ae1005e075a031ca1d035a018c50e8029005e2b2c16488571e6a0b140ca836115f608d457b4063950200a450e80630d5e00bc11188cf01f2019455482d10cb242340d08abb025e192457d8305059e328a032c05f02c204c457d90b7025d018e50e822301f200bc46780950052017c35a8afd1502018c57d833502c22aa432c908d157605240974063a16e0b5c09781c304aa02cc744851480c310dc030806500c6219a030c89100c223fa07ac3f50e69021e8a7859f0b3a10ac04340e182660e2c0fa40c79fe20f72062c22303d9016e062836f04461c240d186b106d6031c0a7805b0b3a124a02dc70906de0a9c06281a30d62088c1b580c702a6047c6b3814f06fa1ac401784930176016c4e789cd138623cc44189d901c20c8407b40bb8176117a070c88303b2100474783e316fd031e063802f01fa07ac249903f0e7a0f74155858301c103161b782230e12068c07a815b018a042c01f83dd092503de04a819d08ee03dc3d440f581d2056c062810b007e03d42c18309055503a601780e0818f031c74280e902a105260c784b11d6e05220cbc197046a404a098c2b70421026e102809a81a30624068813080db264c106806c83b72c2c3cb419983ba076c5fd4159852a33c208bc66b03ee19b2047c1f9011e045a093c1fd04c2049a06fc28501bd024e25c83b5041e44cc0cc86af034608ac049821b1eea056409484ab045a0ec41a083c0845b3ccc8138670843712e40ad820e8333083c89984c9097a0664516420f876a2ec20f8c33b00f1079627481aa8293134c0458148839f175485541cd848242aa08ac1151f250706340839a830b15940c2411989520462081c5f9020506fe1c8828a8033136c00c41b384e601dc80a84db0c3e121c826802f00320b6c0848175054903ae17b80ea835f43d413a417b839e1efa0b9c22f0b3504b6198817a824f0bbc11e824d03f9048e00a852920061614140900e81c3038412f822c824310bc872411781162292047c08f03f103b6046808f10f9035e06b8a0901da00bc5108401112d035e08b8a3b01ae25cc017889701160c7439082231396025409189fb169a04843744123824e00bc44b83fd144e1ad41118123022e28ec06b8973005e225c1fe8a270d6a1a843238a3702e611c2093c02f112e0ff451386b5080228842018a170b1e10ac3d383630c05048e3d887a681db035c08b8721147625cc09180ed146d045e0178897024e045a06bc02f112e10041fe8a21144e163c06b829d1475035e01788970802288406b812d141105ce2b987a681af035c1b7412d825a05ca0ccc7350b22073206bc02f112e035c08bc4011441035e15380d714123cd43978771005e066444b40d7822e06bc01788971eea090c06b41178446272c0178897145e27ec0f281990ed21c1438e8f630366289c093895f14760c1c7a78d9309b228da06bc127037e1ad451d8a2f054e24142aa81990eda1b8c06b8b7b077d035e0ce908d13da03dc08b80d70d3906fe51d8a2f0b7e178c48282730f1e1a744fd41b38996132425d8a3b144228dc79c82fc8333) (ReplayFast.packedGroup 6 0xde01a8e830586004c01780d7009a354c01b404d8006003418087eb0cf500d60098015000615fc2c186ad0af6002c01a858f0072000402b8669081d00e625f8012806b004c2c1800b000600d425f8000806b004c2bf88290cd21132009c0150006004c01c803503aa000c11381da806b00e402a802f00121674026900300060dbc00980150b3e01441be90f10ac604843e7827d04ca0a0c01a405180a20154017804d06ca3c2a028c055009a00e41cb80b921e20df481f8e6e809b015400490030006004c02640398026015400480030072400c028804d86f2013400f40518006007c02a8009002606fc01c900d002a000c02885010a521f3c03584e70386016c12e84210fe2025413e406b801200bc001881109a2139c04b405180aa00242cf8039000616142b18049a1e205c419e80f480730154004802f0b3a004c1bd80150006192c2bf86ad03aa0d1c02883630e7e3ad42d184310856045c02481bf04ee399c24a808f1022183466e803901ca183c67540518b3a0d1c356801300aa0024001801f009a06fc1bc85090a7a10fc1d5805b00d5004e02a801506ce004c2ce83fa802701541b080030e4a0024806807300a2139c0e1807702fa09f416180a7002501de806802f0006409c03b80970fe2264c041815f0ea20bc204bc4250c9232ea041c7f11326020c0af4077812a007a035c06b00c5014602a8009201a000c392807300a209f401787d480a3000c1b7805500124034392807306c20144132802f0ce61e5c43083fd05690146001836f00aa0024806872500e60d841b4802f204e1c6400a8397058a113c3aa86f88013167c2be85830b020054001809700a2002487582c30a82069c0e0828d058217f2004c57d0b02005404b80510b3e16742c184a100ee000c0008393001210ac301836716161e5c36a80130581002603b800300020e4c2be8581005e005404b80510b3e16742c184a105c600241b3816d0a2616dc3e382ad024e1e7c3668796801301dc0018001072615f42c08015012e01442cf859d0b0612841bd83b5013e049c1418008813f00bc001807700020e4c3e3409780ee167c2ce802f0006025c0008393013e10ac21787c704f1027e017857d00ee025c0018001002a0e4c3e7858300e61f1c13e400980121b5480440978b3e16742be8581002a000c2a081a71d06144c40085ad04ed0256017836f1df501de5ad8003071e007a02ac02f0006058a028c00303aa117c363403f962e35b4542841c806714b403b81150e321c8c0f9401983a217340878024801b00bc3a6805500a200fc00080571d061cd40e290eb001a02542568591012e026424381471d320d8400c803307da16040c340338066098c1628e69165d006600c82710bc502660e285910d62367c0a284a50a52200204bce83038a164400a8485091a0e6435881450242431a04ac219000200fe01f800b07960e3c096848c80ab0dbc028c1b300aa025c19d80030446025485b87190f4e014204ac003002a121c2468455071e156429785a11d5a156c37e40558e6a015413680950006051204ac00302ea08c202ac003028a0b7a006c45b090a1d3422d80c300aa1cd41c78293000218dc00681730082121c358814501761892006c735041600340ca8094812f1ad404b90b70132000c38c809d811a124a04cc707012f172c0d18015000606cc04a80b7031212b4094848d090e0e3c1b4866307da0d6c5c483be812b116c243401386de004a049c02f01f9023635a8468810f066426340758d1e200c47f82bf1409004e03b801280df14342d685b10dad01a67f685df0b561182032c3bb027d018600b80110771016e073815f0192074a024c003003d010e0378cbc804f339c1758c848043182c04e401384d2037c177400f85ae016a003c3390349000e00183dd001e004c010800f000600bc3ae83dd004e001c05c837d21e1009e2cf858f07ba14ac00a857b09b6002c1b187df0a2609ac2158f371da20b6a010c02100060f7429580270092010c008803d1ea2167c2ce846502ae169a021c02700850126013800f000610ec1ee4043818e000a013c00f00060f74009c3e50b06001c0ad400f8026003c2be858300060f741f283e10042009c0558f0903da07d45ad8064804f004c00183dd001e0f940108033070a03e2009c00307ba003c2c180070afa0f941f0802f00420a9c39980270fd6027c16b855501ae00cc15d81e30dfe1da4009870507fa025c4404027805e000c1ee8b5b0ef60e3c329401383ce289444783c91451003e001859d07ae00bc00183dd0a56009c00780130b3e010c814830306460ef4046804901721d4c0344049802a15ec1b9818108d5010e001802f07ba14ac010859f002a1d741b083630f6209641d680430af60dcc2b4873f05b61e6c79b8ed08087000c017802701261d741ee80b921e205e47ab84e30065004e001838f07b9003e017800307ba0084295801502ae409c1af800f00263ac40e385070a12400c1978d53087e06e4043863b0322023c35c80368043000c1ee838f05ea000c01780210b3e16441ee852b002a010c2bd832d08160604024878b1b0a0d4c1c4854501321e6a024c3f50dbe1d72021c2f5000600842cf859107ba14ac01780b9201a400c3a9858507ea164c222875d0bea11740d485a680430bd4111800307ba00bc1f285830042))) (q (q (ReplayFast.packedGroup 6 0x3c45fb8c5b07ce03b42a480f8809702dc57a808b063a32e2016c01b00f2000c016802f81e20bfa016c0b30692286a015cae301662bd200dc0e900060204059802b19b22cd406f80f300360e5409e861119a5006e00d8081016603141618c0a8057020405980c5005a00ac07982cf005100ae015801b04460204059800300d60134206802900c2024c08686f100ee1e640a0402d8056006c111802f00d6103403b802c805f00ac00d8223081a020405980f3000603a40158077048e00bc00d80810166088c06780c5003a1ad408d85870b1a2fc40258463064a022c05b80af0136064c27a85eb066e029c06c8068805f00ac00d80810166088c06780c50d6a000c0da80f3081a046c5748b17005e0ae40dd8d55040a31f200dc081016603a4001801b00560294098805900ee091c07380e3036a03cc35380291e5e0432071c0e7003600a409880771b5a0164052814301c60a3c057414381ce006c014813100ee36b402c80a5010202cc79a83fd0e5a2bc4371846d1e8904c609880e7018504fe0598b3081cf006c7b6806b02d1006e04080b301d2000c66c8b350036037e00580908037039c1fc801a810303a404086d902950206299801f0a66002c000407d80fa020406f404580060112083c2df0d62201416f4047831a011a074c003020e015c3a8876301662be40744107800614cc0598751092503460688be3020d048604782de8223044481441178166045c069c0e707fa006a011c1c31e82048200ac00301a616ec5d0802307a215c400a413d870e390c0ac404180820da4011404b8362021c02580031b15012e025821300c20d5209ac2c702672d6c39340498d6a0122098c02b000102960528131014a100c56041318166210a095c079072d04a631b8000815b017c0564127853240a2091c003027904861c18702823f000c633411d80060f0a08dc0030b41046600183f081c3000c419406580ca3692065c0e1019503b6076812f011602d2066c58b019903de39980c1818203da061c0030185045e00180770002030e8758d8a8167045c039800321c20d8458540278646035c01380b30162081462e40b3816602e40cb80c2822f000c8708ec2817b039405e8498822b1ab47728358805f00bc11240d1805e0af2004c02f0011001e0178006802b00540684005802a0012076c02f01d9044e00a81c8822300bc170410f802a19d2086c02f0589041e0178134820300bc38740eb805e03aa07fc02f043903f6017851e81f300bc0cd40f7805e12d207ac02f0935033e01780ce81e700bc1b840f1805e0592073c02f0225039601782fa81c700bc11940e1805e213a06fc02f0939033600a88c4819700bc42240c9805e0aba063c0150bc10316017875c815300bc0544023802a008a061c02f112502ee017888c817300bc44440b7805e233205ac02f11a902ce017885e815f00bc46840ad805e2292053c02f1165029601788b8813700bc46b4069805e234a033c02103be0252032c0cd0c16026a01ec1df1be900ce07d81b680370acc5a44011876a019c005852d06be00f400883570006403c799836100d20ebc0bb83cd19a606bc2728faf0776019400d803280cf002c00185ce808b0c0c1ea8c64806700bc200885c8063000c01240218042000c62240218ae6009200cc205071e2d6c0018e11188a00c436286f701e6092436487850d863a3401780b103be0dec42f849316b631140ef801921d60a2469b80af004218141058e1f0a5a06f401940318006124c5ad8c450162077c1bd803100ce011487582888143000c346401d8446004c05280030142007c00e861502fe109c0f68492803b004c00a8003039e0294050801f0446004c35680031f26121c0888493055a07bc0f68b17002e18f400e40a1814a3bb40b78223005e00540018bb30a8642ac04684270b1a047441f911701410296009800304460ce424990ab0b16085c10f80cb1781026e04d861281430ab46c5409f800642aa04cc167015a046a04bc5c50925025600186ba80ef12fc03b8091012a0dbc1604095897e1e5c03b80910ce606b42aa409180060822047c6b10069020e00181cc80ef01dc02d8b1706de01ac1998003022101de0358b0b090e01ce00185cc80d7000c2da405b8b8a015e001849280ab000c2a14051a00e013600190de8093000c3d3814a8073000c3d34035805e000c11440138006050a006c0030289002638c83da8007003401c8009006a004c0018393071e0004017804909ce0dbc15884b91052118c2ce859f0fea02447824049806a00e4004900d0006004c006900307260e3c000805705ca01cc24b802f058a096c2c482cb03c21d7201cc003001a431401c8037805e302c24d400d802612fc028858f006a004c001859f0092150402b8f111d623a0c1cc82c321d61e2404c8459059a02e42c08119006e00340368ffd016a17f201bcf110a82000c2cf8e83059a160400980150732048401a80b900ae3ac43c4809921d60b0c2318d5304ca013401b40498b3e004c001800100160f8402440518b3e000c009838f000200d4004900d06c6163c00a82c3032a03d474190eb0242014412482650a16399c006900b052e03c42554051801200d40098003071e00048758e830586118c01b8257009a09dc11b8d53001a264a026c00304ae0a3480582c10e02021c37383cf167d) (ReplayFast.packedGroup 6 0x13842518009018605ec0d8820701090026000818d0022028405982a701a601ac0da80130d62003403a809300a604e2003c009001e15540034013802202cc094400f8016000c008800507da0fa400080b3009a04b4270818d00f2128c1c04009802200140048463072e155403c80908013002c0018011000a0fb425c83e9000213841d38007009a1634063823b001204ac0484009802202cc08080010c3e00cc2758f1f14060ff405c40078016000c008800507da12e400b40058002002c008834f000a0f7c270808f000e3fb40d781770012006402a846308c2419a004c00b00220d3c0478001000a13841ef8007035e05dc7f680550012118c2294009801600441a7808f0002001427083df000e3fb47ac8013001d001e04780070aaa0062003c001000a1384003900b011e003c2878012800f023c00080110016001427083df06a2001c00490fb1eb204dc02380150033023c00284b90022005e00080b301a6030200ac011000202cc0c69011002a084c07f87ed0e96119a00ac05518160c3401d4009800e004400980950032003c0098cc1011e004400080b30202035c3e880088027023c00284b90022000405980bd01ca03ec0fd40078016023c000800509c20f7c003906721f6143c007cb5b00cd001e23180010022002c00284e106a2003c3ce8109093e104c20a90eb00f6001c01f400f88c6004404780b301a60b745ad800e8013170406840058e6a0024005801100060fac1a780b3001a3fb43e0801100160d3c004800d1fda403c326859106a20284059800501aa004c52081128027000c00080ab1b4d0016005801100060fac1a880a1000202cc19f800507650026008800b06a2028400080b30012004c00a818d01a603ac8088089000a08540558003195637bc0ff8d86802b00240098001031a0044005835100aa000405982dd067e03ac7ae80890432043a009c01100160d4400080b3001a06340754009811e004405980d30012121c008800316b6399400480b306f6076c31b8b0b05be0924013400996b6004c00f8009002600441b4810906ce1e74005800307d60d3c1a880a1000202cc0c6801516d602fc03e811302060caa009c38f0021002600880010166002416e8133048a003c23180f7010e049401e80b1088e032a007c7971d0615da004c34500b20b7409a4001800201dc00b801e8003002c008800106a2000c05980130d6a068c111811b0b16003c16880090d3a0a44249400f80261ad408d822303460284001800f05b626d400d400f8026008402a80010006458c007838d01b90086005801100020d3c00986b502360f44111800300de006e5b984928027004c00bc011071e0002009c07300f202842318017023e004c16e82df0aaa2ed403380c908de017c01840178016004423180a100aa00041a78017010609bc13983cd02b60f7c00d82a505ba174c08e401b88922aac006854a802f041c16c839f03960412000c00b000600441f684d907d202cc00086b1009a048c00b806111610006005801100420e5c00d800100060fa405983ed09b23d2c243880b00463f2c18583390441008e005800300220fb40108397090e006c050800109b20fa405986f302321ad416e8107046208e402040218002002c00183ed09b201840f881188037000400d8ae903e2046a00dc011000202cc1cb86370586016c1744001802201dc000801f027e1034111811680230044246847300e5004604780110d6200e429982d50006037407a401180a200443588039006d0046161808e8017008c00d800b00f20184001809c801700a405980250042002c23180e90006336406280f301fa0da402281150b8a0044032402988e6002a012c00b066a008e010801b05a60b5c358800b08c6028408d81e901990086005801b0006008435a82230046124c014802500c20be40f58429209a13b2014c00b004200ac0598023003600a416a802d018900a6014847f219a017c05a4023804600ae024802080470084001802f016600841118aab008a0312010c1210035002e07480030042336401080e90006002c66940218052006c1538023003a012c01580210086017402f80b516ea018a02ec01b054e02ec06b83c9143900ae04d83fd080600aa010c0230446006c19c801d004204bc014800306320c1c021805900ba0b4424980dd029e042c4fa80ef09bd017605689d48087010c011404b8046006c010812f001e0b54025800301b9012e00d8003083e1732016c00300b20372011c01b0006008c03882de8047020c050801b01d2029415380fb0972008a010c02d011e0082016c0210276006c00e82d701460c7418b8a8680430084025802d0087000c012802f89260184046402d86f6007401480db00b2006c00e813b00060924168849301ba112c05d83e71446017418e80428043006c16f8003012e0084052801b062200b403c9028805b0ff405d40218052006c0018021005a088c03c8069016600ba034c003016e286c02f82fe804304ec014801b054e00840528069016602dc5798a1b0d4e017c18880990a3901a600d807901e20204034801b05ba122c2c782df00f203a436c809f15ce0442040ca0d080602ea034c00315be2bcc2a4901e804300a400d801d009602cc05b8af51436107c02f831d0041012e001853301e20092016c13b005a007402580b30a66)) (q (ReplayFast.packedGroup 2 0x46c2c5858d044602840008003011a15bc5b9807f07d60fa4179834f17423d642704005802200140048079072e001c30f800e800f00040c6800b0006004400283ed07d21384251800900f2115c1cb83a9000e02cc24382dd10160d9c0c480a9009e085403681268013001400380010016000c1f680e107d2) (ReplayFast.packedGroup 0 0x10d5a007401a400180ae002c00880050d6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26703 : (runProg 6 (evenMask 217) (s26703,get4 s26703 0) p26703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4198 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5259 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6736,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3063 127),(R Z7696 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4769 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R Z5552 u106 106),Z1343,Z1343⟩,⟨Z2276,(R Z6922 u70 70),Z2276,Z2276⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4931 u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,Z5810,Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z7070,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3505⟩,⟨⟨(R u79 Z752 79),(R Z5108 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1831 40),Z6302,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 Z2791 120),(R Z7423 u94 94),(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,(R Z5283 u84 84),Z1181,Z1181⟩,⟨(R Z2135 u97 97),Z6785,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3116,Z7744,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z341 79),Z4815,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,Z5599,Z1390,Z1390⟩,⟨Z2329,(R Z6970 u70 70),Z2329,Z2329⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z621 15),(R Z4982 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5992,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7131,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3593⟩,⟨⟨(R u79 Z786 79),Z5147,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1896,Z6456,Z1896,Z1896⟩,⟨(R u120 (R (R Z2906 u104 104) u116 116) 120),Z7477,(R u120 (R (R Z2906 u104 104) u116 116) 120),(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4486 u106 106),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1283,Z5429,Z1283,Z1283⟩,⟨Z2152,(R Z6835 u94 94),Z2152,Z2152⟩,⟨(R u127 Z3163 127),Z7768,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4858,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1407,Z5708,Z1407,Z1407⟩,⟨(R u48 Z2352 48),(R (R Z6991 u70 70) u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3326⟩,⟨⟨Z689,(R (R Z5014 u76 76) u106 106),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6064 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z7171 u116 116),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,Z3663⟩,⟨⟨(R Z940 u17 17),Z5192,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1930,Z6556,Z1930,Z1930⟩,⟨Z2977,Z7629,Z2977,Z2977⟩,Z3994⟩⟩,⟨⟨⟨Z159,(R Z4737 u76 76),Z159,Z159⟩,⟨(R u18 Z1303 18),Z5523,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2238,Z6879,Z2238,Z2238⟩,⟨Z3211,(R Z7850 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z483,(R Z4888 u106 106),Z483,Z483⟩,⟨Z1447,(R Z5754 u106 106),Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7025 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3432⟩,⟨⟨(R u15 Z727 15),(R (R Z5041 u76 76) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u99 Z1796 99),Z6148,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2731 113),(R Z7351 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3733⟩,⟨⟨Z990,(R Z5234 u84 84),Z990,Z990⟩,⟨Z1956,Z6688,Z1956,Z1956⟩,⟨Z3013,Z7673,Z3013,Z3013⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4214 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5266 u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2084,Z6746,Z2084,Z2084⟩,⟨Z3082,(R Z7719 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u22 Z259 22),(R Z4773 u84 84),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1369,(R Z5559 u106 106),Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6930 u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z557 79),(R Z4957 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,(R Z5838 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z7096 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3539⟩,⟨⟨(R u79 Z757 79),(R Z5120 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1836 40),Z6312,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2826 63),(R Z7431 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4398,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5291 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2140,(R Z6807 u94 94),Z2140,Z2140⟩,⟨(R Z3121 u116 116),Z7755,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z349,(R Z4819 u106 106),Z349,Z349⟩,⟨Z1395,(R Z5618 u106 106),Z1395,Z1395⟩,⟨Z2339,(R Z6977 u70 70),Z2339,Z2339⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z646 79),(R Z4991 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6016,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z7136,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5157,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1906,(R Z6494 u94 94),Z1906,Z1906⟩,⟨(R u49 Z2932 49),(R Z7486 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4510,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1288,Z5473,Z1288,Z1288⟩,⟨Z2156,Z6842,Z2156,Z2156⟩,⟨Z3175,Z7833,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),Z4863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5717,Z1411,Z1411⟩,⟨(R u48 Z2359 48),(R Z6997 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3359⟩,⟨⟨Z695,(R Z5020 u76 76),Z695,Z695⟩,⟨Z1735,(R Z6084 u70 70),Z1735,Z1735⟩,⟨Z2667,Z7305,Z2667,Z2667⟩,Z3690⟩,⟨⟨(R Z965 u84 84),(R (R Z5215 u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1934,Z6568,Z1934,Z1934⟩,⟨Z2986,(R Z7639 u94 94),Z2986,Z2986⟩,Z4010⟩⟩,⟨⟨⟨Z165,(R Z4745 u76 76),Z165,Z165⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨(R u48 Z2247 48),(R Z6886 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3224⟩,⟨⟨(R Z506 u76 76),(R Z4909 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1490,(R Z5769 u106 106),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7029 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3451⟩,⟨⟨(R u15 Z738 15),(R Z5062 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u99 Z1800 99),Z6234,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2739 113),Z7357,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3758⟩,⟨⟨(R u22 Z1032 22),(R Z5239 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6716 u70 70),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R Z3017 u106 106),Z7680,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4234 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1154 u24 24),(R (R Z5270 u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R Z6768 u94 94),Z2108,Z2108⟩,⟨Z3091,(R Z7725 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z269,(R (R Z4777 u84 84) u106 106),Z269,Z269⟩,⟨Z1376,(R Z5570 u106 106),Z1376,Z1376⟩,⟨Z2300,(R Z6938 u70 70),Z2300,Z2300⟩,(R u127 Z3256 127)⟩,⟨⟨Z581,(R Z4969 u76 76),Z581,Z581⟩,⟨(R u22 Z1514 22),(R Z5846 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),Z7117,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3553⟩,⟨⟨(R u15 Z761 15),Z5136,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u99 Z1848 99),(R Z6408 u94 94),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z7439 u94 94),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3845⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4422,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1248,(R (R Z5297 u84 84) u106 106),Z1248,Z1248⟩,⟨Z2144,Z6819,Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z7760 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4838,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1399,Z5655,Z1399,Z1399⟩,⟨Z2343,(R Z6981 u70 70),Z2343,Z2343⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨(R u79 Z657 79),(R Z5002 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R Z6040 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z7161,Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z5163,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R Z1922 u97 97),(R Z6516 u94 94),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2947 113),(R Z7578 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4558,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u18 Z1293 18),(R Z5492 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2212 u47 47),Z6847,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3194,Z7839,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4870,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1421,(R Z5725 u106 106),Z1421,Z1421⟩,⟨(R u48 Z2363 48),(R Z7010 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3393⟩,⟨⟨Z710,(R Z5024 u76 76),Z710,Z710⟩,⟨Z1751,(R Z6096 u70 70),Z1751,Z1751⟩,⟨Z2671,Z7339,Z2671,Z2671⟩,Z3703⟩,⟨⟨(R u18 Z973 18),(R Z5224 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u40 Z1938 40),Z6616,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2992,Z7644,Z2992,Z2992⟩,Z4030⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4756,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1324,(R Z5535 u106 106),Z1324,Z1324⟩,⟨Z2252,(R Z6895 u70 70),Z2252,Z2252⟩,(R Z3228 u94 94)⟩,⟨⟨(R Z510 u106 106),(R Z4920 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1495 u94 94),Z5790,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z7034 u70 70) u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3463⟩,⟨⟨(R u79 Z744 79),(R (R Z5066 u84 84) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6252 u94 94),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2750,Z7386,Z2750,Z2750⟩,Z3762⟩,⟨⟨(R Z1074 u86 86),(R Z5247 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u99 Z2015 99),(R Z6721 u70 70),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u127 Z3045 127),Z7684,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1161 88),(R Z5276 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6777,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3107,(R Z7729 u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z328 79),(R Z4783 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1383,Z5580,Z1383,Z1383⟩,⟨(R Z2319 u47 47),(R (R Z6943 u70 70) u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3260 127)⟩,⟨⟨Z589,(R Z4973 u76 76),Z589,Z589⟩,⟨(R u22 Z1518 22),(R Z5956 u70 70),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2544 49),(R Z7124 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3578⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5140,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z7443 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4470,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1264,(R Z5306 u84 84),Z1264,Z1264⟩,⟨Z2148,Z6827,Z2148,Z2148⟩,⟨(R u127 Z3152 127),Z7764,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4850,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1403,Z5671,Z1403,Z1403⟩,⟨Z2348,(R (R Z6987 u70 70) u94 94),Z2348,Z2348⟩,Z3320⟩,⟨⟨Z669,(R Z5006 u76 76),Z669,Z669⟩,⟨(R u88 Z1649 88),(R Z6054 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z7167 u116 116),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,Z3637⟩,⟨⟨Z917,(R Z5173 u106 106),Z917,Z917⟩,⟨(R u40 Z1926 40),(R Z6532 u94 94),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2956 113),(R Z7587 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z141,Z4626,Z141,Z141⟩,⟨(R u18 Z1297 18),Z5512,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u99 Z2223 99),Z6874,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3201,(R Z7843 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z471,(R Z4876 u106 106),Z471,Z471⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5733 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2383,(R Z7014 u70 70),Z2383,Z2383⟩,Z3412⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5034 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6124,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2712 49),(R Z7347 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3718⟩,⟨⟨Z980,(R (R Z5228 u84 84) u106 106),Z980,Z980⟩,⟨Z1942,Z6660,Z1942,Z1942⟩,⟨Z3004,(R Z7649 u116 116),Z3004,Z3004⟩,(R (R Z4054 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4761 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1338 u82 82),Z5543,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2258,(R Z6900 u70 70),Z2258,Z2258⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z4927 u76 76) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1502 22),(R Z5797 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),Z7058,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3493⟩,⟨⟨(R u79 Z748 79),(R Z5095 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6276,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R Z2774 u56 56),Z7390,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3771⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),(R Z5253 u84 84),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u40 Z2034 40),(R Z6727 u70 70),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3056 127),(R Z7691 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4202 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5260 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6737 u94 94),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3068,(R Z7707 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z239 65),(R Z4770 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1363,Z5554,Z1363,Z1363⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6926 u70 70),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4932 u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1507,Z5816,Z1507,Z1507⟩,⟨(R u113 Z2527 113),(R Z7071 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3528⟩,⟨⟨(R u79 Z753 79),Z5113,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1832,(R Z6306 u94 94),Z1832,Z1832⟩,⟨(R u120 Z2793 120),Z7424,(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3799⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4366,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5284 u84 84),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2137,Z6788,Z2137,Z2137⟩,⟨(R Z3118 u116 116),(R Z7745 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4816,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,Z5606,Z1392,Z1392⟩,⟨Z2330,(R (R Z6971 u70 70) u94 94),Z2330,Z2330⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z4984 u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6000,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z7132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3594⟩,⟨⟨(R u79 Z787 79),Z5148,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1899,Z6474,Z1899,Z1899⟩,⟨Z2912,Z7479,Z2912,Z2912⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4490,Z88,Z88⟩,⟨Z1285,(R Z5457 u106 106),Z1285,Z1285⟩,⟨Z2153,(R (R Z6836 u94 94) u116 116),Z2153,Z2153⟩,⟨(R u127 Z3164 127),Z7810,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5709,Z1408,Z1408⟩,⟨Z2354,(R Z6993 u70 70),Z2354,Z2354⟩,Z3351⟩,⟨⟨Z690,(R Z5015 u76 76),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6072 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,Z7295,Z2655,Z2655⟩,Z3665⟩,⟨⟨(R Z941 u17 17),(R Z5208 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1931,(R Z6558 u116 116),Z1931,Z1931⟩,⟨Z2978,(R Z7631 u116 116),Z2978,Z2978⟩,Z3998⟩⟩,⟨⟨⟨Z160,(R Z4740 u76 76),Z160,Z160⟩,⟨Z1304,Z5524,Z1304,Z1304⟩,⟨Z2242,Z6880,Z2242,Z2242⟩,⟨Z3214,(R Z7852 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z484,Z4892,Z484,Z484⟩,⟨Z1452,Z5760,Z1452,Z1452⟩,⟨(R Z2398 u112 112),(R Z7026 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3434⟩,⟨⟨(R u15 Z731 15),(R Z5045 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u99 Z1797 99),Z6152,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2732 113),(R Z7352 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩,⟨⟨Z1023,(R Z5236 u84 84),Z1023,Z1023⟩,⟨Z1958,Z6700,Z1958,Z1958⟩,⟨(R Z3014 u106 106),Z7674,(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4082 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4218 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R Z5267 u84 84),Z1129,Z1129⟩,⟨Z2096,Z6747,Z2096,Z2096⟩,⟨Z3085,(R (R Z7720 u94 94) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u22 Z261 22),(R Z4774 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1370,Z5564,Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6934 u70 70),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z4959 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u22 Z1511 22),(R Z5841 u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2533 113),Z7106,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3540⟩,⟨⟨Z758,Z5127,Z758,Z758⟩,⟨(R u40 Z1837 40),Z6330,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z7432,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4402,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1235,(R (R Z5292 u84 84) u106 106),Z1235,Z1235⟩,⟨Z2141,(R Z6815 u116 116),Z2141,Z2141⟩,⟨(R Z3122 u116 116),(R Z7756 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z353,Z4824,Z353,Z353⟩,⟨Z1396,Z5623,Z1396,Z1396⟩,⟨Z2340,(R Z6978 u70 70),Z2340,Z2340⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),(R Z4993 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6024,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z7158,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5158 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u97 97),(R Z6496 u94 94),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2940 113),Z7488,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4522,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1290 18),(R Z5474 u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2162,Z6843,Z2162,Z2162⟩,⟨Z3177,Z7836,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4867,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5718 u106 106),Z1412,Z1412⟩,⟨(R u48 Z2360 48),(R (R Z6998 u70 70) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3378⟩,⟨⟨Z696,(R Z5021 u76 76),Z696,Z696⟩,⟨Z1736,(R Z6088 u70 70),Z1736,Z1736⟩,⟨(R Z2668 u56 56),(R Z7321 u94 94),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3697⟩,⟨⟨(R Z966 u84 84),(R Z5220 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1935 40),Z6608,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2989,(R (R Z7640 u94 94) u116 116),Z2989,Z2989⟩,Z4014⟩⟩,⟨⟨⟨Z174,(R Z4749 u76 76),Z174,Z174⟩,⟨(R u18 Z1308 18),Z5532,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 Z2248 48),(R Z6889 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3225 u94 94)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4910 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,(R Z5772 u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7030 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5063 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u99 Z1801 99),Z6244,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 Z2743 113),(R Z7359 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3759⟩,⟨⟨(R Z1070 u86 86),(R Z5241 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6718 u70 70),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u63 Z3024 63),Z7681,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4246 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1156 88),(R Z5271 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,Z6774,Z2121,Z2121⟩,⟨Z3094,(R Z7726 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z300,(R Z4778 u84 84),Z300,Z300⟩,⟨Z1377,(R Z5571 u106 106),Z1377,Z1377⟩,⟨Z2303,(R Z6940 u70 70),Z2303,Z2303⟩,(R u127 Z3257 127)⟩,⟨⟨Z585,(R Z4970 u76 76),Z585,Z585⟩,⟨(R u22 Z1515 22),(R Z5852 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z7118 u94 94),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3572⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5137,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u99 Z1853 99),Z6412,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u127 Z2846 127),(R Z7440 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4438,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1257 u17 17),(R Z5301 u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2145,Z6824,Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z7761,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4840,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1400,(R Z5656 u106 106),Z1400,Z1400⟩,⟨Z2344,(R (R Z6982 u70 70) u94 94),Z2344,Z2344⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z658 79),(R Z5003 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z6042 u70 70),Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z7162,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3620⟩,⟨⟨(R u22 (R u18 Z881 18) 22),Z5164,(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨(R Z1923 u97 97),(R Z6520 u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2952 113),(R Z7583 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4586,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1294,(R Z5493 u106 106),Z1294,Z1294⟩,⟨(R (R Z2214 u35 35) u47 47),Z6870,(R (R Z2214 u35 35) u47 47),(R (R Z2214 u35 35) u47 47)⟩,⟨Z3196,(R Z7840 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),Z4871,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z5730,Z1424,Z1424⟩,⟨(R u48 Z2364 48),(R Z7011 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3394⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5027 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1754,(R Z6100 u70 70),Z1754,Z1754⟩,⟨(R Z2672 u56 56),(R Z7340 u116 116),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3706⟩,⟨⟨(R u18 Z974 18),(R Z5225 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u40 Z1939 40),Z6624,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2995,Z7646,Z2995,Z2995⟩,Z4042⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4757,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1330,Z5536,Z1330,Z1330⟩,⟨(R u48 Z2253 48),(R Z6896 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3229 u94 94)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4923 u76 76) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),Z5794,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7035 u70 70) u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3465⟩,⟨⟨(R u79 Z745 79),(R Z5071 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6256,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2753,Z7387,Z2753,Z2753⟩,Z3763⟩,⟨⟨Z1075,(R Z5248 u84 84),Z1075,Z1075⟩,⟨(R u99 Z2016 99),(R Z6723 u70 70),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u127 Z3049 127),(R Z7685 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1162 88),(R Z5277 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6781,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3109,(R (R Z7730 u94 94) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z331 79),Z4804,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1387,Z5586,Z1387,Z1387⟩,⟨Z2326,(R Z6944 u70 70),Z2326,Z2326⟩,(R u127 Z3261 127)⟩,⟨⟨Z590,(R Z4977 u76 76),Z590,Z590⟩,⟨Z1519,Z5960,Z1519,Z1519⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7125 u94 94) u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3579⟩,⟨⟨(R u15 Z766 15),(R Z5141 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R Z6450 u94 94),Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z7448,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4474,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1265,(R Z5312 u84 84),Z1265,Z1265⟩,⟨Z2149,(R Z6829 u94 94),Z2149,Z2149⟩,⟨(R u127 Z3153 127),Z7765,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4851,Z406,Z406⟩,⟨Z1404,(R Z5673 u106 106),Z1404,Z1404⟩,⟨(R u48 Z2349 48),(R (R Z6988 u70 70) u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3323⟩,⟨⟨Z671,(R Z5010 u76 76),Z671,Z671⟩,⟨(R u88 Z1650 88),(R Z6056 u70 70),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2633 113),Z7168,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨Z922,(R Z5176 u106 106),Z922,Z922⟩,⟨(R u40 Z1927 40),Z6540,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2958 113),Z7592,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3978⟩⟩,⟨⟨⟨Z150,Z4642,Z150,Z150⟩,⟨Z1298,(R Z5514 u106 106),Z1298,Z1298⟩,⟨(R u99 Z2224 99),(R Z6875 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3203,Z7844,Z3203,Z3203⟩⟩,⟨⟨Z472,Z4881,Z472,Z472⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5737 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2384,(R Z7015 u70 70),Z2384,Z2384⟩,Z3417⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5036 u76 76) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1761 u97 97),(R Z6128 u94 94),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2717 49),(R Z7348 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3719⟩,⟨⟨(R u18 Z984 18),(R Z5229 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1943,Z6672,Z1943,Z1943⟩,⟨Z3006,Z7650,Z3006,Z3006⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5544 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u48 Z2259 48),(R Z6917 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z524 15),(R (R Z4928 u76 76) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,(R Z5800 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z7062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R u79 Z749 79),Z5103,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z6280,Z1818,Z1818⟩,⟨(R u120 Z2781 120),(R Z7392 u116 116),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3773⟩,⟨⟨(R u22 Z1084 22),(R Z5256 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z6728 u70 70) u116 116),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3057 127),(R Z7692 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4206 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5261 u84 84) u106 106),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R u40 Z2053 40) u56 56),Z6738,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨Z3071,(R Z7708 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R Z244 u70 70),(R Z4771 u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1364,Z5557,Z1364,Z1364⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6927 u70 70),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4935 u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1508 22),(R Z5817 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2529 113),Z7080,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3536⟩,⟨⟨(R u79 Z754 79),Z5114,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1834,(R Z6308 u94 94),Z1834,Z1834⟩,⟨(R Z2804 u86 86),Z7429,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3800⟩⟩,⟨⟨⟨Z35,Z4370,Z35,Z35⟩,⟨(R u120 (R u88 Z1218 88) 120),(R (R Z5285 u84 84) u106 106),(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨Z2138,(R Z6790 u116 116),Z2138,Z2138⟩,⟨(R Z3119 u116 116),Z7746,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4817,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,Z5608,Z1393,Z1393⟩,⟨Z2331,(R Z6972 u70 70),Z2331,Z2331⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z634 15),(R Z4985 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6008,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7133,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3595⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5152,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1901,Z6476,Z1901,Z1901⟩,⟨(R u49 Z2920 49),Z7481,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4494,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,Z5464,Z1286,Z1286⟩,⟨Z2154,(R Z6837 u94 94),Z2154,Z2154⟩,⟨(R u127 Z3165 127),Z7813,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,Z5715,Z1409,Z1409⟩,⟨Z2356,(R Z6995 u70 70),Z2356,Z2356⟩,Z3352⟩,⟨⟨Z691,(R Z5016 u76 76),Z691,Z691⟩,⟨Z1712,(R Z6080 u70 70),Z1712,Z1712⟩,⟨Z2656,(R Z7296 u94 94),Z2656,Z2656⟩,Z3666⟩,⟨⟨Z961,(R Z5212 u84 84),Z961,Z961⟩,⟨Z1932,Z6562,Z1932,Z1932⟩,⟨Z2981,(R Z7633 u94 94),Z2981,Z2981⟩,Z4002⟩⟩,⟨⟨⟨Z161,(R Z4742 u76 76),Z161,Z161⟩,⟨(R u18 Z1305 18),(R Z5525 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u48 Z2243 48),(R Z6881 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3217⟩,⟨⟨Z491,Z4897,Z491,Z491⟩,⟨Z1469,Z5767,Z1469,Z1469⟩,⟨(R Z2399 u106 106),(R Z7027 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3437⟩,⟨⟨(R u15 Z732 15),(R Z5059 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u99 Z1798 99),Z6156,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u113 Z2733 113),Z7354,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3739⟩,⟨⟨(R u22 Z1025 22),(R Z5237 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1967,(R Z6713 u70 70),Z1967,Z1967⟩,⟨(R Z3015 u106 106),Z7677,(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4222 u84 84),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1150 u24 24),(R Z5268 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2104,Z6764,Z2104,Z2104⟩,⟨Z3086,(R Z7723 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u22 Z263 22),(R Z4775 u84 84),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1371,(R Z5566 u106 106),Z1371,Z1371⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6935 u70 70) u94 94),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u127 Z3254 127)⟩,⟨⟨Z579,(R Z4966 u76 76),Z579,Z579⟩,⟨Z1512,(R Z5842 u106 106),Z1512,Z1512⟩,⟨(R u113 Z2534 113),(R Z7107 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3542⟩,⟨⟨(R u15 Z759 15),Z5128,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1838,(R Z6338 u116 116),Z1838,Z1838⟩,⟨(R u127 (R u120 Z2837 120) 127),Z7433,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4414,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1236,(R (R Z5293 u84 84) u106 106),Z1236,Z1236⟩,⟨Z2142,Z6817,Z2142,Z2142⟩,⟨(R Z3123 u116 116),Z7758,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u40 Z360 40),Z4829,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1397,Z5653,Z1397,Z1397⟩,⟨Z2341,(R (R Z6979 u70 70) u116 116),Z2341,Z2341⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4995 u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6028,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z7159,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3616⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z5159,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R Z1919 u97 97),(R Z6512 u94 94),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2943 113),(R Z7567 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4534,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1291,(R Z5481 u106 106),Z1291,Z1291⟩,⟨Z2189,Z6844,Z2189,Z2189⟩,⟨Z3183,(R Z7837 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z447 65),Z4868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5723,Z1413,Z1413⟩,⟨(R u48 Z2361 48),(R Z6999 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3380⟩,⟨⟨Z697,(R (R Z5022 u76 76) u106 106),Z697,Z697⟩,⟨Z1737,(R (R Z6092 u70 70) u116 116),Z1737,Z1737⟩,⟨(R Z2669 u56 56),(R Z7332 u94 94),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3699⟩,⟨⟨(R Z967 u84 84),(R Z5222 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1936 40),Z6612,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2990,(R Z7641 u94 94),Z2990,Z2990⟩,Z4018⟩⟩,⟨⟨⟨Z180,(R Z4751 u84 84),Z180,Z180⟩,⟨Z1317,Z5533,Z1317,Z1317⟩,⟨(R u48 Z2249 48),(R (R Z6890 u70 70) u94 94),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4912 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1492,Z5777,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7031 u70 70) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3456⟩,⟨⟨(R u79 Z742 79),(R Z5064 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u99 Z1808 99),Z6248,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 Z2744 113),Z7361,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3760⟩,⟨⟨(R Z1071 u86 86),(R Z5245 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6719 u70 70),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u63 Z3025 63),(R Z7682 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4250 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1158 88),(R Z5272 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,Z6775,Z2122,Z2122⟩,⟨Z3100,(R (R Z7727 u94 94) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z308 15),(R Z4779 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,Z5575,Z1381,Z1381⟩,⟨(R Z2316 u47 47),(R Z6941 u70 70),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u127 Z3258 127)⟩,⟨⟨Z586,(R Z4971 u76 76),Z586,Z586⟩,⟨Z1516,Z5882,Z1516,Z1516⟩,⟨Z2541,(R Z7122 u94 94),Z2541,Z2541⟩,Z3575⟩,⟨⟨(R u15 Z763 15),Z5138,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1859,Z6432,Z1859,Z1859⟩,⟨(R u127 Z2847 127),(R (R Z7441 u94 94) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4450,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1259 u17 17),(R Z5302 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2146,Z6825,Z2146,Z2146⟩,⟨(R u63 Z3140 63),Z7762,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4848,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1401,Z5661,Z1401,Z1401⟩,⟨Z2345,(R (R Z6984 u70 70) u94 94),Z2345,Z2345⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R u79 Z659 79),(R Z5004 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z6044 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),Z7163,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3632⟩,⟨⟨(R u22 (R u18 Z882 18) 22),Z5166,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1924,(R (R Z6524 u94 94) u116 116),Z1924,Z1924⟩,⟨(R u113 Z2953 113),(R Z7584 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4590,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1295,Z5510,Z1295,Z1295⟩,⟨(R u99 Z2217 99),Z6872,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3199,(R Z7841 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z455,Z4874,Z455,Z455⟩,⟨Z1427,Z5731,Z1427,Z1427⟩,⟨Z2367,(R Z7012 u70 70),Z2367,Z2367⟩,Z3395⟩,⟨⟨(R Z719 u70 70),(R Z5028 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1757,Z6108,Z1757,Z1757⟩,⟨(R Z2673 u56 56),Z7341,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3708⟩,⟨⟨Z978,(R Z5226 u84 84),Z978,Z978⟩,⟨(R u40 Z1940 40),Z6628,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2998,Z7647,Z2998,Z2998⟩,Z4046⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4758,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5540,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u48 Z2254 48),(R (R Z6898 u70 70) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u63 Z3233 63)⟩,⟨⟨Z512,(R (R Z4924 u76 76) u84 84),Z512,Z512⟩,⟨(R Z1497 u94 94),Z5795,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),(R Z7036 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3488⟩,⟨⟨(R u79 Z746 79),(R Z5072 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6264,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u22 Z2762 22),Z7388,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3764⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),(R Z5249 u84 84),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z2027 u104 104),(R Z6725 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3050 127),(R Z7686 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R (R Z5278 u84 84) u106 106),Z1167,Z1167⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6782 u94 94),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3110,(R (R Z7731 u94 94) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z335 79),Z4805,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,(R Z5591 u106 106),Z1388,Z1388⟩,⟨Z2327,(R Z6945 u70 70),Z2327,Z2327⟩,(R u127 Z3263 127)⟩,⟨⟨Z591,(R Z4980 u76 76),Z591,Z591⟩,⟨(R u22 Z1520 22),Z5968,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2546 49),(R Z7126 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5143,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1893,(R Z6452 u94 94),Z1893,Z1893⟩,⟨(R u120 (R u88 Z2889 88) 120),(R Z7450 u116 116),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4478,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1268,Z5422,Z1268,Z1268⟩,⟨Z2150,(R Z6833 u94 94),Z2150,Z2150⟩,⟨(R u127 Z3154 127),(R Z7766 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4852 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1405,Z5679,Z1405,Z1405⟩,⟨(R u48 Z2350 48),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3324⟩,⟨⟨Z686,(R Z5011 u76 76),Z686,Z686⟩,⟨(R Z1655 u94 94),(R (R Z6058 u70 70) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R u99 Z2634 99) 113),Z7169,(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,Z3641⟩,⟨⟨Z925,(R Z5177 u106 106),Z925,Z925⟩,⟨(R u40 Z1928 40),Z6548,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2961,Z7596,Z2961,Z2961⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z152,(R Z4733 u76 76),Z152,Z152⟩,⟨(R u18 Z1299 18),Z5515,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u99 Z2229 99),Z6876,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3208,Z7845,Z3208,Z3208⟩⟩,⟨⟨Z475,(R Z4883 u106 106),Z475,Z475⟩,⟨(R (R Z1445 u76 76) u84 84),Z5752,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2394,(R Z7022 u70 70),Z2394,Z2394⟩,Z3418⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5037 u76 76) u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6132,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2719 49),(R Z7349 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3722⟩,⟨⟨(R u18 Z985 18),(R Z5230 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1944,Z6676,Z1944,Z1944⟩,⟨Z3009,Z7651,Z3009,Z3009⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4766,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5545,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u48 Z2260 48),(R Z6920 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z525 15),(R (R Z4929 u76 76) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1504,(R Z5801 u106 106),Z1504,Z1504⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7065 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3496⟩,⟨⟨(R u79 Z750 79),Z5104,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1829 40),Z6286,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u120 Z2782 120),(R Z7395 u116 116),(R u120 Z2782 120),(R u120 Z2782 120)⟩,Z3793⟩,⟨⟨(R u22 Z1085 22),(R Z5257 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6729 u70 70),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3061 127),(R Z7693 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4210 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1096 22),(R Z5262 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨Z3073,(R Z7718 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z256,(R Z4772 u84 84),Z256,Z256⟩,⟨Z1366,Z5558,Z1366,Z1366⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6929 u70 70) u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z4936 u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1509 22),(R Z5818 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2530 113),Z7095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3538⟩,⟨⟨(R u79 Z755 79),Z5118,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1835 40),Z6310,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2806,Z7430,Z2806,Z2806⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4374,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5290 u84 84),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2139,Z6791,Z2139,Z2139⟩,⟨Z3120,Z7754,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z346 79),Z4818,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,Z5617,Z1394,Z1394⟩,⟨Z2338,(R Z6974 u70 70),Z2338,Z2338⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z645 79),(R Z4989 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6012,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7134 u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5156,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1905,(R Z6482 u116 116),Z1905,Z1905⟩,⟨(R u49 Z2921 49),Z7484,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1287,(R Z5466 u106 106),Z1287,Z1287⟩,⟨Z2155,(R Z6838 u94 94),Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R Z7815 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4861 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5716,Z1410,Z1410⟩,⟨Z2358,(R Z6996 u70 70),Z2358,Z2358⟩,Z3357⟩,⟨⟨Z694,(R Z5019 u76 76),Z694,Z694⟩,⟨Z1733,(R Z6082 u70 70),Z1733,Z1733⟩,⟨Z2657,(R Z7304 u116 116),Z2657,Z2657⟩,Z3668⟩,⟨⟨(R Z964 u84 84),(R Z5213 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1933,Z6564,Z1933,Z1933⟩,⟨Z2984,(R Z7638 u94 94),Z2984,Z2984⟩,Z4006⟩⟩,⟨⟨⟨Z164,(R (R Z4744 u76 76) u106 106),Z164,Z164⟩,⟨(R u18 Z1306 18),Z5530,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2246,Z6883,Z2246,Z2246⟩,Z3220⟩,⟨⟨Z502,(R (R Z4904 u76 76) u84 84),Z502,Z502⟩,⟨Z1471,(R Z5768 u106 106),Z1471,Z1471⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z7028 u70 70) u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3439⟩,⟨⟨(R u15 Z735 15),(R Z5061 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u99 Z1799 99),Z6168,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2738 113),Z7356,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3756⟩,⟨⟨(R u22 Z1031 22),(R Z5238 u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6715 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z3016 u106 106),(R Z7679 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R Z4094 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4226 u84 84) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1153 u24 24),(R Z5269 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,Z6767,Z2107,Z2107⟩,⟨Z3087,(R (R Z7724 u94 94) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u22 Z267 22),(R Z4776 u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1375,(R Z5567 u106 106),Z1375,Z1375⟩,⟨Z2295,(R Z6936 u70 70),Z2295,Z2295⟩,(R u127 Z3255 127)⟩,⟨⟨Z580,(R Z4968 u76 76),Z580,Z580⟩,⟨Z1513,(R Z5845 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2536 113),Z7113,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3543⟩,⟨⟨(R u15 Z760 15),Z5129,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u99 Z1846 99),Z6404,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z7434 u94 94),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4418,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1247,(R (R Z5296 u84 84) u106 106),Z1247,Z1247⟩,⟨Z2143,(R Z6818 u94 94),Z2143,Z2143⟩,⟨Z3124,Z7759,Z3124,Z3124⟩⟩,⟨⟨Z364,(R Z4831 u106 106),Z364,Z364⟩,⟨Z1398,Z5654,Z1398,Z1398⟩,⟨Z2342,(R Z6980 u70 70),Z2342,Z2342⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z656 79),(R Z5001 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R Z6032 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7160 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3618⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z5160,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R Z1920 u97 97),(R Z6514 u94 94),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2946 113),Z7577,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1292,(R Z5488 u106 106),Z1292,Z1292⟩,⟨(R (R Z2210 u35 35) u47 47),(R Z6845 u116 116),(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨Z3189,Z7838,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z449 65),(R Z4869 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,Z5724,Z1414,Z1414⟩,⟨(R u48 Z2362 48),(R Z7000 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3392⟩,⟨⟨Z704,(R Z5023 u76 76),Z704,Z704⟩,⟨Z1750,(R Z6094 u70 70),Z1750,Z1750⟩,⟨(R Z2670 u56 56),Z7338,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3701⟩,⟨⟨(R u18 Z972 18),(R Z5223 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u40 Z1937 40),Z6614,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2991,(R Z7642 u94 94),Z2991,Z2991⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4754,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1318,Z5534,Z1318,Z1318⟩,⟨Z2251,(R Z6891 u70 70),Z2251,Z2251⟩,(R Z3227 u94 94)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4914 u76 76) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),(R Z5789 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7032 u70 70),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3458⟩,⟨⟨(R u79 Z743 79),(R Z5065 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u99 Z1811 99),(R Z6250 u94 94),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2745 113),(R Z7385 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3761⟩,⟨⟨(R Z1072 u86 86),(R Z5246 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,(R (R Z6720 u70 70) u94 94),Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z7683,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4314,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1159 88),(R Z5275 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2125,(R Z6776 u116 116),Z2125,Z2125⟩,⟨Z3101,(R Z7728 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R Z4782 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,Z5579,Z1382,Z1382⟩,⟨(R Z2318 u47 47),(R Z6942 u70 70),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3259 127)⟩,⟨⟨Z588,(R (R Z4972 u76 76) u106 106),Z588,Z588⟩,⟨(R u22 Z1517 22),Z5914,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2543 49),(R Z7123 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3577⟩,⟨⟨(R u15 Z764 15),Z5139,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6444,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7442 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4466,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1262,(R Z5305 u84 84),Z1262,Z1262⟩,⟨Z2147,(R Z6826 u116 116),Z2147,Z2147⟩,⟨(R u127 Z3151 127),(R Z7763 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4849,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1402,Z5662,Z1402,Z1402⟩,⟨Z2347,(R (R Z6986 u70 70) u94 94),Z2347,Z2347⟩,Z3317⟩,⟨⟨(R u79 Z660 79),(R (R Z5005 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z6052 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z7166,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5171,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u40 Z1925 40),(R Z6528 u94 94),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2955 113),(R (R Z7585 u94 94) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3915⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4594 u106 106),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u18 Z1296 18),Z5511,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2218,Z6873,Z2218,Z2218⟩,⟨Z3200,Z7842,Z3200,Z3200⟩⟩,⟨⟨Z459,Z4875,Z459,Z459⟩,⟨Z1433,(R Z5732 u106 106),Z1433,Z1433⟩,⟨Z2382,(R (R Z7013 u70 70) u116 116),Z2382,Z2382⟩,Z3397⟩,⟨⟨(R Z720 u94 94),(R (R Z5029 u76 76) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6120,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2706 49),(R Z7343 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3716⟩,⟨⟨Z979,(R Z5227 u84 84),Z979,Z979⟩,⟨Z1941,Z6656,Z1941,Z1941⟩,⟨Z3002,Z7648,Z3002,Z3002⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4759,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5541,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u48 Z2255 48),(R Z6899 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z4926 u76 76) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,(R Z5796 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z7057 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨(R u79 Z747 79),Z5093,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6272,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u22 Z2773 22),(R Z7389 u116 116),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3765⟩,⟨⟨(R u22 (R u18 Z1082 18) 22),(R (R Z5251 u84 84) u106 106),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6726 u70 70),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z3051 127),(R Z7689 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4342 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,(R Z5280 u84 84),Z1171,Z1171⟩,⟨(R (R Z2134 u97 97) u106 106),Z6783,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3113,(R Z7732 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z340 79),(R Z4806 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,Z5598,Z1389,Z1389⟩,⟨Z2328,(R (R Z6960 u70 70) u94 94),Z2328,Z2328⟩,(R u63 Z3265 63)⟩,⟨⟨Z618,(R Z4981 u76 76),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5988 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z7127 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5146,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1894,Z6454,Z1894,Z1894⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7451,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4482,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1282,(R Z5424 u106 106),Z1282,Z1282⟩,⟨Z2151,(R Z6834 u94 94),Z2151,Z2151⟩,⟨(R u127 Z3162 127),(R Z7767 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4857,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1406,Z5707,Z1406,Z1406⟩,⟨(R u48 Z2351 48),(R (R Z6990 u70 70) u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3325⟩,⟨⟨Z688,(R Z5012 u76 76),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6060 u70 70) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7170 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨Z926,Z5186,Z926,Z926⟩,⟨Z1929,Z6552,Z1929,Z1929⟩,⟨Z2965,Z7622,Z2965,Z2965⟩,Z3990⟩⟩,⟨⟨⟨Z158,(R (R Z4734 u76 76) u84 84),Z158,Z158⟩,⟨(R u18 Z1302 18),Z5521,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u99 Z2235 99),(R Z6878 u116 116),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3209,(R Z7846 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z478,(R Z4884 u106 106),Z478,Z478⟩,⟨(R (R Z1446 u76 76) u84 84),Z5753,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7024 u70 70) u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3420⟩,⟨⟨(R u15 Z726 15),(R (R Z5040 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6140,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2727 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3724⟩,⟨⟨(R u18 Z986 18),(R Z5233 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1955,(R Z6680 u116 116),Z1955,Z1955⟩,⟨(R Z3012 u106 106),Z7665,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z5549,Z1341,Z1341⟩,⟨(R u48 Z2261 48),(R (R Z6921 u70 70) u94 94),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1505 22),Z5805,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2525 113),Z7067,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨(R u79 Z751 79),Z5106,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1830 40),Z6292,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 Z2790 120),(R Z7412 u94 94),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3794⟩,⟨⟨(R u22 Z1086 22),(R Z5258 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6730 u70 70),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3062 127),(R (R Z7694 u94 94) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4194 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26703 ok26703)
