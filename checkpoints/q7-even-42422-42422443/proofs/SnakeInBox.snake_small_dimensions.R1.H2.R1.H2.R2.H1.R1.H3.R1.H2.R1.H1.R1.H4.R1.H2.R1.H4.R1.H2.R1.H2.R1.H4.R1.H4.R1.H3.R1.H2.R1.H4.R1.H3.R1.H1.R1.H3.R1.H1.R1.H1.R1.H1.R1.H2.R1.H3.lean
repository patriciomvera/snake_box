import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s16460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112160655343644) (lf 57349) (lf 57349)) (node (lf 32439284441139) (lf 122609640030276) (lf 32439284441139) (lf 32439284441139)) (lf 876647) (lf 3277117)) (node (node (lf 2885804043) (lf 6863008549512073887796) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023605) (lf 891787497708158984) (lf 66524816023605) (lf 66524816023605)) (lf 15906726091) (lf 3473791)) (node (node (lf 3691175955) (lf 1117010368754810966) (lf 3691175955) (lf 3691175955)) (node (lf 1459221259480481796) (lf 91264028999718) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9150697582724241866934) (lf 109963646361658)) (node (node (lf 1564823) (lf 860280998456541222) (lf 1564823) (lf 1564823)) (lf 133605092909203) (lf 9445859000902036996286) (lf 138552156323856))) (node (node (node (lf 1204363) (lf 112160655540252) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 122608835002438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990819) (lf 3260743)) (node (node (lf 112710479093899) (lf 1117002670831239220) (lf 112710479093899) (lf 112710479093899)) (node (lf 67624059232307) (lf 747674507984289804) (lf 67624059232307) (lf 67624059232307)) (lf 1941733) (lf 89620666875928)) (node (node (lf 1946378251) (lf 127558314950719) (lf 1946378251) (lf 1946378251)) (node (lf 8486466154191170060422) (lf 93463052255274) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056315) (lf 136352864952440)) (node (node (lf 1466531) (lf 1044957720237375526) (lf 1466531) (lf 1466531)) (lf 1108007568553951430) (lf 3285391) (lf 113254932480024))) (node (node (node (lf 10000375941) (lf 819754091852234792) (lf 10000375941) (lf 10000375941)) (node (lf 12349513906) (lf 122610311397468) (lf 12349513906) (lf 12349513906)) (lf 7047274567) (lf 3514795)) (node (node (lf 1140973581) (lf 1117002670965456950) (lf 1140973581) (lf 1140973581)) (node (lf 33539064504349) (lf 828743699323617300) (lf 33539064504349) (lf 33539064504349)) (lf 2105581) (lf 837759151358033948)) (node (node (lf 51131384569869) (lf 105012488208392) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314784459) (lf 1044936275599589432) (lf 129207314784459) (lf 129207314784459)) (lf 2072701) (lf 117653515730960)) (node (node (lf 1035927981061849222) (lf 122607492595762) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 138003542139083) (lf 3375385) (lf 109963377033240))) (node (node (node (lf 1122313) (lf 13691846696) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 8117315064743311228936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712016103) (lf 3277173)) (node (node (lf 14161240211) (lf 113263388508224) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 6567806593440074252326) (lf 1564855) (lf 1564855)) (lf 13724918087124272316468) (lf 102265520603182)) (node (node (lf 990879889489035404) (lf 860285395295158292) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1695823) (lf 7785349180) (lf 1695823) (lf 1695823)) (lf 974959) (lf 1116992771199516688)) (node (node (lf 15772115115) (lf 12818350140) (lf 15772115115) (lf 15772115115)) (lf 16980353229) (lf 3326245) (lf 136352864600088)))) (node (node (node (node (lf 90119) (lf 6862999529118679597084) (lf 90119) (lf 90119)) (node (lf 11289920815357227335731) (lf 127556167467076) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 13060808272824844976194) (lf 3440961)) (node (node (lf 11476770955) (lf 9150404814656219037748) (lf 11476770955) (lf 11476770955)) (node (lf 35737953443865) (lf 1062924286098374664) (lf 35737953443865) (lf 35737953443865)) (lf 16846250187) (lf 10939293736)) (node (node (lf 14429642887) (lf 963883583645859918) (lf 14429642887) (lf 14429642887)) (node (lf 12027736546106338197510) (lf 1044926379994873894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528306077753) (lf 1116994973108994106)) (node (node (lf 2214830097) (lf 860288695038050342) (lf 2214830097) (lf 2214830097)) (lf 14765670548) (lf 8658067521) (lf 85766202163224))) (node (node (node (lf 1089541) (lf 927851484870721564) (lf 1089541) (lf 1089541)) (node (lf 33538661834773) (lf 1044957722653294666) (lf 33538661834773) (lf 33538661834773)) (lf 7852597349) (lf 3244369)) (node (node (lf 13758472325) (lf 1117004869854494772) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558541550665754) (lf 8560117989505461846028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980484301) (lf 13423108120)) (node (node (lf 10537361555) (lf 860288693024784392) (lf 10537361555) (lf 10537361555)) (node (lf 13490503816) (lf 828760191998033970) (lf 13490503816) (lf 13490503816)) (lf 8255332411) (lf 119860458971226)) (node (node (lf 160535408869380) (lf 122606955561002) (lf 160535408869380) (lf 160535408869380)) (lf 9076798001593970114710) (lf 3211529) (lf 138546786926616))) (node (node (node (lf 4764803079) (lf 100059853537320) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796967) (lf 129757338304620) (lf 31339772796967) (lf 31339772796967)) (lf 15638257863) (lf 3211625)) (node (node (lf 3422724115) (lf 112162668806202) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311925) (lf 891794094777925652) (lf 68723839311925) (lf 68723839311925)) (lf 7852679251) (lf 927831143905607708)) (node (node (lf 85837127663781805736280076) (lf 122604942229516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8043708269824413548682) (lf 1044936275599753272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68727329235005) (lf 109961631989776)) (node (node (lf 57728185999399) (lf 1062954527366152242) (lf 57728185999399) (lf 57728185999399)) (lf 9224371956933029675162) (lf 3391773) (lf 102258876825624))) (node (node (node (lf 9739988966106397196292) (lf 138551887888424) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737953558581) (lf 765686707470549000) (lf 35737953558581) (lf 35737953558581)) (lf 15638241481) (lf 3375481)) (node (node (lf 29139004497941) (lf 1117005965339246656) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788228421268288241696) (lf 8707628905994274553894) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121147447) (lf 138549404860462)) (node (node (lf 221207) (lf 105013293121556) (lf 221207) (lf 221207)) (node (lf 999912930287337614) (lf 127551134302268) (lf 999912930287337614) (lf 999912930287337614)) (lf 2105583) (lf 13690732560)) (node (node (lf 1941675) (lf 12818513980) (lf 1941675) (lf 1941675)) (lf 1135028616763637916) (lf 3260715) (lf 119860458373144)))) (node (node (node (node (lf 1138821) (lf 9297969746852769595420) (lf 1138821) (lf 1138821)) (node (lf 100617462112403) (lf 12818743364) (lf 100617462112403) (lf 100617462112403)) (lf 1876131) (lf 3547567)) (node (node (lf 13624500363) (lf 9297996781644673400884) (lf 13624500363) (lf 13624500363)) (node (lf 136901614297269) (lf 909801897425715208) (lf 136901614297269) (lf 136901614297269)) (lf 1941613) (lf 89620666875920)) (node (node (lf 84626873552489231146975240) (lf 981902380201885782) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127008023060679) (lf 8707773021182350671910) (lf 127008023060679) (lf 127008023060679)) (lf 136905775456441) (lf 113260637044800)) (node (node (lf 4362346521) (lf 105014501081126) (lf 4362346521) (lf 4362346521)) (lf 1802388) (lf 17249050873) (lf 1116978477548142616))) (node (node (node (lf 1409392645) (lf 927853683893977116) (lf 1409392645) (lf 1409392645)) (node (lf 4094107701) (lf 122609640308818) (lf 4094107701) (lf 4094107701)) (lf 7315693637) (lf 3440987)) (node (node (lf 3154255887) (lf 9150548929844295155764) (lf 3154255887) (lf 3154255887)) (node (lf 855786745484361882) (lf 76971720081420) (lf 855786745484361882) (lf 855786745484361882)) (lf 1958123) (lf 117658683621400)) (node (node (lf 12550627475) (lf 122604673859592) (lf 12550627475) (lf 12550627475)) (node (lf 15570903176) (lf 97864319991858) (lf 15570903176) (lf 15570903176)) (lf 16980599003) (lf 1117010366271782998)) (node (node (lf 30239724216359) (lf 122606955954218) (lf 30239724216359) (lf 30239724216359)) (lf 8120901657) (lf 3293453) (lf 819754091852234776))) (node (node (node (lf 10134560903) (lf 102258876825640) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 630578720528236552) (lf 65424633258023) (lf 65424633258023)) (lf 16577781959) (lf 3178861)) (node (node (lf 5570256915) (lf 1135017069743407162) (lf 5570256915) (lf 5570256915)) (node (lf 11658900736126696767540) (lf 1062930883168141332) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16577880275) (lf 1134996726765027356)) (node (node (lf 121506572230797) (lf 1004418175020449804) (lf 121506572230797) (lf 121506572230797)) (node (lf 130306960629963) (lf 1062950674914705464) (lf 130306960629963) (lf 130306960629963)) (lf 114852675792886373586534460) (lf 4295294992)) (node (node (lf 7046766601) (lf 105015709040696) (lf 7046766601) (lf 7046766601)) (lf 8389369947) (lf 3440927) (lf 113254932676632))) (node (node (node (lf 109960357789828) (lf 1117010363385823272) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558569) (lf 801715506368626696) (lf 35737953558569) (lf 35737953558569)) (lf 7449976939) (lf 3187075)) (node (node (lf 12147925139) (lf 113263389507662) (lf 12147925139) (lf 12147925139)) (node (lf 581699) (lf 8117369124431514189862) (lf 581699) (lf 581699)) (lf 16712130791) (lf 1116991674574110772)) (node (node (lf 1319063) (lf 1004418175557320724) (lf 1319063) (lf 1319063)) (node (lf 22549217296) (lf 7785349188) (lf 22549217296) (lf 22549217296)) (lf 2056431) (lf 117661166649360)) (node (node (lf 25841409253391) (lf 127558314950716) (lf 25841409253391) (lf 25841409253391)) (lf 761945) (lf 3162419) (lf 1117005965339246616)))) (node (node (node (node (lf 1138823) (lf 918836589034422300) (lf 1138823) (lf 1138823)) (node (lf 6863008549520194945170) (lf 122608834773062) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1892515) (lf 3260741)) (node (node (lf 1206980094371930122) (lf 1135006070465888308) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16644513974) (lf 8707908112678497615880) (lf 16644513974) (lf 16644513974)) (lf 200119438647396) (lf 13423370256)) (node (node (lf 84628054252200188107210760) (lf 9150548944137946316878) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007486173319) (lf 8707908129171172032550) (lf 127007486173319) (lf 127007486173319)) (lf 140754200477880) (lf 138549404860480)) (node (node (lf 532513) (lf 945860936248999974) (lf 532513) (lf 532513)) (lf 65426915254343) (lf 3187075) (lf 102258474024984))) (node (node (node (lf 4630683653) (lf 1135019266753396764) (lf 4630683653) (lf 4630683653)) (node (lf 7852236853) (lf 12818743384) (lf 7852236853) (lf 7852236853)) (lf 827461) (lf 3375457)) (node (node (lf 5301985295) (lf 112162400370742) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 765693304540315668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911055) (lf 89620666974236)) (node (node (lf 1286173) (lf 122604674023432) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 1062950674377441336) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846250203) (lf 100059182202896)) (node (node (lf 100066766635142) (lf 122607492431922) (lf 100066766635142) (lf 100066766635142)) (lf 12765696388745191309338) (lf 3490065) (lf 927840484519739416))) (node (node (node (lf 13355835527) (lf 13690732584) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 666607519426314248) (lf 101717107957911) (lf 101717107957911)) (lf 1908841) (lf 3342701)) (node (node (lf 12013707411) (lf 13691846720) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 909808496374530068) (lf 516155) (lf 516155)) (lf 16309182643) (lf 13691543592)) (node (node (lf 720662262378037388) (lf 122604942688268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129757137707210) (lf 108857557303356) (lf 129757137707210) (lf 129757137707210)) (lf 1153060609606910172) (lf 13690585104)) (node (node (lf 58827831894059) (lf 122607895248952) (lf 58827831894059) (lf 58827831894059)) (lf 14832853197) (lf 3195173) (lf 13691846680))) (node (node (node (lf 1138699) (lf 13422297134) (lf 1138699) (lf 1138699)) (node (lf 66524279136297) (lf 8560117987306438590472) (lf 66524279136297) (lf 66524279136297)) (lf 7449960523) (lf 3416479)) (node (node (lf 810733704834072708) (lf 138552156946556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663171) (lf 828753596807315494) (lf 1663171) (lf 1663171)) (lf 16577880247) (lf 112162401181750)) (node (node (lf 1269903) (lf 1044957719029415956) (lf 1269903) (lf 1269903)) (lf 14430134419) (lf 2023647) (lf 113263388508176)) (node (node (lf 11142328850567594852390) (lf 122608834625604) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1585337443753328672) (lf 3424567) (lf 1135043453861691416))))) (node (node (node (node (node (lf 90117) (lf 1116978477548240924) (lf 90117) (lf 90117)) (node (lf 32439284424723) (lf 12818513988) (lf 32439284424723) (lf 32439284424723)) (lf 942183) (lf 3350935)) (node (node (lf 5033517067) (lf 819754092523339828) (lf 5033517067) (lf 5033517067)) (node (lf 31339638497305) (lf 74772696760328) (lf 31339638497305) (lf 31339638497305)) (lf 15906726059) (lf 3506559)) (node (node (lf 12282159251) (lf 1135024767264325718) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 909818389160493094) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2039929) (lf 112162669617210)) (node (node (lf 1826967) (lf 1004396186532397094) (lf 1826967) (lf 1826967)) (lf 8929206034056095482002) (lf 2105473) (lf 1117010363385823248))) (node (node (node (lf 1335435) (lf 1116978477548437532) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 122609103208522) (lf 1482805) (lf 1482805)) (lf 8929278100447367282850) (lf 3342663)) (node (node (lf 13758472331) (lf 1135017069340753972) (lf 13758472331) (lf 13758472331)) (node (lf 32439015923739) (lf 8560036924712169029644) (lf 32439015923739) (lf 32439015923739)) (lf 16980484301) (lf 100066497314840)) (node (node (lf 3959660571) (lf 1004393985495842824) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 990885382684377130) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389615723) (lf 136352865214584)) (node (node (lf 3557105669) (lf 105014501474342) (lf 3557105669) (lf 3557105669)) (lf 999917328870719638) (lf 3293443) (lf 117653515862040))) (node (node (node (lf 81373256810629) (lf 98960341893160) (lf 81373256810629) (lf 81373256810629)) (node (lf 12148162708) (lf 1062977070374420584) (lf 12148162708) (lf 12148162708)) (lf 7047274535) (lf 3539297)) (node (node (lf 1140957193) (lf 1135017069474971702) (lf 1140957193) (lf 1140957193)) (node (lf 68723570860085) (lf 828743699860488212) (lf 68723570860085) (lf 68723570860085)) (lf 2105577) (lf 89620667170844)) (node (node (lf 85835946946058649289785356) (lf 122604674252808) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129207314800843) (lf 1062950674377506872) (lf 129207314800843) (lf 129207314800843)) (lf 70926889558077) (lf 136347495104528)) (node (node (lf 3825541159) (lf 1004423675128807474) (lf 3825541159) (lf 3825541159)) (lf 138003407855819) (lf 3424537) (lf 112162400288792))) (node (node (node (lf 22541129293831) (lf 113263120072744) (lf 22541129293831) (lf 22541129293831)) (node (lf 9076653869361651826838) (lf 8560036922513145774088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257865) (lf 3309941)) (node (node (lf 14161436819) (lf 119860458373184) (lf 14161436819) (lf 14161436819)) (node (lf 70922862567481) (lf 6789167522324991524902) (lf 70922862567481) (lf 70922862567481)) (lf 13724936101522781798452) (lf 10939269166)) (node (node (lf 270363) (lf 1004400583371014164) (lf 270363) (lf 270363)) (node (lf 5302214727) (lf 1044956066809086012) (lf 5302214727) (lf 5302214727)) (lf 14093889000144529899582) (lf 102258876825616)) (node (node (lf 15771984011) (lf 14965833788) (lf 15771984011) (lf 15771984011)) (lf 14832738461) (lf 3424553) (lf 138551887888408)))) (node (node (node (node (lf 155659) (lf 810733699129049116) (lf 155659) (lf 155659)) (node (lf 11289920813158069854226) (lf 127558314950724) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1892581) (lf 3473729)) (node (node (lf 13624254603) (lf 9297978767246163886132) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023593) (lf 74774575808520) (lf 66524816023593) (lf 66524816023593)) (lf 16846250155) (lf 102265520676922)) (node (node (lf 14429905047) (lf 981897982155374670) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504384708614) (lf 1062940778772791334) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66528305946681) (lf 1135009371618508858)) (node (node (lf 4362346525) (lf 1004403883113906214) (lf 4362346525) (lf 4362346525)) (lf 14765670548) (lf 1056889) (lf 109961631989784))) (node (node (node (lf 872488965) (lf 963880281889751068) (lf 872488965) (lf 872488965)) (node (lf 3557187605) (lf 122609103437898) (lf 3557187605) (lf 3557187605)) (lf 7047258181) (lf 3359063)) (node (node (lf 13758603405) (lf 1135019268364009524) (lf 13758603405) (lf 13758603405)) (node (lf 94905178124558541550600218) (lf 76971720015884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449960495) (lf 13423370264)) (node (node (lf 10537361547) (lf 105012487749640) (lf 10537361547) (lf 10537361547)) (node (lf 127556839325832) (lf 828760195756130354) (lf 127556839325832) (lf 127556839325832)) (lf 8255135803) (lf 136353133387896)) (node (node (lf 1315106070263562244) (lf 1004411579963850794) (lf 1315106070263562244) (lf 1315106070263562244)) (lf 8120901719) (lf 3293449) (lf 13690585112))) (node (node (node (lf 2617368583) (lf 109963377033256) (lf 2617368583) (lf 2617368583)) (node (lf 31339772698647) (lf 6789032397843495747592) (lf 31339772698647) (lf 31339772698647)) (lf 15638257831) (lf 3228009)) (node (node (lf 5570207763) (lf 1116994970222854202) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 909808493555843092) (lf 68723839311901) (lf 68723839311901)) (lf 7852679219) (lf 963859940924637212)) (node (node (lf 85837127663780156267462668) (lf 105012756250636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8634004080183119200394) (lf 1062950674377670712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68726792364093) (lf 112160655245328)) (node (node (lf 57727112241161) (lf 122607492825138) (lf 57727112241161) (lf 57727112241161)) (lf 9224371956933029609626) (lf 3490077) (lf 1135009369000722456))) (node (node (node (lf 9740061023700435124228) (lf 113263388508200) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772813353) (lf 765686709349597192) (lf 31339772813353) (lf 31339772813353)) (lf 16712016073) (lf 3424633)) (node (node (lf 10182836929063844724740) (lf 1117010363385823296) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11806492703664705601568) (lf 801731997163995174) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7986896951) (lf 837768497676632116)) (node (node (lf 221199) (lf 122605479165972) (lf 221199) (lf 221199)) (node (lf 1071978770998050958) (lf 111056580591684) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2105567) (lf 136347495432208)) (node (node (lf 15906201741) (lf 14965997628) (lf 15906201741) (lf 15906201741)) (lf 1827035) (lf 3309867) (lf 136353133035544)))) (node (node (node (node (lf 1204357) (lf 918834390011133980) (lf 1204357) (lf 1204357)) (node (lf 133602945179827) (lf 14966227012) (lf 133602945179827) (lf 133602945179827)) (lf 1925351) (lf 3178821)) (node (node (lf 1155085) (lf 109963242897460) (lf 1155085) (lf 1155085)) (node (lf 12416630964) (lf 1044909887320686600) (lf 12416630964) (lf 12416630964)) (lf 200118431989860) (lf 10939121680)) (node (node (lf 84628054144109948558278664) (lf 1117010369023246422) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118210990497927) (lf 1044926379995103270) (lf 118210990497927) (lf 118210990497927)) (lf 141303956185273) (lf 117658683621440)) (node (node (lf 270361) (lf 122606687125542) (lf 270361) (lf 270361)) (lf 1761367) (lf 2105597) (lf 1134992876326060056))) (node (node (node (lf 106501) (lf 963882480913006620) (lf 106501) (lf 106501)) (node (lf 3825639445) (lf 122610311200856) (lf 3825639445) (lf 3825639445)) (lf 893029) (lf 3490139)) (node (node (lf 5301739535) (lf 9150566944242804670516) (lf 5301739535) (lf 5301739535)) (node (lf 1126004372998078634) (lf 990868890010189836) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1958119) (lf 117660831105048)) (node (node (lf 12550627467) (lf 891817738707189768) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 101159633649720) (lf 1663051) (lf 1663051)) (lf 16980598971) (lf 1135026963804553306)) (node (node (lf 25841275035655) (lf 105015306321970) (lf 25841275035655) (lf 25841275035655)) (lf 51133398278219) (lf 3326221) (lf 98960341893144))) (node (node (node (lf 11208302727) (lf 109963645501480) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855654) (lf 6789068426640514777096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16577781927) (lf 3244397)) (node (node (lf 5570453523) (lf 1135019268766662714) (lf 5570453523) (lf 5570453523)) (node (lf 11658900734477227950108) (lf 81371645575188) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16577880243) (lf 102265520603176)) (node (node (lf 88521223348365) (lf 122604942458892) (lf 88521223348365) (lf 88521223348365)) (node (lf 121509793849485) (lf 5906137148) (lf 121509793849485) (lf 121509793849485)) (lf 1153060609606910172) (lf 13422100496)) (node (node (lf 10920940896786378440712) (lf 122607895085112) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 6241869853) (lf 3490079) (lf 117653516058648))) (node (node (node (lf 109960357789828) (lf 1117012562409111592) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558553) (lf 828737102253850632) (lf 35737953558553) (lf 35737953558553)) (lf 8255283307) (lf 3219847)) (node (node (lf 10537312389) (lf 117661436018774) (lf 10537312389) (lf 10537312389)) (node (lf 614467) (lf 8707664934791293583398) (lf 614467) (lf 614467)) (lf 16712130775) (lf 1116999922052169780)) (node (node (lf 1319055) (lf 105013293285396) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 129750157590596) (lf 1728595) (lf 1728595)) (lf 2056415) (lf 119860189937680)) (node (node (lf 61026049810471) (lf 129757338239036) (lf 61026049810471) (lf 61026049810471)) (lf 1056861) (lf 3227955) (lf 1135024762163740696)))) (node (node (node (node (lf 1204359) (lf 9150422815860589019164) (lf 1204359) (lf 1204359)) (node (lf 8929061901273753084066) (lf 1004423676470984774) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1990891) (lf 3293509)) (node (node (lf 1206980094170578948) (lf 112163609280564) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16644513972) (lf 666609714691473420) (lf 16644513972) (lf 16644513972)) (lf 16980484331) (lf 13691543568)) (node (node (lf 84628054252200188107194376) (lf 9150566962934502342742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127008023044231) (lf 828755793951522858) (lf 127008023044231) (lf 127008023044231)) (lf 136905708339384) (lf 13691846819)) (node (node (lf 1319068) (lf 1004418176765280294) (lf 1319068) (lf 1319068)) (lf 48934106488855) (lf 3219847) (lf 4295295000))) (node (node (node (lf 565253) (lf 9298122869240100470812) (lf 565253) (lf 565253)) (node (lf 64325524299797) (lf 14966227032) (lf 64325524299797) (lf 64325524299797)) (lf 15906709733) (lf 3408225)) (node (node (lf 13892706443) (lf 927841584031465526) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026805) (lf 765693308298412052) (lf 35738222026805) (lf 35738222026805)) (lf 1958125) (lf 89620667023388)) (node (node (lf 33537319477261) (lf 1004423672310235144) (lf 33537319477261) (lf 33537319477261)) (node (lf 120410416455883) (lf 101162854875192) (lf 120410416455883) (lf 120410416455883)) (lf 16846250171) (lf 4295163920)) (node (node (lf 126456052375714) (lf 891817741525762098) (lf 126456052375714) (lf 126456052375714)) (lf 121510733439179) (lf 3277077) (lf 963869282075574296))) (node (node (node (lf 11208417415) (lf 113254932676648) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669491) (lf 6789149491433807593480) (lf 135802102669491) (lf 135802102669491)) (lf 1621361843598311524) (lf 3285391)) (node (node (lf 14161191059) (lf 113263120072768) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 81371645804564) (lf 516151) (lf 516151)) (lf 68727329415221) (lf 119857706909736)) (node (node (lf 990879889489084564) (lf 860278798225293332) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120960038027404) (lf 1044943972181000252) (lf 120960038027404) (lf 120960038027404)) (lf 139105000063196) (lf 109963242799120)) (node (node (lf 1342104577880973322) (lf 1044940129259290680) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 14832853149) (lf 3227941) (lf 113263120072728))) (node (node (node (lf 1812045835) (lf 13691846702) (lf 1812045835) (lf 1812045835)) (node (lf 66524279136281) (lf 8707691939896383438856) (lf 66524279136281) (lf 66524279136281)) (lf 8255266891) (lf 3506557)) (node (node (lf 1237015) (lf 963883583377424462) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 8560118003799113007142) (lf 1728707) (lf 1728707)) (lf 16577781975) (lf 981884785264377910)) (node (node (lf 1564827) (lf 1062954525352886292) (lf 1564827) (lf 1564827)) (lf 16309248211) (lf 2023615) (lf 117661435084816)) (node (node (lf 11142328850567594852366) (lf 111063492804676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 843877) (lf 3359035) (lf 837755296490520604))))) (node (node (node (node (node (lf 155653) (lf 1134992876326158364) (lf 155653) (lf 155653)) (node (lf 63225878470707) (lf 14965997636) (lf 63225878470707) (lf 63225878470707)) (lf 843843) (lf 3375425)) (node (node (lf 9597722763) (lf 900819993112264756) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119913) (lf 990866690986704904) (lf 66524279119913) (lf 66524279119913)) (lf 16040943819) (lf 10939293712)) (node (node (lf 14429642899) (lf 1135026966287581274) (lf 14429642899) (lf 14429642899)) (node (lf 1459221259480481796) (lf 91265371176998) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 66528440393817) (lf 927843788759089210)) (node (node (lf 8191210140627507527822) (lf 860285396503117862) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 14832787605) (lf 8658067577) (lf 85764591550488))) (node (node (node (lf 1335443) (lf 1134992876326354972) (lf 1335443) (lf 1335443)) (node (lf 3825639475) (lf 1004423676739420234) (lf 3825639475) (lf 3825639475)) (lf 1876069) (lf 3162443)) (node (node (lf 10537246853) (lf 963882482523619380) (lf 10537246853) (lf 10537246853)) (node (lf 67623924949035) (lf 828739301277106188) (lf 67623924949035) (lf 67623924949035)) (lf 2072813) (lf 102265520603160)) (node (node (lf 6107144219) (lf 860280996443275272) (lf 6107144219) (lf 6107144219)) (node (lf 128106595147913) (lf 1044928579018129450) (lf 128106595147913) (lf 128106595147913)) (lf 8389615707) (lf 113263389204558)) (node (node (lf 160532187643908) (lf 122606687518758) (lf 160532187643908) (lf 160532187643908)) (lf 1108007568553951382) (lf 3318163) (lf 119852807553048))) (node (node (node (lf 1105927) (lf 109963242799144) (lf 1105927) (lf 1105927)) (node (lf 12349513876) (lf 127556167565416) (lf 12349513876) (lf 12349513876)) (lf 6912794663) (lf 3162467)) (node (node (lf 2214731789) (lf 9150512902146787754038) (lf 2214731789) (lf 2214731789)) (node (lf 68723570860061) (lf 828743703081713684) (lf 68723570860061) (lf 68723570860061)) (lf 140753462198504) (lf 109962102800412)) (node (node (lf 85837127537679366701088780) (lf 1004384090159480844) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410416439435) (lf 101162854940728) (lf 120410416439435) (lf 120410416439435)) (lf 68727329366109) (lf 837755296490422288)) (node (node (lf 2751782921) (lf 1044940128856637490) (lf 2751782921) (lf 2751782921)) (lf 120410684874907) (lf 3490073) (lf 927841584031383576))) (node (node (node (lf 22541129293829) (lf 117661166649384) (lf 22541129293829) (lf 22541129293829)) (node (lf 9076653868811560468630) (lf 8707610875103090622472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136904835915977) (lf 3342709)) (node (node (lf 7748434236364146507923) (lf 136353133035584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806208975238779568160) (lf 765703200144965670) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2023543) (lf 13691543598)) (node (node (lf 270359) (lf 105013293056020) (lf 270359) (lf 270359)) (node (lf 113813078204559) (lf 120954064437308) (lf 113813078204559) (lf 113813078204559)) (lf 2105595) (lf 1135009369000722448)) (node (node (lf 1053944578863022218) (lf 122608834625596) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 16980353181) (lf 3162411) (lf 113263388508184)))) (node (node (node (node (lf 9518817189505810874372) (lf 918833290499489820) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 11289920815357093109778) (lf 129755190755396) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1925349) (lf 3506497)) (node (node (lf 13624270987) (lf 837768491032854580) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023577) (lf 1062924286098440200) (lf 66524816023577) (lf 66524816023577)) (lf 15772246187) (lf 10939293760)) (node (node (lf 48929945329673) (lf 1117005970976735310) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393167559) (lf 1044926379994939430) (lf 118211393167559) (lf 118211393167559)) (lf 66527500640313) (lf 13423108160)) (node (node (lf 270365) (lf 105014501015590) (lf 270365) (lf 270365)) (lf 1720468) (lf 8658034753) (lf 112160655245336))) (node (node (node (lf 73733) (lf 981894680399265820) (lf 73733) (lf 73733)) (node (lf 7852171315) (lf 1004423677276291154) (lf 7852171315) (lf 7852171315)) (lf 860261) (lf 3359067)) (node (node (lf 918820095354028164) (lf 7896134304032744914996) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001260109995) (lf 990868890009960460) (lf 138001260109995) (lf 138001260109995)) (lf 7449927727) (lf 13691543576)) (node (node (lf 12550643867) (lf 122604673794056) (lf 12550643867) (lf 12550643867)) (node (lf 127556839325832) (lf 990889780730888242) (lf 127556839325832) (lf 127556839325832)) (lf 16980599027) (lf 138552156643452)) (node (node (lf 160535408967684) (lf 1004423674591936554) (lf 160535408967684) (lf 160535408967684)) (lf 5973401625) (lf 3326217) (lf 117653515911192))) (node (node (node (lf 4765048839) (lf 112162400288808) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 630578718649188360) (lf 65424767508519) (lf 65424767508519)) (lf 16040911047) (lf 3260777)) (node (node (lf 3422740499) (lf 1135009369000771642) (lf 3422740499) (lf 3422740499)) (node (lf 68723570810909) (lf 81369766526996) (lf 68723570810909) (lf 68723570810909)) (lf 8255332403) (lf 981874339434151964)) (node (node (lf 85837127663781805736230924) (lf 122604942295052) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634058123378647646346) (lf 101162855104568) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 114852675792889672658288700) (lf 1134992876326060048)) (node (node (lf 3825541129) (lf 105015708975160) (lf 3825541129) (lf 3825541129)) (lf 9224371956382669815962) (lf 3522845) (lf 13422297112))) (node (node (node (lf 9740061028098481635332) (lf 136353133035560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339772813337) (lf 6789203534629336137736) (lf 31339772813337) (lf 31339772813337)) (lf 1117020816129425608) (lf 3449251)) (node (node (lf 10182836931262867980292) (lf 1135024762163740736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11806492703664705568800) (lf 801731997700866086) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7986798647) (lf 98966985769012)) (node (node (lf 10551816850932691550222) (lf 1004411578487455764) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1071978770998018190) (lf 127550328864836) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2105535) (lf 138546787123216)) (node (node (lf 1941645) (lf 122610311200828) (lf 1941645) (lf 1941645)) (lf 1827031) (lf 3359023) (lf 138552156323864)))) (node (node (node (node (lf 1335429) (lf 837755296893321244) (lf 1335429) (lf 1335429)) (node (lf 133603213631667) (lf 1004413780866187334) (lf 133603213631667) (lf 133603213631667)) (lf 1990887) (lf 3195205)) (node (node (lf 9887580933094851559428) (lf 112162266153012) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 136351858475188) (lf 1062924286098604040) (lf 136351858475188) (lf 136351858475188)) (lf 200119438647402) (lf 102265520603152)) (node (node (lf 84628054252200188107210772) (lf 1135024767532761174) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023109831) (lf 8560280133385698639910) (lf 127008023109831) (lf 127008023109831)) (lf 140754200477928) (lf 119857706909760)) (node (node (lf 4362346513) (lf 1004411579695415334) (lf 4362346513) (lf 4362346513)) (lf 48934106587207) (lf 2105593) (lf 98959536488472))) (node (node (node (lf 4630618117) (lf 981896879422521372) (lf 4630618117) (lf 4630618117)) (node (lf 7852204085) (lf 127556167467096) (lf 7852204085) (lf 7852204085)) (lf 7852564549) (lf 3539291)) (node (node (lf 3154239499) (lf 9298276004821570879540) (lf 3154239499) (lf 3154239499)) (node (lf 1126004372998078618) (lf 747678906030800916) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1958095) (lf 136350381572120)) (node (node (lf 14698373275) (lf 1004411577682149384) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 101160975827000) (lf 58829979639883) (lf 58829979639883)) (lf 16846315739) (lf 85763786211344)) (node (node (lf 30239724199943) (lf 122607492366386) (lf 30239724199943) (lf 30239724199943)) (lf 12765696388745191374922) (lf 3408145) (lf 109963242799128))) (node (node (node (lf 13355786375) (lf 1135009369000722472) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 666607515668217864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15503777959) (lf 3260781)) (node (node (lf 10134659219) (lf 9298140900131284402234) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 81371645640724) (lf 1564735) (lf 1564735)) (lf 16846315731) (lf 10939269160)) (node (node (lf 121506840682637) (lf 1004423672578670604) (lf 121506840682637) (lf 121506840682637)) (node (lf 130305886871693) (lf 127550328700988) (lf 130305886871693) (lf 130305886871693)) (lf 140754468946156) (lf 13690535952)) (node (node (lf 1400875) (lf 1004411580903374904) (lf 1400875) (lf 1400875)) (lf 68725718605853) (lf 3522847) (lf 136347495432216))) (node (node (node (lf 13422895238) (lf 1135043453861691432) (lf 13422895238) (lf 13422895238)) (node (lf 66524816023607) (lf 828737102790721544) (lf 66524816023607) (lf 66524816023607)) (lf 7315742795) (lf 3375485)) (node (node (lf 12147990677) (lf 119860459274330) (lf 12147990677) (lf 12147990677)) (node (lf 680003) (lf 828753594928267302) (lf 680003) (lf 680003)) (lf 16712130743) (lf 837769597188259894)) (node (node (lf 1826977) (lf 122605479329812) (lf 1826977) (lf 1826977)) (lf 14698602707) (lf 2056383) (lf 136352864600080)) (node (node (lf 61026049810447) (lf 14966227004) (lf 61026049810447) (lf 61026049810447)) (lf 761889) (lf 3277107) (lf 1117012562409111576)))) (node (node (node (node (lf 1335431) (lf 9297996768450533867548) (lf 1335431) (lf 1335431)) (node (lf 8929043885775664726162) (lf 1044943978019749958) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925283) (lf 3342661)) (node (node (lf 1206980094371930116) (lf 927851486481334324) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1531963) (lf 666609715228344332) (lf 1531963) (lf 1531963)) (lf 1941739) (lf 136350381572112)) (node (node (lf 1269787) (lf 9298276023513268551766) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093634) (lf 828755794488393770) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1153058410315186360) (lf 113263121031246)) (node (node (lf 1368227) (lf 122606687289382) (lf 1368227) (lf 1368227)) (lf 12618104419557713690646) (lf 3227907) (lf 13422100504))) (node (node (node (lf 9463472261) (lf 9298275991627431346204) (lf 9463472261) (lf 9463472261)) (node (lf 7852171285) (lf 1044957723861254236) (lf 7852171285) (lf 7852171285)) (lf 15839592677) (lf 3440993)) (node (node (lf 13892706439) (lf 1116992771199598646) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026781) (lf 801722101559345172) (lf 35738222026781) (lf 35738222026781)) (lf 1958121) (lf 810737553593761820)) (node (node (lf 33537050976269) (lf 1044940126038065160) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509478091) (lf 101160975892536) (lf 129206509478091) (lf 129206509478091)) (lf 16846119099) (lf 13421969424)) (node (node (lf 126455045701766) (lf 1004411580500721714) (lf 126455045701766) (lf 126455045701766)) (lf 138003542139091) (lf 3293461) (lf 1116991671687872536))) (node (node (node (lf 13355901063) (lf 136347495432232) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 747672308961034248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1621353597059760168) (lf 3482023)) (node (node (lf 12013723795) (lf 136352864600128) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 1044916485195890708) (lf 516143) (lf 516143)) (lf 68727597867061) (lf 136350381572136)) (node (node (lf 990879889489084556) (lf 1004393986301149204) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129756131049612) (lf 111056580591676) (lf 129756131049612) (lf 129756131049612)) (lf 140754468831452) (lf 1116991671687872528)) (node (node (lf 1342130966965346314) (lf 105015709433912) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 139103053766861) (lf 3260709) (lf 117661166649368))) (node (node (node (lf 2885787659) (lf 138551887888430) (lf 2885787659) (lf 2885787659)) (node (lf 35737953542185) (lf 828737106011947016) (lf 35737953542185) (lf 35737953542185)) (lf 8255266859) (lf 3359103)) (node (node (lf 3691192343) (lf 981897981886939214) (lf 3691192343) (lf 3691192343)) (node (lf 178127595151426) (lf 8707691956389057855526) (lf 178127595151426) (lf 178127595151426)) (lf 16577781943) (lf 1135007172595253302)) (node (node (lf 1826971) (lf 1062972117538930708) (lf 1826971) (lf 1826971)) (lf 14698569875) (lf 1958111) (lf 119860458373136)) (node (node (lf 11142328850567594819598) (lf 122609103093828) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 876645) (lf 3506491) (lf 85766202261532))))) (node (node (node (node (node (lf 548869) (lf 6715425576528734748700) (lf 548869) (lf 548869)) (node (lf 11289668611578937106450) (lf 122610311200836) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 942187) (lf 3408193)) (node (node (lf 10403029131) (lf 918834391621746740) (lf 10403029131) (lf 10403029131)) (node (lf 66524279119897) (lf 1044909887320457224) (lf 66524279119897) (lf 66524279119897)) (lf 16040943787) (lf 89620667195420)) (node (node (lf 12282159239) (lf 1135043458961997944) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 990883183661121574) (lf 1630279) (lf 1630279)) (lf 66528306077785) (lf 981886984287633466)) (node (node (lf 2214830105) (lf 1004400584578973734) (lf 2214830105) (lf 2214830105)) (lf 1802450) (lf 1056893) (lf 837755296490422296))) (node (node (node (lf 7158066364012550996100) (lf 112163609083932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094074931) (lf 1044946177043005514) (lf 4094074931) (lf 4094074931)) (lf 7315726437) (lf 3293515)) (node (node (lf 112710479093893) (lf 981896881033134132) (lf 112710479093893) (lf 112710479093893)) (node (lf 67623924883483) (lf 828739301813977100) (lf 67623924883483) (lf 67623924883483)) (lf 1941709) (lf 10939269144)) (node (node (lf 6107389979) (lf 860285394489851912) (lf 6107389979) (lf 6107389979)) (node (lf 15570903238) (lf 1062942977796046890) (lf 15570903238) (lf 15570903238)) (lf 8389615675) (lf 117661435715670)) (node (node (lf 160535408967720) (lf 105014769516586) (lf 160535408967720) (lf 160535408967720)) (lf 1108007568553853078) (lf 3326211) (lf 136347495235608))) (node (node (node (lf 2617319431) (lf 837769590141796392) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 127558315049064) (lf 1499191) (lf 1499191)) (lf 16577798375) (lf 3195235)) (node (node (lf 10035172900632860393480) (lf 109963645550650) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738221977629) (lf 81368424349716) (lf 35738221977629) (lf 35738221977629)) (lf 1990771) (lf 112161126055964)) (node (node (lf 85837127663781805736280084) (lf 1004393985764278284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478226456770) (lf 891813887195267128) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 68727329366077) (lf 85766202163216)) (node (node (lf 7046766631) (lf 1044957721042681906) (lf 7046766631) (lf 7046766631)) (lf 8191345281055680184474) (lf 3375389) (lf 1116992771199516696))) (node (node (node (lf 22541666230281) (lf 136352864600104) (lf 22541666230281) (lf 22541666230281)) (node (lf 1515577) (lf 6789167505832317108232) (lf 1515577) (lf 1515577)) (lf 16712016101) (lf 3252619)) (node (node (lf 1220629) (lf 138552156323904) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705601592) (lf 765703200681836582) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121147479) (lf 119857706909742)) (node (node (lf 270351) (lf 122605479100436) (lf 270351) (lf 270351)) (node (lf 1071978770998051014) (lf 1062977062656868412) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105591) (lf 13422297104)) (node (node (lf 1400973) (lf 122609640030268) (lf 1400973) (lf 1400973)) (lf 139103053652125) (lf 3244331) (lf 117661435084824)))) (node (node (node (node (lf 1106053) (lf 9150395794262824747036) (lf 1106053) (lf 1106053)) (node (lf 102816619602099) (lf 129757338239044) (lf 102816619602099) (lf 102816619602099)) (lf 1990885) (lf 3522881)) (node (node (lf 13624369291) (lf 9150422829054728552500) (lf 13624369291) (lf 13624369291)) (node (lf 66524279021593) (lf 891787498916200456) (lf 66524279021593) (lf 66524279021593)) (lf 9224444023324234301610) (lf 13691543619)) (node (node (lf 48932092846089) (lf 1135020369486250062) (lf 48932092846089) (lf 48932092846089)) (node (lf 113812943986823) (lf 1062940778772856870) (lf 113812943986823) (lf 113812943986823)) (lf 113643749955258445145505848) (lf 13691543616)) (node (node (lf 2214797329) (lf 122606687060006) (lf 2214797329) (lf 2214797329)) (lf 14765670548) (lf 1056833) (lf 981870486713761816))) (node (node (node (lf 4630585349) (lf 1135017067730141212) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 1044957723190165586) (lf 64324987412501) (lf 64324987412501)) (lf 7852630117) (lf 3391835)) (node (node (lf 1171471) (lf 9150512901047276126260) (lf 1171471) (lf 1171471)) (node (lf 138001260109979) (lf 1044912086343712780) (lf 138001260109979) (lf 138001260109979)) (lf 7449731119) (lf 13691805720)) (node (node (lf 14698127515) (lf 105012487815176) (lf 14698127515) (lf 14698127515)) (node (lf 127556839325832) (lf 1062947375842558002) (lf 127556839325832) (lf 127556839325832)) (lf 16980599019) (lf 1135020366734786638)) (node (node (lf 1368103) (lf 1044940128319766570) (lf 1368103) (lf 1368103)) (lf 66526426882073) (lf 3244301) (lf 136347495284760))) (node (node (node (lf 9597689991) (lf 1116992771199516712) (lf 9597689991) (lf 9597689991)) (node (lf 30239992635415) (lf 630578719186059272) (lf 30239992635415) (lf 30239992635415)) (lf 16040911015) (lf 3309929)) (node (node (lf 3422773267) (lf 112163609329722) (lf 3422773267) (lf 3422773267)) (node (lf 11658630518499585720348) (lf 1044916484390223892) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 7718199347) (lf 1116982328255512604)) (node (node (lf 86322065875085) (lf 1004411577950584844) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634058124478159274122) (lf 8707908139066776682552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 114852675792889672121417788) (lf 102258474024976)) (node (node (lf 7046897705) (lf 122607895019576) (lf 7046897705) (lf 7046897705)) (lf 1810525) (lf 3359007) (lf 13690732568))) (node (node (node (lf 9195012228) (lf 1117005965339246632) (lf 9195012228) (lf 9195012228)) (node (lf 66524279136309) (lf 801715504489578504) (lf 66524279136309) (lf 66524279136309)) (lf 1925227) (lf 3506553)) (node (node (lf 10537312403) (lf 1135043453861691456) (lf 10537312403) (lf 10537312403)) (node (lf 565315) (lf 7453286337776762372134) (lf 565315) (lf 565315)) (lf 16712130803) (lf 112162266964020)) (node (node (lf 1319067) (lf 1004413777510744084) (lf 1319067) (lf 1319067)) (node (lf 647185) (lf 129749620555844) (lf 647185) (lf 647185)) (lf 2056439) (lf 13691846672)) (node (node (lf 15839084684) (lf 127556167467068) (lf 15839084684) (lf 15839084684)) (lf 1827023) (lf 3457327) (lf 963883575726948376)))) (node (node (node (node (lf 1597573) (lf 900822190524940316) (lf 1597573) (lf 1597573)) (node (lf 133603213598867) (lf 1004418178912763974) (lf 133603213598867) (lf 133603213598867)) (lf 1892547) (lf 3227973)) (node (node (lf 1206973497100812292) (lf 1116991671687970868) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 136351858475188) (lf 8560280116893024223240) (lf 136351858475188) (lf 136351858475188)) (lf 1639378441399517284) (lf 10939269136)) (node (node (lf 84628054252196339615170568) (lf 1135026966556016730) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 118211393151111) (lf 8707854085975643488294) (lf 118211393151111) (lf 118211393151111)) (lf 1153058410315186360) (lf 136350381572160)) (node (node (lf 270353) (lf 1004413778718703654) (lf 270353) (lf 270353)) (lf 48934106587159) (lf 3162371) (lf 100059182333976))) (node (node (node (lf 172037) (lf 1117004868243882012) (lf 172037) (lf 172037)) (node (lf 4094074901) (lf 127558314950744) (lf 4094074901) (lf 4094074901)) (lf 958565) (lf 3318163)) (node (node (lf 3154239495) (lf 109963377115190) (lf 3154239495) (lf 3154239495)) (node (lf 1126004372998013082) (lf 747678909788897300) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040943823) (lf 138549404860440)) (node (node (lf 8043618171440365453450) (lf 909832137216704520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 1044936275599523896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846315707) (lf 2684551184)) (node (node (lf 56628540203047) (lf 105015306387506) (lf 56628540203047) (lf 56628540203047)) (lf 12765696388745191374874) (lf 3457297) (lf 112162266054680))) (node (node (node (lf 11208351879) (lf 13422297128) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 666607516205088776) (lf 101717107957927) (lf 101717107957927)) (lf 9076870068535266164902) (lf 3309933)) (node (node (lf 10403094675) (lf 9298276008120105762874) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 891794097865015316) (lf 532543) (lf 532543)) (lf 16846315699) (lf 13423370280)) (node (node (lf 121506572181645) (lf 1044957718492545036) (lf 121506572181645) (lf 121506572181645)) (node (lf 130306960629901) (lf 129749620391996) (lf 130306960629901) (lf 130306960629901)) (lf 140754468946140) (lf 136347495235600)) (node (node (lf 32438747488267) (lf 105015709204536) (lf 32438747488267) (lf 32438747488267)) (lf 8389369885) (lf 3178789) (lf 138546787123224))) (node (node (node (lf 13422895236) (lf 109963242799150) (lf 13422895236) (lf 13422895236)) (node (lf 31339772715033) (lf 828737104132898824) (lf 31339772715033) (lf 31339772715033)) (lf 7315742763) (lf 3391869)) (node (node (lf 12147925125) (lf 136353133691000) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 828753595465138214) (lf 1630403) (lf 1630403)) (lf 16577880279) (lf 100066497396790)) (node (node (lf 1269911) (lf 1004423673115541524) (lf 1269911) (lf 1269911)) (lf 16309215443) (lf 2023663) (lf 138551887888400)) (node (node (lf 11142112669538808283150) (lf 108864469516356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1056857) (lf 3359031) (lf 1135026961187029016)))) (node (node (node (node (lf 1597575) (lf 109961632284700) (lf 1597575) (lf 1597575)) (node (lf 8929061900174174208146) (lf 1062972120894373958) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990851) (lf 3162439)) (node (node (lf 10537246859) (lf 981894682009878580) (lf 10537246859) (lf 10537246859)) (node (lf 33539064487979) (lf 6789149493632830849036) (lf 33539064487979) (lf 33539064487979)) (lf 16980484325) (lf 138549404860432)) (node (node (lf 1946378259) (lf 122610311200831) (lf 1946378259) (lf 1946378259)) (node (lf 8486430125394151096454) (lf 7453313361573549899818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140754200363192) (lf 117661167542358)) (node (node (lf 1400995) (lf 1004423674323501094) (lf 1400995) (lf 1400995)) (lf 135804116164807) (lf 3252619) (lf 13690535960))) (node (node (node (lf 10000343173) (lf 13690585128) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740181) (lf 1062972122370768988) (lf 101716973740181) (lf 101716973740181)) (lf 1892455) (lf 3490145)) (node (node (lf 113259295359110) (lf 112163609296950) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723839311931) (lf 801722105317441556) (lf 68723839311931) (lf 68723839311931)) (lf 1941737) (lf 819744752848519196)) (node (node (lf 51129237020685) (lf 1062954524547579912) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813212455051) (lf 990893079265837112) (lf 113813212455051) (lf 113813212455051)) (lf 9298289549712696230074) (lf 13690404880)) (node (node (lf 1035927981061849222) (lf 105015306551346) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 121510733439131) (lf 3326229) (lf 100059853537304))) (node (node (node (lf 13356032135) (lf 138546787123240) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 747672310840082440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13282196222757368004648) (lf 3178869)) (node (node (lf 12013756563) (lf 138551887888448) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 1062930883705405460) (lf 1564859) (lf 1564859)) (lf 13724936103172250681444) (lf 138549404860456)) (node (node (lf 990878240020267148) (lf 1004396185324437524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129757137707148) (lf 127550328864828) (lf 129757137707148) (lf 129757137707148)) (lf 1007727) (lf 100059853537296)) (node (node (lf 12550758539) (lf 122607895478328) (lf 12550758539) (lf 12550758539)) (lf 139103053766813) (lf 3309861) (lf 119860189937688))) (node (node (node (lf 5033271307) (lf 1117010363385823278) (lf 5033271307) (lf 5033271307)) (node (lf 35737953542169) (lf 74771354583048) (lf 35737953542169) (lf 35737953542169)) (lf 7181262891) (lf 3383707)) (node (node (lf 5838675991) (lf 1135020369217814606) (lf 5838675991) (lf 5838675991)) (node (lf 178125514752004) (lf 828753598686363686) (lf 178125514752004) (lf 178125514752004)) (lf 16577650871) (lf 102265520652346)) (node (node (lf 1237135) (lf 122605479559188) (lf 1237135) (lf 1237135)) (lf 133605361377491) (lf 1958079) (lf 136353133035536)) (node (node (lf 1466419) (lf 115461539381316) (lf 1466419) (lf 1466419)) (lf 942181) (lf 3522875) (lf 109961632088092))))))
set_option maxRecDepth 524288 in
private def p16460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19761778b888c930ebc33445a5886e169203bc27b00ed0c0e01783028c4f020c313427985ba2f0a00fc279003d19061778bae85e30bc43244637806e2e0a319c437171d18462c78ba281db00e4076416f89e205ba176c2d705d907ee16e81fa86170bc4185425585b609520fec2dd03f907de16e81f6866f0bcc19b425385b6094a0fcc2dd03f10ba616b82e885cf0b5c17342e585ae0b92184c2f10611174630885d08c1f184430745ff8c2217fa0b6c64102d9172e32085ca8c07190431945b98c8216e22e2c6410b890036301800c8bc3180c2f045b38c0616ca2d6c6030b59168e31b85a28b6318dc2d845ef8cba17ba32dc6790ced18be33c862e8bab19fc2ea45a78cfe169a316c67f0c5917ee33f85fa8bef19fc2fb46478cb61982300c65b0c0118a633386288b5f199c2d745d38ce2174a2cbc6710b2d158e34085628c8b1a0c2b145d58cfa158a204c6470811174e322840882db174c0b645d18baa05b22e7c5d102d9169e2e7816c801b169c00645a38b4600322cec59d0019165e2cb800c85b310bc5c742a985b20aa2155c2d905550ce617983388f8306643e0453385be14ca0dfc19d037d213e0cf884e9763163c5d04ba788fe2efa1a4c2f906912e7e26c8bb096ef0be45d34b7588662e4245ec2d9173d16a617885a886f70fac1bd434f85f20d3a1a3c2f9068d0da61f7836886cf0fbc1b3436d87de0db212fc2e104bd098e170826284cb0b8413242b985be0ae2159c2df05650ac616f82b0837706740dd41c1833a070210cc1a1043108760d0821c87070bec1c141b9833a06e2190c2f706410ea61f683a8874f0fb41d343a587da0e9212ec2e104b90986170826084430684110421b8342086a10fc1a1043d07960cf81e486470bdc191431f85ee0c7a18ec2f706390d2e17c834a869b0be41a643a187da0e821d1c3ed0745212e25a8b76879b0fac1e643c987d60f221e3c3eb078d0f2e1f583ca90930bdc424466d87da2dd20b0c1a102c1170e33685c28bc719b42f145f98cda17e2331c4e1060a186c331432d80a6017c196484980be115419147c18b1e0fe23dfc7bf0f821e74139884a8f830a243e047bf8f9a22dc13b8856887710ec23645cd8c2217323cbc199117914ce29982b28967112c23644b1896612c4211466b8cda19aa13cc2790f7e1e6c13a87968f7f0a3413d884884f30a3c13c828b0f7d2f3e02987c7807e01ba00fc7c7003d2f362c984a50aa92f2e3f080670ee922f62c783f9174a0baa427c2f9091a108a15ac2df05691f1e3e3828904e6213a3e3c85d04ee22f200fc7c70f4e09c43ea4017802e007c0374bc9803601ba0dfc053037d114e229844f0b011f063e082710f992f1e32785ab8c6e16aa5e2c19d089606ea5e1c0b103f90ade16f82b6911304b40ae45858b0a13742a647b18856117a181c42b060509b613687b11786220c1468888978709cc13d88968f6309b43de87b104ea1eca5e0c56f0aca1472313c2f308fe189c5df4301806a0c025dfc08303b9186e31b861a8197032c01b823d170616ec07545bd8c6e16f25dec4c3097a16022dfc6030b7d2de622a8b78977715c42b9830d06cd1576055809f0aba015c0134bb985de0c062188300972b10bc5ca4bb78bca175a5dac2f707de0fb419145138a22144c2c045f18ce217c25d9c1cd038a2bda5b9c43708662dca5d8c0e307052e8616b8ba0975f00bc180434981160d225d6c6050bdb19fc2f645c98cf2172203bc3b100ed2eae297852d084506f60ce81bc96f306745bc43df8a620f7c2ac4ba9824a0ee25d3c08b06990dee29a837b07912e96306863f8c8218fa5d1c2db04e22e860cc82ec973f14ac09382a888cb0b7c29d84b10b0105be232851482c31364071821c82bf057c0b78160972710245c9849681db08bc06480ec91730a2413b88b88ce710b40d545a9888a0134185451f8bb219cc2d4451b8a3e159c28d4b9d970e176a315c62b0cfe17025cdc1d103512e660158b978186025a329c6170b3f167c3298492971716643094425967a2e2c21242fd85de0bf25cac547092d2e4e32886710c892e4601981ac971f08e40d6430585de0c125c6c47709252e2e01d8b3c97130c0424b8617170f199c32945a58472151c27145a18b4219842714425969a10942d281ad04722cd22d2c2ef084a177c2d2861b0609189631286710c252e1606580ec970710dc11e81ac96eb13fc08583a48c7306340b683f90b9e19fc31c466f81da16ee2ee865b0b7519a607f84e70232143c2e286410cdd01de16d80fd09d2095428785f70cfe19a203ac077001e01d224cc2f916e9125624c83fd09292e0606a80f896ff11d424b4b75891a02441a540d78802117206ac0d701aa06122aec14f02a6027c0c280d516e9156e2ad85650ab92dd60ce80ad004e053c0a98b7486d70fbc1b5461f8ce218922ccc5990c3d179633885e48c931104184459b8b3619222fac5a10be9189e19b85f38bd6169431345e78be6199c2f345b78cba16da5bec1050212009a5bdc1070206009a5bcc05f037d2dde1f5833b06d50bae16b82ea84db2ddc136828704de1efa136cb77117a09b43ea4b77850209a413f87c692271fac1d68912965705cc0bc815c96532cac5948235044a2cc2595c23116552ca65948b2b8472089c5954b29965208b459d4b7580b6061217fc2ef05fd) (ReplayFast.packedGroup 6 0x2f84019803b000201144eb89f712960d5460589fa83cb032c48e893d148a079249eca45127a00b40658941035206b40e6822317c6271411389da928329142ef861b0c822822497c29f0bcd2496220845c808b032c4cc8044869701f403f89a7165627ea022c04503cb10b421c8a08808b032c1128045123a275c50e8a09127a012401d82e1037206ec5f18019082610fc4e282df03ca26bc0d689ef0bae0a7c2f28599174e0c245138361069501160658225124a032c022850305c224740dd843f142224bc0e88940925f00ec4c040458a060b8448e81bb17c610fc022892f136e07445fb8aac808b00ec0228981835617642cd87b0924b032c1128981181a08945f7804580760bbc16f82e103a206e40dd891d17c62f8400c8413124e07942658925035a175c2cc85d308fe0112606c0cb181a032c6088937035530462ec859b0196275c4fb844108be0b84284829913a12606065822513022842606c1d105e1302e1b18308926f00b4178429785be0b8406c822080db0124036426d8a0609b414b89d0844b088c49b8225136e2dde11389e0844b088c6058227044a303401d830516ee24ae48e892a981b24744edc2e1181a0a4c4ed4c0d83a224aa605c937138a22cc0e8891d124d26ee4dd8be385be0b845f181b897df00ec5f6cc0303552f8e00d8221082a06ea5bccb79035124de16f82e10436086420a801b038124ce03e809685e32474497404593ae0b840dc81bb123a011400c8413126624dc1a5836105e12f864eb82e1087e11040e0805312652de601785df0c362ee22d5c1a90bae177c2ec85990b56166c185806d08be0ebc5014b77805a22ba595c2df1567123404881e4955b00b411686728de328d437887e6948b26640654a3587260eac48947838f060eb43a147398e7209d439d49d785c22de24d1c9a313ae28e42848a3493af14342858a449347275c4ed850713b926661708bc4932311ac28a498d89022dda065c0cb044626444c2c4391301167e2cf85da930300ec4adcc030359224602a83209117020c23f8338910f01fc04d48838a0e1382440c2df05c2204607184d90441179e001800503ba179c106480b857a2242404c80b10120afc408480780920c2a2bac03b05fd09de224832081970b7c17082770aea26140b0815d155a26644ad88831082268c0658289156515d61708b2b04ee2634170888305be22042ba856d053e0afc15e89811116201c0f4855907ce221a13bc2e1052609da5e1c4e1174719944c4c5e1035909de5d18989178609c413b87b297871e541398842975f0b841494ba3955a26141708b2b844a2ace1498988955b0b7c170815d12b608f44d1491d85c222d602981b8916700ec458c2fd115f2fb40d448a987020ea2269c4d709a52286293854e912f00b40e68437046a147e036851f0355223e0918527055122261eb814890970ec41d6891c901f09ec07e84e904a91f761e887928f7b064c08c475d8de624041d887dc8de70eac1d687e08de30ec448946838fda0f5c3c642e983220b242c4827f05d119fe05e84b51815173e111815d165114960cc8ba2876b0dd41d241118b9e170c088415d81b20862095c10b074d04a600d80f882270f2c0bc836a815f0dd433640a78b361852050c75d015e203c0cb836f1152228445784b50a4a22d405080a7111e05cc5d7836d112e1ef4459830d07a222c41d680ff01561f040af863d01ce170c08980c31565029e057880f11520284444888e8143028415f889681431d740508525116902863ae80a102e6057444b40a1815e203c3ae836f115e22a437986f10252029c050889702560576057819717461834301836f115e12d4454884b06d622cc1e883b4825705e405e867f02b504a6057880f06de22bc25a88a10de61bc40af8b2b02ba1a0c556836d025204ac061830f004e00fc542488981562222407c8a907c602ba340c03f0d02009a338c68100dd18fe2988bc2815f02bc3ae85258b263032057c8b50eba203c44b818b17b21834301863f05ae1bcc378836f07ae1f0445088af115219c425a8be1015e05e41b3830d11620e5c45983d917de0d6c1ac803d17c50e5e30181250a4a05b41cb83b6981f07145854c0d8de61bc41b788a1115e22a425a84a3098a118c2348bab07c21562605c30f06d930261868326980f0bac0a485cb0c1930161f0835e98072fb41824c01825203bc0ad4bff8ace15bc2ac4bfd8952156a5fdc4f70b01134e269858097f312bc0fd4bf788be166c2ec4683879e0f44341815c97b30b2c5ec4bf58246149c1554bf38b120bac2a78bf18cb6181a5f7c84b067602f405d83c706fa009a5f6c5e10c392fae5bd826297d3128421143cd86ea0f325f3c04101590ed6199833b116614941da837307c60e1a5f2c12707712f8e25f833097c30ccc19d866911652f7e02981bc97bb112c0de4bdb81fe04625ecc58905d52f5e09783ca97ab11541904bd3824a0f545e8c52507712f0e19d83ca977f2dd45cecb9d092d2ebe19d81350a7a0f2a5d4c577074d2e8e2c782ea971f0a2417245c58b8a18325c4c4af03f92e0e22581be8ce312d4425867106d51a0e09788b28d03013c02881848cff03bc013467d82da191233cc4b5098919de18683a68ce322cc19986698a4a2ea2333c10b09fe19b41bb826501c6087a330c0e309b2087a2aec0410ab9)) (q (ReplayFast.packedGroup 6 0x1fc22f896b085600d418286130c3e0d8c311833709be25f222fc96b001a25b401a842b07de0fb4424895d099a0c1430a859b038e25fc22f850712e9137e23f81e912bd01b60368390899b0fb41f7844308822574424896c88131024284850713b1102651d850d13bd0ece1f686f312010cd61f683ef08861104065c993109227e2036c4cd001a15ac2bc851500da27f45098a050a0e137c4c983350196281219ac4430a0e10a417983b31402203c19a84c70812166c0e3845e89bf284c502850708520bcc1f683eb07de21244fc844101960ecc50082fb173e203c4dc8335098e174c32f822d09c1032e1f683eb12360eb43fa406d899a00342158035060a184c30e85990bc201b4065850709be071c339822d1392270226fc00d07da0fbc4ce8849064e179c4ce8a2300e616ac49c40cb89be032a2f3c3ed07de26744248a1880db00340368443088218c2036c00d147600d421583050c2618742d6859901960e1c40784150bce0c1c44389a5064e0ec4039894303a201b2039c03f00a601ca443c3ab0b51179e1f683ef0bce288226fc42b0806110c2208631006a0fb41f783050c32191c26f8549131e21244f2463187da0fbc4d288491441032e01a842b05de18c451583050c26187c06585d308ea11fc52481e913610cd61f683ef066a24641d689ae901f0fb41f5896481970fb41f58407098e032c4b28a308c6300d421583050c32191c1c3842b07da0fac17d8b9f01b60e0c26384df09c215242dfc22d1369133600683ed07d6290421484cd140e16fc51682fb173e270c51984cb0a0e17fe11686628b7f0dcc1c344cd806a281a1abc14112cd0d562168b90868f0d441a3434986a60d22184c04d088a0c22076c3b112310036505803b001a25841d88a36801b291c00684c913ae10d418286190c8e18742d984df09c203b41aa8a430a8e27c21aaca3d06ae0d5416689f086af15ac1f68579146e1454489435586ae0d444ab8887145103b61f583ef07660f542a28a2914860d1c1aa8481069e255c03c809a801b275c5238435060a186432386130be218744b0892107da0fac51782fb173e271c265800d12f20e1451b8a3d01da137c2a489f081db0ec44b0400d899616fc21a82ef045e03b406484e309c2061c09284cd041a082c1ea83b7058a03f431886350bf217fc2e8880f001a2fd24ebc9610ad60fb42bc83eb146e14541d883ad1235192614786488c73162c31c49cd80aa2ed24e4c7f7070d271620d838293770fac1f789b3812212341a749af87de26ba4b0c9610afb15f42b584c492c3129c4b049af87561fc24b0c9610ad615e451b851514691fde1f683eb129d155e2b9856b0aad1e3e3c783d307ae1fda4c6c0f502b5245605c8bf892230fb41f5891107a224524c0c3ed0ef60fb41f7836f121116be04b85af0b3925862be856b098a129c1f687e692a72fc42a6495180a6212401f832700e5195632a895312ae10ac2b5857912b214542838961044625444bdc03b0cc525461f683eb098e13244a8896581b60e0a4b0c0a10472252232ac94512ae00e421583050c3a17844a482370ca9253e17d8b9e928f253c4248946868f0fac1f78481068d15462c3855092b714f409a82b68f930b2c16287c8928310c419c44cd899a149c10647dd80be2f523c7c7dd0f1d24fe2ca851c927b029c22e41c98a1a072422f493787621e0a493c44b0be9032e03f80ca924b11d42cf491d88920c7a46ac2570431165e2ca8515047715dc262413d847604f45c240d1891a0d3203dc2f501a201ec2cb462380fe11d419b45ab888216aa2fac2570381179e18e832300aa0cc20efc033005a293a099c1df02660ac2069c0d3044e083431181ac87ff179c1ff81a70bae17942f888d48bcf08242f385f50bba06922f4c037053e03240ee85e90bca17d42eb820d07fe06b246ac209040e101c00581dc8ca70bc432988d5130a089c115896491ab10e401d8961136608dc4ad48818872195601d81ac8ca70bc44a589b7000225a4329824913a20b8412182928ca70324115803703da28340f3843313c2269c0d6829f0bae17c410346238be2175a2c6c18b180d15fe46a83d310390206323865480971634176400d8102012c00642f185e210e421b8a108adb1054207846c8673194c18242f185e222041c642f180020b7c170829702ba131c111823f05e2252c4e881c3034e177432389e1142207b42d28a0c85e30b8416f815d044600ec5d182e105be057411f822305e20ce42b689cd0a1627a22b6c03b180618ca19cc03b00020ce44ee42f185c200ec16f815d04460004178833983862fb2178c2e105be057411f8223052e131c27089dc83cb1424270404586aa2632000c0450001032e1d98338808b01140f280cb03a224745f1892680030794216857f0002089601681a90bb2166c49240018ada07942168a4501960bc401b89370002188c2f08225034d24de02280cb05c2272449f897b00a60a5c20a81c085e3079421680cb0352177c30d830505e115fe02280cb13ae26ea2b6c4910afe15b452284c49257167c0d345ab8092302a035c06b178e1172022c045019624ac17881e50196275c4fb8441085a074402485aa925701140f2842d125607444578640925701140f2842d019624dc0d68227125524de0f2842d18050116065803b126d000606581e5005a) (ReplayFast.packedGroup 6 0xb0e16082c310491d8640e875c8e8b0afc16587448237129408d475f841e248415a47398ec21ce4146827b0ebd1d863b5874304e61d823a0c3ab0e810fee1ec83fa90ff0eb443f40db81b60e1a49ec015004602b2214c477085122be01988ae926b083c099492b925620e440cc2bf103124ae04e82bd11a5205e15f881692470de41d248a3833206340c98788913f228c1e8889e9183253c1c5488f82561d7240ec2fb111d1d5615d82c705922072043c2811181021604380850309188e3118754924305dc13044d98216136413248a787a2229a48ec5690aee264248dc27f01412466130825f020e06f20a3c58701d20f5c0a349138ae215dc10a826502ee0ae2480c04101f118f610782b489730f8c0af4187833a068412f4147830e0fe431e863b0b8617240a3811486af12e41ab48fd874a0e84084831e85f70bec17b83a089b3068417d84d9084523561098260915f10cc0d448a989b20e32447cb7d074d0dde1bb83a091130ddc3364887817e0612315c62b0f79220e1f1835e905b042c132462f8ad215dc28a45f7875a21c22e0c20f048502761eb82cb01390e760bb826484ab139c1ce416382c617020b4c3b111b90596085826282c717dc12a414d8c5e181a0a5c14b02c6053208dc5710ad2155208bc11b02ca045a0a3c169028d1fd611e89848fdb04d415c47c180be06f23ddc3d906ea0e1a3d8c05300a20992331c0d9043902763e08ba50cc50266274850e8007027400180988e6b0c9402a891c8cbb24f4182455d833a15722f4c4331255034e26780d2845308a42f444298862197220fc4f7083d079621481e48b7706542dd443f831a222219ac18d087d04f61e98334806300c409e4731806a0c12359c18f171d01de2c5807683bf00ec0ef46b189ee22a2337c2c5111d19960c58bd88c7f0f7431f430185de0c02331c58f05cd197e01c89a08c6f18dc32f870b057a1b4232fc2bf05961b0231bc6ff0e320b14361463188561902311c36f10d5185621a83048bff0eec1a6441f8842107c5be802706260e9a095c4ff025517d63b9836f11f9179e02c81848b770b945d68278896f134c10f443f87a60fe220bc6b10d66108a202c18b032a064439a44038a0628d41d887e687670eb43984357896e108a19ac12505e90c0e0c6814685eb06340a442f387d620b41eb8904845f0f443f6420b806e19bc0d54089807a02220f5c22b046e26d2044c05300dd00e64ce80390ad615e422c851501120eca01cc039060e100a044c9a50a0e267201cc0390fea074421683ed07d6022444382fb173e235431880cb045a2fba044c2f5019600e43fa802d0606022430e40cb87da0fbc06541bf805a0bca075c5bb01d502262f082f2807306fc20c8417082601cc1f683ef08b218c4214820b03d6212402a85e71326141c01c80e70112235401d85fe807318c410583ed07d6188c1c68039173e198c11788d481130bbc03686230f6200fc06c86730076009c4cb83050112184c30a898284170fb41f584c90996221c5cf88d483d718c421481bf082a104c0398459066a082c03686230f62203c3398887142a0bd42e9847f08ea26ac0f58a1e841718c411e84290bce220c33285e104150cd6214865f066a08f421f420b8c6e0cd20dfc1bf11aa10143dd89cd00e610b40e789f90076179c2868356837f27344ca8053030615e40ff81bf04c207020dfc9cd132a06fc19a8631045e18c421489950996082c2f8865f087f220c2f3440388b20c9a19ac99508b22f3c311407388b210fc2218441066a1fd44e689950806188c1938072880b273448044038886110419a87f5080610fc4ca822b046623542fa87ba866b074419a43fb87060e3219ac02d080a0fec181833487f70fec45748d587da0fbc46a44038882110c20185e68417091c12b89bd0192082a201c441088618c42018334920326542fac0530be9100e28383fb080625ea075c03701d523564de8849130d221e1f683ef1336212450b47f587da0fbc49a884912451eee1f683ef13aa21244c547b187da0fbc4a3451f808e147a379c3ed0cab0eac1d887ba8c3f01b40f6861e8c4701b44a2862303da25f2311c6550c4519ce1f583ef01160d3a32ac47508ee25bc4dd895e8c4700344b5842d067300ec19c435594920d54520461f8caa25321abc0a70f610d562a589f480f3008407c406d80da26ec03c8141812607ba03cc033001a10b403c861d060a050203cc3eb00da0fbc240834f004201e40088347006600342d985e101360d54111813901f20d5c4bb414187d601b41f78481069e01e41a38033001a10b41f6896b140e05042d885df03520bcc0e3893112a2264a0a0c033013605044f145ab81b203e22bec3630611029e053830488bf17c4104406d80da15f2179c42d173501b6036845f070a00cc006842d05e6284c182861d0bc206a40e381d1134a2f3c4a142f38066003421685ab05e60c1430e85e106aa16fe11c85be85e7003421685ab13fa280419a89b905e6133c11683550bae174c23f81e9135116ae006857302fa1fdc06c81e9056e10b401985ab0bae177c30d830513fa284c500833513520bcc264861588fe174a2d5c033085a06a41aa85ab039e071c11189df11aa26922d5c033085a06a41aa81cf038e088c11c8219139e095c4c744df8332163c17684cd974a1f0222fc00d12de))) (q (q (ReplayFast.packedGroup 6 0x1e7c1d8886c85c704141d242db87d20eec1c642d585ee0c44444842285a70bdc1888105074a0e04211425587560a3c07f862b04a90b462318326859f13fc416426d89120f041a64261845a08e411e8abc845709841158237166109865698227157d093625a831706d9092e4048755058620520aec15d00090926116898482bb28e416f82e1130a088c11e822d12e605744df421387da2fea106c3910bfe0e32103c2db01fa17420edc177056906d62c4812507aa16320d2c4f904c60994109829a82cb0a2c5d8413b886614e2088c23f0535040635786ad004d033e240834c812f067c0f74095887210b45a04081825601ee3e08164806313d4130400b84220972002c9e104da088c16f8005134e2acc0f481e713f628344a5847508662efc2a38a10800b2844002829f136e0bc401982e105be20444ff826d044618cc2ef85bd006225a411f89d1012e280a002c26d05be0b8400289b710220bc44ff8033001608fc04089691422177c2de803080170b8416f8005136e20444ff82f100660d2c136822300020b544e881c3034a175c2ef85dd0bca16c430081db03ba07cc0f8847d001606d4126824b00f6284404a813b02da1914171854305a102561698095059e150c0ca867c801700044e881c305be0b8442340058016001432880810066252c0f68a0d142211dc5ca40818c662842002c26d044617c404083fd080e06b4002820c801709b411180010bae17942f8810113a202040678407041a082400581b103b5040612483ff000a081a067c5d7019e02062f885e504da088c0ee800b01020832067c2670bae17c42f2826d0446000416f82d5080e11dc10682090016040406480cf03b607c442883370f320644088433785be28340f6894b01861d3a136c26d16ee09b400082e1175e27440e18249108109b616f82e1136e2844178815d043600cc4b484c7047a09b44f442978866167c45740c5858a232204dc44308b9025e14b8a11098e285a040c4cb142101fe23b849680fb13840408492808b281c022893b0872190430e85e11102290411c89ec808b10e401d804512ee22c2022c439007601f41f5807f144a26ec02289ad147e0c1430b8b87171901fe1f78735133e286a03ec91f07d60fbc4aa803300fa24ec4e189770e6a286c5038439060a28cc30e85b3012e03140608933144a0d6c03f83631302026c19b890b07320e6c23c847b024a0fdc33e493392aa00cc03e893b140e10e41828617170e0fbc1f589bb135a24cc4e38a1580322852499cb8d147d025e04b893300fe26b44dd8a249453203c1c349c3940e25540198439116101f64aa8a29144a26ec4d6807d138528a64aa807f1387281c01984390c8218742d98b96933f0d8c2ba86130b320c2422f899e866f0cdc2ba4977801a07440e3893b007229044e18977047a27a42838a3292ef2f3c4bb49c3899613244e187f714590f2e25184c4863b112418e43438a6a108c1a183ca939b0cec25383588cef04d429e82b48ad315a42b38676924b27342114539924a2dd229ac5350a72108a513c4b506d5288e11c8984943f16542624a1d8b2a276250cc65116fd285e28589e8942b00440374a0b861a0ca2504c055064d117e0298bdc87ff070c12481a507fe175c203845e91e31dbc1b788f093ef0b8427a85808c9312745f44455831e019c32440d18122034202fc05f08a927c623384610845115622a831e93df13ec1d3440d8826103423649e9886e2f0a268c4d509a216021d4c4f70b0213541d449dd8fb21dbc03388608c5318a430b49db88d6131205cc0b9171113c627884ef0845276627985148cef0c3433b817f06d9275e235893e8b8b17145d8425581fe0ebc12a49d5851a2ec24e6c02306992726165858c938f12041a749bd88a216024d8c36700b30c8402c836a935f118c2348baa9357119c2308baa87cb0f942ad47fb857e1fea42fc7fd10be0b14428497988561cc24a8c49112a1235627c88d486ef13dc1bb416589fe05923e0c4550f811ac608286b087cf0f9c5fe48e5839e070c589441792f226ac20b88e493570a2c14787ce882f0a243f543b3882e0ecc35a441787620eac20b45e38bc6182226cc4d90cd926765a9899d13352686186812a933b2d7c0e38b04823304642e282e4878b023c1e28136933710e45f74983930607440e28b14889f113c0dd4997960a071454147a390ae219c146879c8bef17dc3d383ab0f4517de1d885f690b311d423b8b1e909b1e7c42c8273109926564ca81cd038629924caca7b038a2bf24c5ca93038e297a4c3c9871632071454c498783a2071c532498394c2071c54b497d839a071457f49798f3e21b4146885892eb191c30c857492df25d44b781cf0386298a4b7c96f14f125d60e681d1038a2bea0dec44f037925be0e38a5a92db132c27146258c4a2a1c0e38a5c8c4b07140e88b08866f189419b496594ee071457c4947857a251a4b0c867075621924afc8d905121f6246bc8d711ed257643383b10f391f1613a87c492af109c2188b6c92a310c45b949478246163245dc27b11751c761b1871c928b10e4459492181ea091246dc5690aee145a46bc3b10fb120f617b83289037038c1c643b5876a0fa23b6c76d057e0b2c40d476d907a0af446b47638e8a1db23a3c36f11b512e607a84b88e8b1d143a382c50ec5209614383b1028d) (ReplayFast.packedGroup 6 0x15340cf849103de16240cc87970a4a183430285b90c06052c5f281890d72024c04b819d0d2224f405880c700e20d4c0e28b028313067c24881ef0126025c055818916461c7c03881d90bd106261ed872880e3025c16e801d033a067c00a8b07164607cc0f881c5038e175454280c716c61414038846b0d39052e08f86c08243149c36086930e05047e055870281d702e404b81390c6e03ac103816b0246048408f86ff0da61a2c33283d70f2e183430286070b9617b432d814b0abe148c0fe81fb036206cc0ee86f50bd60ecc2d181a30dd5052e2c481a1033e06242a6849103de024c0a580e70451081e05c81390c6e03ac0cf82070bfa183433d86650daa1bfc0a085270cde161c0c683d70b9217fc2a6863b09220fe40f78261045a1bb2130c097033a0ecc37b81b116062c1c1a9870e8283067c37f85270b0e10fc0a085fe840f172c05c81390c6e03ac1308207087d09862e581a1033e1994303865b028a0f5c21f83030126039c0f784910aa208a612182610dd505161eb8144840f067c049822903dd05260ce819f03de12fc25386250db1051633286070cb61624091819f07ee05042c640eb817204e431b870b01d6048c38c819f0b1e163404980d303dd04b603386b681d70f4c399872d01d61cbc1b7869e81d70cec1f88b5c817306840cf82b905660ac41ce8521023a04b405c87190dbe1bf439986d104e203ac0a283d30771051631a860f176103ae04b80b90dbe0e7437e81b10e3206840cf82b1025a1b4415c8733053a05240f7826b058e0f4c075829d040e0512135c19d033e2b945858207974e10cc2f28a18829302e4069c4a70e5902e60d0819f056204b408e839d012e02e40a4826b0362034c36182070342067c158812d0d860b2414e81450c4e0dbc348420785721b341e88611029a2f42069c0970342067c158812d017205241ce826b03620ae416582cd0e2a0f54069820703de0b2c114c4a70e1d081e0f680eb85720a740ce819f15d22c5c0758b11174e17942eb8881161d034e15c82cb0e2a0f54166839d0342067c158812d04d6051430080d2828b06740cf898515cd03ae00b84210822107420c80ea81a7005c23b819f092207bc04982b9053a10840d08411083a067420c843301a62bc457688810bae17945d38aef01d70d4c49240d385721c540d0819f056204741598521053a025c06983b70c6a17340a28229006e032405a81ad040e03aa069c4cf125e034a135c6f705961afa0a4c6d505961ae205cc097029202e40d882e6829306840cf82b1025a0acc290839d05721bdc37d81490d7d02e60ce839d05ce02e4111826b05262bd2173c1a1033e0ac409682b30a420ae436a86db0d7205260c583d5036a05045f940b9853a0ae40d0819f056204b40ce8ae5023a025c0a486c30d9a162413882e70c1a181430185ed01720f443138bd0829306740cf8ae503420acc290829d02922c2c1eb8b0703121c3c1a88b0316022e9c5db88808313062c5f9414987ae0ae40d0819f056212440f78093023a052438a8589139105260d0819f05660ac424881ef012605e42b88097036a05242e385ed0c5a02e4334871106660daa0a4c093023a06240a4439d834206740cf82b3056215bc1ce414189220502371c19d033e071457246b5803a0054037467d87c2156a1d9c4210342104420e819d08320b3c33e8291076519f60d0819d059e1084208841d0832097c1d9425184be1ad2127c2a5049e094433e46e18b2a276a1e5c59307951b5e34b8695057a1a4235dcafd038e2d3a357ca9f038a292a2a5c4bf0e39025e2a586bb0dc6067c2c780970dd21abc2c984a50dc207bc0498947079e0f4c2ac85310dcd025e371858f0a961aec0c581a1033e0b2c1eb86d70dc20ae415986e70a4206d45f980930922025a36bc6e30a961aec0c587230126251a349c0ab094e025a2a5c54b079e1b9405584a706bd152e2a586e10dc61a4c0ca86d70e471b8c04b8491094a1ba415f852717e51c7e0d08b65045a2cb22a5c1a1033e152a38ec06f0c491b5e05586e4857304d415c46af8342067c29941138676044a355c5d10a3613d414940998b16026234cc15701162f9a336c58912a60b9a322c2c9107118ce00b85370a7627c2315c4a5098918a61628898857306840cf853d057118060c5818983121a5a2ffc3d70a9d10162b4867885cb101417245d18b2a26421cbc283051e028217cc0ab02bd005e00b82f885f7261459f4017802e17fa17bc2cb0369005e17b801705f61aac1d8872285af0b5c1cb85d08bff18041d685ff0d55180638f85ff85ee005e00b83288ba3183433245bd89ea14622d8c17d0b01097e27a825e8a9704b41584479847208dc56d447588f211d217cc01705f1150e107825f04ba15bc0ed42f9907a150c17c451d838a2c4a17cc2f915220bdc547883d0a3a1c722a1c6d70d32019c35545398ade155228ec2f705f211f2115c261045513664c389830a96189217dc4f305f511f625a83668063083c018447b88d6287223cc2cb049511d612587551015117611c822a87ff0ec43da43718c520dc204ec09d0ffd0ff6107829a87ef0afc45043c387860e3a13dc3b101fa09ec3de4085810a221a143c28710850e6e1668824873313fc26c4381846a08c45b0435b8b221472071c2cf01c619b21a5c4f312450cde16688cc85e3)) (q (ReplayFast.packedGroup 6 0x5b42fd80c7117a0aac0328063020203340eb80fb092901c60038121000e06240d0819d00e2099c144828b04a206ca038c01500e2025c5d886090c0a17e433585ed016a163c00a82bb00e2008c2c981a1033a0dbc04186f90e361c9416784a50cf21c9c05b846b09ce1caa05bc4590df21bbc38d83b308d6143c39540b5816206c40fb8279053e158412940838d26001a038c0070d261a6a00ac1a1033e008c299800707ce1c0a003c015000e01c40d0819f004614cc04b84a503de1b5c0498083016a1b0435c829f036209c430886090c0a17e42f682530ac209e205ac195012e02c415e86d301721842041c19f0046129400a800700e206842998541012e067436186ff0daa0a7c16081b115e6125432c85e111022bb200ac0070342067c0118533012e0b740ce8015094a1bdc36186ff01d61a5c16782c101621c4c376811f0766034c14886a70e2e03fc31c4015833e008c2528007034214cc0ce80150d821afc35c82bb023e1af41d984df04ce0a2c12f86ce802b067c01184a5000e068429982bd058e1bd436986eb023e020c1d984cc800f06840cf80230a66005400386f50d7e1bdc2c78593094a07bc0498947079e0f4c2ac85310df5001e09280710342067c0118533000e1b0407c86ff0342067c0118533012e02d40d886d2816b06840cf80230a66025c29281230c1a1c0c0b580b1016e02d42e5812c81f306840cf80230a661b040388097033a12bc0f98705094a1bfc0f78525012624f430685cb0c4e04f4581833b0e0d001e03880230a82025c0d0819d03b203e457582050402050425684a5161610cc24b8b930cb2001c4c441418342067407c8aeb040201c404b81d90282008c0a184a90e1d050e0ce80230a822c2c21984970cb217844408b00828306840ce80f915d6080c1028071054a0a8c04b81d703b20b742c785250246183430280b1016e172c2ea84ed02822c2c219812500e2008c2a08b930d0e04b43474141833a008c25481ed154200cc34785ae824714945d681fc81f301c404b81d9024a008c2a082dd034207cc0db81410286163c2928605028a03e409182a709521a1c2ea8b2f09d610cc5c941458a4a18142fd8097036e06c401182a90a52051425486d8828b06840118541165e10cc3448b928287025c0d886d48283025c0d881f103e60b74151824f0b1e1b52092c199031a1b0a00ac1a1033e008c2998015023a03e409286c10d22049c1b786cd0c7e1b22092c11d0342067c01185330246049434a870706de18fc38240f98342067c01185330e06048c36340eb8dfe048c3614015812e03ac0588697012e03ac0588691012e01c407585250c1a172c302858f03e202d405b80b102ce04b40ce8071012e07c40d08aeb03ea0b3c0cf80230a660b740128419002a1c0c39382a50baa139427389190e560a4407c86ad0dde03a455a412d833a068457580230a82067c25481ef1616024c23b843302861a1424b80c9006e03ee5c3859c81d706840ce8023012e0b740cf84a503de024c49e811f01d604b40c685a701f609941f08bfe825b06840ce82cf0d861b2c3cb83ad0d4103ae2e3860505ea03aa08fc023079e156a075c5250d85034e0d0824080e301c406980230b26129434b836f0e2212d4075871713b61c32075c19f0046129404b869701621a3436a854105ba06840ce858b01d61bdc0d884e915ca2b8457481f70542081424a84330bde158c32884ab095a174a075c58b00461a5c1b78711096a164c31584590daa06840ce82cf0e26115435340d380e206840cf80230a66025c06982bb057a1af435c858f0b26129436b80b106de1b2425a862b08b21b144ed86cf02ca0a2c30486050cd617b40fd81f70ac206c428783b30d7d034e0cf80230a82129459384950cae186c0cf8575164101c60d0819f004614cc37f81a1033e008c29986d3012e1a5405886c1031a164c25281ef01260dbc38284b500e207dc0d886f5010602e630685b9018e019c3524083834206745d8816504ce097c38440718da617b430281650e02276c3844023804602e404b819f0d26129c31b81ef012603ac03886c30da21a442c480b1032a0bac30685b901a501c604b80710d3e02c405c87190c02008c34980eb033e129c0f780930c6e020c06385b70c161acc35b4083817201c434f80230d2604b407540718172008c34980eb0c6e01c434b8083012e1a5c05886ff024618040cf84a703de024c06385b50b92196c0a0408380ce1a9a038c6010172025c011869301d6067c25381ef012618dc0388665036a18342dc81450d2a02c406386e308fe020c44585f303b903ae31b86d50dbe1b4c0a286b880471c3c39680b90db2067c07581ef012624f409c814b057e149430685b9004503ae05c81ed01d61ad40a440d3818e019c35040718172034c03840eb83461cb2069c0eb0c6e067c349811f03de034c0d1c2bf0e05047e39682bf023d03ae0c4863680e303ac03886c303131a4c387407181d601c4368818903461b7a0c4c0ab0e5901c607585250c1a181c2dc865b00e206241038093045202ac0114101833a303a011c097004a0074011801503321a6c05880c700ce0402114c3cf07a21b34363869106de2734364420781d6068c0c441b3851209c435141a3833e07bc00e819d002a152a0c4c6b902431a4c36c40718b1203ac05c81210a9e) (ReplayFast.packedGroup 6 0x16c02b807280bb00fc065400d801a01720c9c00d0ce10636006818c828700340a14085801a02120c2c00d0751060e00684b682db0034268413f801a27da094c00d1779046600684d2822b003408c410f801a114a07dc00d01f503b6006851281ab003423240cb801a2e02064c00d01a901f6006858080e700340c24053825a1462024c03d00dd0116006805d063d00e6431836f0ea500360648a05142606740248039001a01142b5857907de014c28185150e6a27e4039836313fa26ec1a389a9141e10bc23b807c80e70fbc024856b0af2145439a89f90a32140c509819d007201cc1488b8313260c243108647086e1382039c03907da0fbc3dc83ad1159014e1f6805306de01b63c189370e81014e1f683ef01d901260368053039a00e408a810f1336284c02981cd0072266c21b889700e60124065411580a6073401c899b1409014e02981150bbe281401c8880822b24e4016861b05fe2812029c05300db03244984053825200e402986f30141014e0368115027e04a411f83ed030615e41f7829900a6099209fc38d001a01141c287f7048504a62818039005a04a4064819d13d104a601c8985142504562b58579022a14540f94115822a0fb40618771075a1cf208ac129022a03241b1894d001a01141f583ef069227f2094c3ed07de05b208ac1f113f2032601c898480e700b40e2851e80db00e44c289d280a721241944039832627d401c8a3b022a272c09480c907de284c01d807300da250c39a8a2105fe184c2cc81b300a62692036c19313ea00e408a89cb0192071409f89a4807308dc08a89cb12fe088c006804500da00e44ac4193847227ac11c8193022a26d411e896702520324111800d008a0fbc0d0803f0e6a16ac4f281571292278c01982ff0c2616640d9898f00a7014c49341a18472278c11c8115136a03240d182570341068e0648223052506860ee8944832704544da823d12ce0364111800d008a01b44a48157120104fe12b8bc4825304a4518823913cd04a6006804506e60e140d140c98192277c11c89ce822b07fc09f40e7801e04a2064c26701920a0c13e82850af215ac28c87d4819308d4039c945142500e602081570b5500361e78387001a03243fb8b28801b032408a800d08120f3c01c89df13a6068426381d68073039c0648115001a1024050842d00e60f3c0c183ed034206ac20a84c711aa1d740c981c900720cb40e04193822a0034216864f0c9a186c32382fd03ca284a08ac3cf0722064c08a83cf097e0d620c9c1f7101e106c3398115079e12fc1af417d88920c8a073c579019215ac28c40c981920fb41f7884901ce0ca41e780c9179e0e42073c3cf070e1fdc073813f8b7e272c11389f481cf064c07383eb113d039e0738541027e0fb41f780c9109206d425f8326827f0f3c1c880f5027d039e0be80e703f905f6111817d130a25aa0bec201079e155c2b9817d07d603d411f878f056a15fc1018a3b140a27044ba81a684070fb41d6883b057a23b2100c223130a278a0fec3cf07da0fac4608242836b0f3c0da835483ef0f3c1c341f5938a0d3a0f9c3ed0eb907c61f683ef063907764c781c5125906ce1ca85a883570f3c0d084c71476075c502413f85e60f4c1e8882e819304fc25f80c883470fac1f681a3129e06cc4b841a7886e08b44b6413f827e0f3c08a835f0342106c339413f822a0f3c1ac40c9801a197c21681c7027e039c01b80c9079e0e3c3fb81a317de06ac5098a0f137217742a284cb0b41032632f81ed019104fe006842d0cbe071c09f88b313c504fe30f83cf03ba04fc4598a12827f08e45f78a0f034e17742ed8647170e138c2038b948193003421683cf038e07c4509894d00da04fc073823d071e082c3fb80c883e3003421688b2832b065441741dd8a920d520ebc43512f506d62a2854913e5045608a81938ae615ac1e78175894a156208ac1d7079e05d40be83eb07de06dc48881b502b6039c0ec83ad032603fc0f881150b8618240ee82e9121e0dbc3c041f187d607640eb81b504fe07720ebc3cf02ea05f42ab898d03ad07ae3c083d10ef9077647183d111cd076611787e883af0fac0dbc1b710720f4441a41b787a60f5c48b41b587d6229c45541b3847a28c20d1c1eb12fe08b44b141a194520e42064c0c91371067626484cb14021fdc4dc40b381662fe20cbc3c10785065640b881e83231f243c382bf0f11063601e867083130e640bdc7c1025503b607687f107561fba076c3ad01d905b647d83ad0fb505160a28105074505ae279851882cf0df4077838880bb01742f34135826a14f431e414b88d61aaa0a4c0bd004d051e052809f01a505161d0812b09ee08720a1c44d1379005e00b83428283005c29a413d802e26aa096c01709e1049e00b8bea824b005c4d74123802e27c2090c0170c91047e00b83568233005c3404101802e12c207dc0170ab903e600b8baa81d7005c5bd40d3802e2df2013c017004d033600b8422818f195405040b989aa0ef41c140b7896a1b8205ac191023101de0d88076812f11ac279893e81072a7c0e38aa880e305ec2d84031852200c2032c0bd0499002e081800a80c70fec1c84023859a051a00ac2bb0585001e00a80710106008c2c98007094a0f7c0cf81ef01261ca429581270a82025c16e869b0e1e1a3c36c80b1032e149430686050b72)))) (q (q (q (ReplayFast.packedGroup 6 0x93609b800c847b03dc13f4239839a2a4a0ffca7d045a08f453681ff14a5016e02d8bdc843f165409f4109810206e43e081bb021227ba106cb3504722d3206ec0dd043d06ce1c683bb0721069613188cb058a23ba044c089029f0b841498223130a0012031c0630419052e1af835d078206ca088c8d311ce0af441c40cb90d2215c15f8852811301d404480ad82960a6a044c0cb011202b40958298815b11ec044c273142a001c1cf8299058e12fc2318469097a093401e8049011203ac33f81a5019a079c1db8089007a09cc50a80070222053c13c80ad06960d040fa8386849b0b1c25f845f08d2118c1cf829904e60edc14c8223000e04440f784f9049a12340ce86f107690ede1d1812904b6090a1dac98516d62ac409d8b6e8237129408d84c4873f11ac2ca816f800e24740b784c50ba213bc09042c781960c9a096c2c7112a203416588aa819704b4192859701950b3639f83ad0ef50b1e16388e7059a2082163c2c70c8904b60658325000e165424e84a10259098e3b6882283b7083c0ed82628197032c02a806f007a129c1ae87c705360a6412181ef041e2aca1a6c7d307561f5217fc33d01990a1e55981ee819701543e382730536088c14c832504ce0e441c6828704860964454825b041e032c1d18bcd0de20ea41ca40cb8196046c1da428787220f3c1c6826707b6090c4a7830d07be0f9c26f40cb81960e7c1da859307aa1312140c4a90cf9064e2bb827881bb03741db414f807a053c0a98192843713d428a420d871a0e4410683bb1389037e06f80dd05fe086a117c34d022f121411740e981d2045a13ec27d05020a1c146891a850f0a1c42e441181b2206a0c2cba903090fe601d83f888130a0c109416185c205821ffc8a900c50ff64af8860864713f427f824d067a0c8a1fdca0900dd0fe6019803715390fde2b785650a290fbe5c5830887db0b2c463427184e2213216ec2dd0f450fae2b7826284e7004c5e44111942a00fc037812702221ec20d1c595034506060c0827280ff10cc03f416787b6059a1a5c3530d310416082834a87ab127c24d800701990b5e1ea82d6856f0adc3b043e787ce0dbc48683b10fc90f9e39f83b10efd0f7e1288768846f0a3c3b541e1846e08e45624131826207821eccb1b16720f0e23b8338877f256c4a742a3800e0a8a1a7c35d069e0ee61ec835e84e322e41384269851a1ff2113c28b05121fc20c3c3e9077e0e32093c187024d021e1138269010d0ade39083b10d51078600381e1056d0ede06f807284e31f3c13887c2875324ac1d442b5856a217c16582bd10a90ad640287fb0ff907de32982a683c307840fb82b4866f18a44464015802a0cda069c0d307490ece15e88d085470404151416982d21f3209ec13d05510ea64648821058a239a1d1c0b907210e761de838c85870b0c3ec439b928a2cf2109c21300f90e5e23480cc872b26145a9438f8f820e264c581d10a390df64c28a7e86e70dcc0e781cd150d0dce59b81d114e50c8619081cf03862c221b8ca55038a2ad21abc00103860d5a19cc43106710d8e32b861b0ae90d5e00081c512510d565d98a7486a32d240e88a7686932e740d64347930a2cf21a1c1cd0386297a087c1af0376000408742d18b2a12f428881a2832f01f40b6819705a105ee0bd82ce865b15942b884c485bb0b743e6828b0fc10c8657a81c7166d0c7e54281d116c50c0e24f849b098212fc10b40a78856029c22d42d3865e223a142c86105a621ea0c2c18513de033213ec397060609f414287d486070c0c050425389f6094a188caf7038e2d02181c28f05161eca17fc2df00e5039610880e485eb1e143d4879b05ee1e9211dc5670475098e13183fd04c901ae01d8443038e01aa0e5c0eb0531011e0e5804685e71e84437828d10b50bae1b88bb885d30a3c144882285cf0c4c01342dd851e0a2446e42d3836222fa168c4890a7d0b0e1d688f284bf1d7412f846c85830b84066824d023224620c4c2e109fe0624245807c857702841d887b685731e741d6886480bf1d74447805f059d0a063ca879b05021e9a03bc8bf10c223dc43d80770fb102e605c838c8563111c28042ab83221e4a154c5930aa90a9e08c8242854b1f8c3e6878b05ee1f7a151c48f01990a8620f82d30d610a7e0b6838c84bf11244f740d585be01f406a825e850715ec0c083a684ff03c401342798ade09e2096c12d0a2909e6247824c84e703740da426f8a7a1fb2011c3ad004509ae19f836a84c300341904161849a01f204ec96110ae0274434414582c2051212fc5370199084e10984fb0199093e127875a84a70c4422b425186de2382127c7490eee1cf41cd8774849b13f427c80cc845f122403e422989ae14fa113c8b704de2372105c20b044e2da42858b5e844f14242868b60842f04b428b420b96762cdc2838b34840f001c2c981250aa908162c8855482b705e40b9815a840705540a8807284032cec11e8ac083ff03640da41fd888201aa0fbc217019901ae215865c808f011c221806a83e703e42a941f1828206ca0f2c3ff014107760f0848e83af23a413988c483a710cc21b8ade8393034c1d141c1847a2d820dac119043906ce244834e834309c40d881a083571d1c3b341a385be18cc03e408f811e0d32072c10301c906860e985e317610676427848306b9032e18882d080b7) (ReplayFast.packedGroup 6 0x86614c82e1048607bc12d826283ef024c1708007011608640fb8243019a096c08b421981ea2f9a0a2c02106f2034a081c12b028901ce170807d0746040c03941b5843206d210bc00f0036033a109c7c50fa1082e109825508110006077800083af29540e88ace832306440338274802b005425f80a181120cc200ac4bf048a129c0f681e909821284252849d097612fc02a8007042e078405080150416057c0964015800e085c0f080a10416075c1f4895b0029075e003821703c202844d183db000e0cc4193838d053e09cc3e0824a81f703ec0eb428b8b9e0782144c40f05410a160c582d68497092c066427f819e093a13cc1e10b562ca2100c1e10cc62ca207dc28d1175033e187825280f3004403c408f81e603bc013408d811e02340674001835e000407d41e184f2078410042138ace084a02ac327066201543e34245848a03dc1fd833084f308cc118823515a5070623c81c084eb1d8c3a28765057a1d320e0c1c1159909ae41583ad0f1505663e08158823f052408f836a84bf10441ff425589aa0e82129c14906d9086616f8218849f009c0a4826a842b083c1f582b281b70e1c06d838282630ab4098410d958e043453f41bd842a06f43d74215876221fa099c2150265036e06d8390849b019c12a423790ea0f5c40141bd87560ec43d6417383a225120acc36906ce02f40de4133826608e206ec17902e60562039c41104c901c612c825b01ba01c40394195832a08dc1f6829d058a0652125c25307050056126824b08ea0052126c475066e092a0a4c0bb029109061df866081bb01cc15780dc847303ac13242378766237a070c0e1078908764c28b70842715bc2bb857b0425023e240808e81bf037c10e422785161e42051c22711d20a3c051408582aa0544042418386de20a2022c00d00e6011405d8026810f021c050888504ea224a098c0d90305002e0f6800a818f031c13f410f8262043a110c8ff06de1dda0ffc595000e068c0c141e588ee03520d6c0351281069623b8940821f05a416e810e82d305a4198411b8b26046a0cec345004d0236046807282d312fc005415d8156220a09fc48d012207c410941318016049e25f851a821f002c25f8331026100be3f983ab0ff1002e017800b02ba043c0b4402f8016049c53b8b4b167a00bc4ab823916f1049e005815d021e0424093875c821f165446d8bc1027e043a0ccc22110220b8a0aec15d001606062ca88db098905760ae8169824e0b720aec00b024e04c64b78130824f002c19840f9800e03e45e640d58866167c0d640c7818e0a2411b40c78e760a2c3a140a3844e1f4203bc1a5051e0642005c00b014601dc26180d5024e031a06ac00b01460354161808104e1049e2de87be81ab002c05180d502120b0a06ac2c313ba02041428a5a80ef01dc20b80c793ba29da03bc4590eba020403b40a3800e028c23384c300a6002c0b580c705720e6c0ae80d4818f001c23384c300a60d5c06380d581aa1efc27a8116818f001c23384610986014c23784bd018e0d0c24483b48147028c00584bd0986049c0c0835702d20b74212875d111e04241a882ab044607fc5e584dd12f906064ae82dd084905a63e0800706ae0b1c4ca81690eba066404087bb003e0d0c1aa847708e2090415581e70b120d7c1ae86af05da0f8c04889b3006a18140cd8361062e0d942f680c905d6009c06180c101ee07fc0fd8876824f0b74093813192ba0e6a093c46d089212cc163835104be223c11181811651035623084670986031a02cc0590639028e00380a308ce11842618053018e12340f783530721031e1ae81e707761462051c00b05ba002c051895d167a10945a5843105fa11b425987530c26112457c836f0b320c245a340a3801612f426180a306be30141f180c7084a0d5c3ae810901021abc122824f03ca030c0ff40c786ba002c06a824f0966010c35789950686031c06184770122299a06ac00b0966088c1a840a3812602a40518653018e10941c6824503ca1d741bc822b010206d2063c46d0966111c22482b7058d002e235800b082e002c23580c705e20e6a063c00b08d60ca43e082c70de20c341f3400b86521f04231846b08d212f42618007018e0d7c1ac80a90156028c0cd80d5003e09f417082c1024e002c2a18341049a0c8a06ac0c706be028c05581e701520d6419487c108c611ac23484c3000e03541cd85f714160c4c0f880270702156409882b481ab265412083c306a9031e19487c108c611ac23484bd0986001c063801f0582106c06a819d03dd035605481e701460d4c13c8126818f0f84063846308d611a425e84c306720d740f780071566213c59580d5023213dc59485f7068d0ce60f380ab06a60ce415a894516650ce600382df01aa15bc151811905650aae4ca835506c61252063c4c3097a11a423583290f820ce41ae8463018d06460c882ab0fae0af43e5438187b22cca063c329000e26541ab82c70d5e0d544a887310c2e2e1c5c6849308de033408c8241156619dc063424195c6071453340c793660904594830d018d06963b681a48673079c1a9899506aa216419c420d870208321ddc56f09de0a8a130c44904c10ede1b680bd17b90ed609f8bc486a326141aa4343932a0ce41aa42c78686259215fc0c30ea508e61a881cf047109fe39b8757051a1d42131c48b0251)) (q (ReplayFast.packedGroup 6 0x11a00bc7d9002e02643788c0907cd02663ec891d0b2a1f6400b80150989005e0fb873f0fb2005c1b787e4802f1f3c3cf87eb02ca1824335841708b21ab42318469097e070c04c84df002e0f3c0f940998fd61e7c22c87cf01320a643e18bc50f56043c03081a083871fac2c980170ad21bc200bc7cf0d5a070c26f84e7079e1a0c0ec87e7025e005a0fbc46b0fb101361198231009907c60f780bd0875075e243848b01b9074e231839683a3001c10b806e839b247410f41c78eba011a0d8c47d11e1064e3e0844f06d9063e0e68163951608d41be4047841a0d1a015c02b084e011a038c22300e2078206bc0d7115d04161b3836b00b204140a4414395862b04511819281f70dbc07d4085800e04f41ad8303010904f600384bf0279026620189a111ad012e0e380991066050c400874b0f1a0ebc033818f17b6170c304804b1041050e3c68143038d026641381c70e9620843c6828d07622754304836f0cd620c44d08813013211643a58821038e1e341b78831061a275430485c304f6018419740fd851e13a413d80fd0362058a0e3c1d1106220dc0e3882683a30dbc3a541c7802a02da0a1c28f1001045642288690592215a06dc387022a036a013c4510636004c01340d3800e23f4069833f11fa0e940bf8a2680fb01f40a081428387162c28741bf8836082a00bc14107920dfc00b418383061d22080c007020106ce1a683ad076223aa038c071045504661338113882e09c427a89d6810712d40894037806e020a045c3110232022a0cfc1c3039e2c6201bc1c3039e2a8a002c005006d0236002808c80e30014038418d800a07fa0c4c005040501160028044827f001409f416d800a09820a1c005045d045e0028116826300141534129800a0a7a02ec00500b90486002818c822b00140b64111800a04a2076c0050229037600280ec81930014064407d800a01f205ec01503dd02e60028015094e001c0f684bb098202f40af80dd02220a9c09088f1144e0db418a814304da008405c411183da02f406e819f097612fc2528015094e04441b688f082231f0408840bd833e12ec25f84a5002a129c05e88f106da1f0407a8110817b0054253800711e202f405d808e822321840c4862481b308fc06c81110986001425e8131025105f600284bd03fd049625a83b680ff2b1c026c1bf15a201fc5678125153625e430e85e1038e2954026894516ea073c0d98ac0824b06fc56884310aea185c5c38b8d03ce2ae203fc1c714aa117c026cab502fa2b2422281bf15a210c417785750c26185c2cc8b8706120d842be8acb009a126455c847700fe174c4c284db032501360be8ac9156a15d43098599088a0134185839304be04920becab502fa01ac567417d838e05f452a41c7838e01840eb8944838f01844a281cd06e22b04225812504ae06ea0dfc4bf159e067c52a81bf0bbe186c3188ac6833f005403a418b896a016423e414f928a2d4a07dc0fb04261fc2002c14f000a0b8416f828b1309016e4cc805a8207040c12040698316012a004c0c3005616b42d9806900122e620a2c7c117ba0caa070c6470b49033e20d80ce803b001c070401380260512007c01d001d04462bb8110827f067c09f418585060612067c4210511003e00780ce80b3112402c41c5913a0dbc3ad41b7896a005447841b591f20f4447a41978b8a2f6a0c9cad5128a06d456e8193032e29620dacad5128a26140e881cf038e29645628ab7036722d412b822a832f07140e68ab7032e2b1206bc5d90b36035a0cbc197097e2b7a0cbc44b0376095c56a849103a6064c52c802d032e18742f08ad308ba22020cbc30515a9035e21680d7052d064e0be819306c22b5421c803b15ae117c18283ef156d064e56a843900761cd456b819715b20c1430985990afa064a0cbcad5007610e418284bf15be185c5c38b8d157606cc4d9419388be2ada0c8c2691005062647c88d90592226a08cc1cf062101c608c80708223159c12d81b4818b06440c482bd119e064c0cb80c5040e04420cbc0c5023604420c9c0c5094a04420c8c0c50222001c2528bcd00e6209a0c4c0c50222129400382a900e62362062c0c510322082062c2cb018905f61928074826710b40e88224824b08ac4c240478186011a086c81d028a0b9a083c4a507c903e6252855a81ef01d408740f18b261312070c4b5061a0c9c1b3837708d2118c17f40df82460fda038c07101bd02361b3836d02fe023205fc04f017d033611a899a815b06dc4c1408b83862c32042c5670a71003600680ac80e7049419640378986045a006c015000e00dc11f80f501e203dc03981e701120154194846b08c611a426184bd0f820a64170817b010a07dc045835304fe07c4013838703360acc070800c810b064c132817f020e289c0be4073806e03dc07880f5047e005400381ef00aa0224235846308d2130c25e8329053203e43e08073109e2acc27c813280e7005414c82e103de0624111826706ba02141c386f102da01cc1c14085802a0d7414c81ef0312099c37883e900e70e5433b83a8806f0e341c88223002a001c0448331065211ac2318469098612f43e0829901f20b842e0829f019a11bc10c80930486096c12c8197025201cc1de8bbb0626021401b82b505ea0e544c2810c806f2614122819106e200dc5ab4245951a295c01bc03701a9) (ReplayFast.packedGroup 6 0x2a04cc10d144d025617b8182811716f45e2403b818e0dbc01d402f8eb224543bc4015811a005403a8047015a2d0c0b380f5000e2d145998547005d0056046807501322d0400a8b43012a2bdc045809b01ae192c5538b8703ce033c58e40998f820c9a046ca7514fa288c004408591b21da4007825080f301e409e407780ee0212040c9dd001101de04682050a5e14b406f406f896a0482036c00f0315018e0568596809f02b450f4049815a131201bc0ad065900c61118278805300c410a401f87c60e2a003c109021e130c1928469097a0504003800f003e025c0128463015a0e44093804f027e0d4c0f8401f8102025c007801f0f8e28541928025007e039c0798099022e088c1c283f105f5007e084810e801f02b40318077096a13142c1840501e202dc0078145064e009403780490f8200a400f81b300da00bc2fb81bd011600dc07780b1034a06b423881fb0bda18145d0866501c1007e056832d047612d4078804711ca007c0a740778142018e0068063025e0e42031c12f015a12d4007807704e6285419280250092130c23e812900c6051c093826d179901de5ee810e803f007c13e875f00ed051625a800f028a043a097c00d096a04bc0b44147800e0cf41ae4007800e074a029c00700a504160038104804f001c0134141800e06fa03ec00700f904f6003823881bf001c06f4123800e094a08dc007049d0436003814881f3001c11e4045800e0112079c007039103b600381ca81d7001c16840d9800e051a066c00705a9032600381408147001c091407f800e03b2035c00701d501460bd875c8077028c179402d8086001c0864023819203ca004c00914fe00ec0118a8902c629cc545802d150a18542a286190852191c53481a714de03641c8402d94fe2a2c0168051049229ba028c00914fe008c0b18a7315161fd4028807e805b29fc54587f500fe01040ab8985044608b42d58a6e804729fc0468a73031e0334545400994fe008c0048a88804729fc01d8003177218742f0806b14ba124408d842d01f2079c526802d00460d7a08dca6914fe00ec00481a5151103e60e781a881eb046c0568207027a0b7407c83cf0502029e46c88d709bd013648380f50fc500ae0158aa4806b00641a7402d805a00d40d780030f822a0419588d903fa25043b7887b031e11c42dd402d82e6000a011c00302e60f3c01a81af00060c044a0837d0c2e100423b847308e22e1c053849509ba16143e0866d0cea0cac2f681f910f1000e0018b55128a26140168023166d00b60448002804705740264009811a0dcc4a24003950e00b40568b6708662d5432089450c26187430b818f0c4a16642d985e1170e22044a08495171a100459281e70f822abc5ad80c30012000c011880682bb2f3c1904025815a057403a892102ce09f403a816712422854023816102ca020401f802501820aea0b3c0ad08d606020b2c04703c20aea0afc0ad047505360568678824f05341f440fd815a07ba070c0fd05d2064205cc2d902be177420380e0815b005426084bb011a001c24e8127094e128405688f106da05fc0c28164815b005404687c1024e12fc0f6807512de25740238117015a09f42a180b8823f1d243b38777023e1dca0b2c2dd038d057e2a3815e805f212c01740b98172129415a4121811a16540a9867881e70004480405181b207ba027c273142a001c25e835906ba0124028804f0312079c07982a30336050409b812082c31bc4023415f88660d220adc1990485056614d827d038d05361ce818705b60f32056caab057e2a0a046c015094e218425f8075094a06dc05c84c103d2127447884a1000e066c056815900ae1f0412b8161011a09bc1e0819500e60c7a056c625018a256c1f480ac80af06e402b819281fb1e24113878481eb23e407e80f5105d03f61d8858b01fa241419a86430c1e275446f40fd8eee0dbc47f84b5067621f41b3830710d2019c12680fd120602bc46140f591be0ec414684df00e60f3c0a680f505f1053628183b111be0a340a641258f8204920a9c0070a22068a0a6c29b008d04be01f81d0823f19940a68bd2823311ac0834117803e0a64023400181ea000414d810783da165a000c0f505361444149804102a6055c6008007013e00040be823881f7106c158811680572bd459b8a7300562ce2079c53b03b9033e2198b8c804b13dc067401b88d601d2009c0250025003e00d800e81df067c35d40c18446080204cc0fb0e71020e107825c80ef01dc15a407380e60f3c0418531011f164c0ba408391e2001c03983f307ea0fc41e788f907ae012c04188f3011e099c46c82ed0c12170c133801713ba2f6a047c8f1000e020c25a808f0182026407740c191e2001c041808f096a0304077c15b06d9030620580070106023c3ee8319021e059c097837b018200f40af40c1833a047a047c4b501de03cc0a48253144e026418c8345011d026644887dd021d020e097806506ea0f1c1a2808f071501ce0da88f507a6041c025401d813201cc11b8875100621b442e801d010621ca039c07310d90266433886d002a0572039c4a30dba219c03982a8803b1d5c17b82cb0f2e0dbc060886710de0a1400e887081071d5c041887505961e5c1b7886710de12d419d8367061a17da041c75707ba14c4041836f10dd005e00b81190fb1005e3ec8017001a))) (q (q (ReplayFast.packedGroup 5 0xa6c11180850112009400b8267000a0004010801d03aa02f200ec361003a1dfc0178bad00d10076033801d107e01a45d680b2804b277403a8011000a0a6c011c2230041006600880890536088c00c4021800202b40104019800a0004056801913ba008654a8a5102762a4200cc015001e0cbc1c7886a802b00540088005004200640d888f10f82289c032817f017603e4013829a80430044002806d001a23c200ac015097a00440028001008600640d888f100b2289c04c8179020a0de414c80e5053500660068010802b0224008c011001e005400c80970041006600a8017003200944518061010a008c16681970ef5008e00a8017003200944518061010a00440078bb106de182448485c3075a2f6a010c3e7008d00660b48010802b044c008c07507fa0042002c019002a04940028015001e03da00cc015029a001400a800f00ea165416e801193ba0232002c015096a0014027801504ce003c03980a6800b0054261812500220a6c002806f1565004600a8001015a07bc55980d100de04d414c4005802a12d4007829b05260014230851108ce199c03e80110032008413b8122803f00dc0e640158002126407e400b815a00540a189410fea2d42001c0fd0003000403a8119001e000401e806100060094018803b130a0052001c08900030004006800a8003000c00582670002049400f809311e206ac05585891742066c0c1860d00b60b2c2e5811d087d007e07a8220800b0a6c149846702a6244c08040018016000c01480eb0016000c014851108c2119c2ca80f5097a044406480450526008c0eb80050cce007c02080010b5601e200fc00301ea024c4d880590bea23c411081ab038a0bdc0e0822b04d6040c00f4023819208a41cc826502ee05c40bf816d00460db403881c4808b000c014846108ce002c2888111019212f42ca80f500a2028c26a81310082000402280d301b60d2c02640518006002c01482910a22106c002805111e20114036800102b5014600580030a22001423084670222032425e80f5009b024c05580a9020a17d41108095035500a6005829b0532013449a820f048601040f380ed00510136001800b05360a6407a804d081a096c108823f022208a405783a2809b0a6c14c8267059e090c3ae8001032a265c04e4045818a0202013c4bd0a220a4c13284110319000e083800b004e026c12b829b000600041214003806e002c01381e70136095c19882b301ea065400480030f8201440998b58804f03d4198800b015a026c01b815f0536076c111804d014218941c484d9032a1d74169815101b20554052809f01c6009c02240a192ba032c4ce409b8532) (ReplayFast.packedGroup 4 0xcc06a81e50bae101c53585f104120a745594009802202240018005000202b4447875d09fe004c1ae800900be12d419f8317023603e40214009802202240028001015a083c33e800909720652008c0110f82000c03a829b021d0046001801102560562008c075002a00440018295000a005c02b844f00720f2c1b98221059206aa00bc01100060a540028001015a25bc01c84b50796021c08a802a802b00440018295038a015c03a896f1089004600182950ada03040e2805701ed000e03184bd0006006c00a810e8007004406e8005000202b40a5835d0122000a00ac595011500462ca8005029a02b4000835d002203ac559800280231654002814d08ce05ac029833d00d900160088017000a005400080ad0032235c378843d01120a6427f812b02f6033411f81ef03c600b200cc595002a18bc024401780220a6c2ca801504360a4a002c0190096005c00a801104ce0014042801d13ba003c26f8623079e019c01b8bd7011e07aa00ec0150022007400f829a803b001400880890045006600c8011003a088c04480050041007e2ca8049029a247447840198032165400a816f13b9007600e89dd003200441498015003d00760088267010a04e400c801d05ca18242e18595002e005405a80ff01d22764452401d80ee04b200cc0110032)) (q (ReplayFast.packedGroup 3 0x2b4602800708d6118c004800f142a09cc5ef84c3069e02fc0fa80fb071a00fc03f805d00d6020c09b4009800a000405688828007000c004801101ed000e00980090006071c08584ff074e002403d401380060b72004c00900060a62008c005000202b40dd81b900ae104c01a4009802200241078005000202b4143835c801300241338003000a0004056801302560d7c1ae8c0507720f8c199809d023e019c06182a48027004400187c1059e1d7404482230002077c1ca821d015a261405c8b6e801300440448009048e088c00080ad0042294454a8013006607941078ab314d5004e00080ad0042294454a8a7116ea) (ReplayFast.packedGroup 1 0x1405680030002003c1cf800700760cc402a8061011228541a783f908de002a003c003001a0014056800300020d741dc8009033605a400280030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16460 : (runProg 6 (evenMask 217) (s16460,get4 s16460 0) p16460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h48 h76 h82 h84 h86 h88 h94 h98 h104 h106 h108 h112 h120 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u86 Z1212 86) 88) 120)
  have u96 := (R u120 (R u88 (R u86 Z1223 86) 88) 120)
  have u72 := (R u120 (R u88 (R u86 Z1224 86) 88) 120)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s16460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5064 u38 38) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1236,(R Z6548 u98 98),Z1236,Z1236⟩,(R u49 Z2514 49),Z3602⟩,⟨⟨(R u1 Z206 1),Z5509,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1407,(R Z6830 u94 94),Z1407,Z1407⟩,(R u113 Z2732 113),Z3884⟩,⟨⟨(R u15 Z524 15),(R Z5777 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7343 u94 94) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3068,(R Z4474 u36 36)⟩,⟨⟨(R u79 Z752 79),Z6234,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2125,(R u127 Z3263 127),(R (R Z4875 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5139 u38 38) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1287,(R Z6600 u122 122),Z1287,Z1287⟩,(R u113 Z2538 113),Z3647⟩,⟨⟨Z282,(R Z5549 u36 36),Z282,Z282⟩,⟨Z1454,(R Z6921 u94 94),Z1454,Z1454⟩,(R u120 (R u86 Z2792 86) 120),(R Z4050 u76 76)⟩,⟨⟨(R u15 Z620 15),Z5942,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1815,(R (R Z7434 u94 94) u98 98),Z1815,Z1815⟩,Z3124,(R Z4582 u36 36)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6284,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2236 u108 108),Z3324,(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5222 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z6700 u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,(R u49 Z2597 49),Z3763⟩,⟨⟨(R u40 Z357 40),(R Z5615 u36 36),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1506,(R Z7107 u94 94),Z1506,Z1506⟩,(R u120 (R u88 Z2900 88) 120),Z4142⟩,⟨⟨Z691,(R Z6026 u122 122),Z691,Z691⟩,⟨Z1905,(R Z7649 u98 98),Z1905,Z1905⟩,Z3177,(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R Z969 u87 87),(R Z6432 u108 108),(R Z969 u87 87),(R Z969 u87 87)⟩,Z2329,Z3432,(R (R Z4981 u36 36) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5268 u36 36) u38 38) u84 84),Z141,Z141⟩,⟨Z1390,Z6775,Z1390,Z1390⟩,(R u120 Z2678 120),Z3847⟩,⟨⟨(R u65 Z450 65),(R (R Z5717 u38 38) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7294,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2989 u42 42),(R Z4322 u87 87)⟩,⟨⟨(R Z723 u94 94),Z6118,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1977,(R (R (R Z7726 u94 94) u108 108) u122 122),Z1977,Z1977⟩,(R u63 Z3241 63),(R Z4836 u72 72)⟩,⟨⟨(R u86 Z1058 86),(R (R Z6494 u94 94) u98 98),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u106 Z2391 106),Z3496,(R (R Z5019 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5103,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1257 u17 17),(R Z6558 u98 98),(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R u49 (R Z2524 u17 17) 49),Z3616⟩,⟨⟨(R u65 Z226 65),Z5519,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1411,(R Z6837 u94 94),Z1411,Z1411⟩,(R u113 Z2743 113),(R Z3907 u84 84)⟩,⟨⟨(R u79 Z556 79),(R Z5790 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1788 u36 36),(R Z7350 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3086,Z4506⟩,⟨⟨(R u15 Z760 15),Z6246,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R u63 Z3268 63),(R (R Z4910 u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5149 u36 36),Z35,Z35⟩,⟨Z1294,Z6620,Z1294,Z1294⟩,(R u49 Z2543 49),Z3691⟩,⟨⟨(R u86 Z292 86),(R Z5557 u38 38),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1470,Z6979,Z1470,Z1470⟩,(R u86 Z2799 86),(R (R Z4082 u36 36) u76 76)⟩,⟨⟨(R u79 Z645 79),Z5982,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z7567 u94 94),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u63 Z3137 63),(R Z4602 u38 38)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z6312 u98 98),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,Z2241,Z3352,(R (R Z4936 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5236 u84 84) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,(R Z6712 u122 122),Z1343,Z1343⟩,(R u113 Z2623 113),Z3794⟩,⟨⟨(R u1 Z414 1),(R (R Z5654 u38 38) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,(R Z7119 u94 94),Z1513,Z1513⟩,(R u49 Z2920 49),Z4158⟩,⟨⟨Z695,(R Z6060 u94 94),Z695,Z695⟩,⟨Z1919,(R Z7679 u108 108),Z1919,Z1919⟩,Z3196,(R (R Z4758 u36 36) u72 72)⟩,⟨⟨Z979,Z6442,Z979,Z979⟩,Z2344,Z3452,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5276 u36 36) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1395,(R Z6782 u94 94),Z1395,Z1395⟩,(R u120 Z2685 120),Z3858⟩,⟨⟨Z471,(R Z5730 u96 96),Z471,Z471⟩,⟨Z1629,Z7305,Z1629,Z1629⟩,(R u63 Z3025 63),(R Z4366 u87 87)⟩,⟨⟨(R u15 Z731 15),(R Z6130 u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2025 u104 104),(R (R Z7731 u94 94) u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3250 127),(R (R (R Z4850 u38 38) u72 72) u96 96)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6514 u94 94) u108 108),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R Z2398 u112 112),Z3522,(R (R Z5024 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5114,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1264,(R (R Z6566 u98 98) u122 122),Z1264,Z1264⟩,(R u113 Z2529 113),Z3620⟩,⟨⟨(R u65 Z239 65),Z5531,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1424,(R Z6858 u108 108),Z1424,Z1424⟩,Z2753,(R Z3978 u72 72)⟩,⟨⟨Z586,(R Z5802 u38 38),Z586,Z586⟩,⟨Z1799,Z7375,Z1799,Z1799⟩,Z3106,(R Z4522 u96 96)⟩,⟨⟨(R u15 Z764 15),(R Z6254 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R u127 Z3291 127),(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5157 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1299 18),(R Z6672 u122 122),(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u49 Z2547 49),Z3737⟩,⟨⟨(R u15 Z308 15),Z5575,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1494 u94 94),(R (R Z6996 u98 98) u108 108),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u127 (R u120 Z2834 120) 127),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z656 79),(R Z5992 u98 98),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z7587 u94 94) u122 122),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u127 Z3153 127),Z4686⟩,⟨⟨Z922,(R Z6348 u122 122),Z922,Z922⟩,(R u48 Z2261 48),Z3378,(R Z4966 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5247 u84 84) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,(R Z6726 u108 108),Z1356,Z1356⟩,(R u113 Z2634 113),Z3810⟩,⟨⟨(R u1 Z424 1),(R Z5671 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1522 u22 22),(R Z7126 u94 94),(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u113 Z2952 113),Z4186⟩,⟨⟨Z706,Z6080,Z706,Z706⟩,⟨Z1958,(R Z7687 u122 122),Z1958,Z1958⟩,Z3203,(R (R (R Z4773 u72 72) u84 84) u96 96)⟩,⟨⟨(R u18 Z986 18),(R Z6454 u98 98),(R u18 Z986 18),(R u18 Z986 18)⟩,(R u48 Z2351 48),Z3463,(R (R Z5004 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5301 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1399,(R Z6813 u108 108),Z1399,Z1399⟩,(R u49 Z2701 49),Z3866⟩,⟨⟨(R u106 Z495 106),(R (R Z5753 u36 36) u38 38),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7328,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3049 127),Z4414⟩,⟨⟨(R u79 Z743 79),Z6148,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u40 (R (R Z2053 u36 36) u38 38) 40) u56 56),(R (R (R Z7762 u98 98) u108 108) u122 122),(R (R u40 (R (R Z2053 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2053 u36 36) u38 38) 40) u56 56)⟩,(R u127 Z3254 127),(R (R Z4862 u36 36) u72 72)⟩,⟨⟨Z1141,(R Z6524 u94 94),Z1141,Z1141⟩,(R u48 (R u40 Z2465 40) 48),Z3553,(R Z5034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5129 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1282,(R Z6584 u108 108),Z1282,Z1282⟩,(R u113 Z2533 113),Z3637⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5541 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6881,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z4012 u36 36) u72 72)⟩,⟨⟨Z590,Z5826,Z590,Z590⟩,⟨Z1810,Z7395,Z1810,Z1810⟩,(R (R Z3120 u108 108) u122 122),(R Z4550 u96 96)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z6270,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z2197,Z3318,(R (R Z4925 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5164 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1306 18),(R (R Z6686 u108 108) u122 122),(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R u49 (R u18 Z2551 18) 49),Z3758⟩,⟨⟨(R u15 Z320 15),(R (R Z5599 u38 38) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,(R Z7071 u94 94),Z1499,Z1499⟩,(R u127 Z2849 127),(R Z4122 u84 84)⟩,⟨⟨Z671,(R Z6012 u108 108),Z671,Z671⟩,⟨(R Z1896 u38 38),(R Z7641 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3164 127),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6412 u98 98),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R Z2319 u47 47),Z3397,(R Z4971 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,(R Z6747 u122 122),Z1370,Z1370⟩,Z2647,Z3817⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7151 u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2958 113),(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R Z718 u94 94),(R Z6100 u122 122),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z7700 u94 94) u108 108),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R Z3227 u94 94),(R (R (R Z4804 u38 38) u72 72) u87 87)⟩,⟨⟨Z1038,(R Z6476 u108 108),Z1038,Z1038⟩,(R u106 Z2379 106),Z3489,(R (R (R Z5012 u36 36) u38 38) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5454 u36 36) u87 87) u96 96),Z194,Z194⟩,⟨Z1403,Z6826,Z1403,Z1403⟩,(R u49 Z2712 49),Z3875⟩,⟨⟨(R Z506 u76 76),(R (R Z5760 u36 36) u38 38),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7338 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3057 127),(R Z4434 u38 38)⟩,⟨⟨(R u79 Z748 79),Z6160,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u106 Z2113 106),(R u127 Z3258 127),(R (R Z4868 u38 38) u72 72)⟩,⟨⟨(R Z1151 u24 24),(R Z6536 u98 98),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u48 (R Z2477 u47 47) 48),Z3575,(R Z5056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5071 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1247,(R (R Z6550 u98 98) u108 108),Z1247,Z1247⟩,(R u49 Z2515 49),Z3613⟩,⟨⟨(R u1 Z213 1),(R Z5510 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1408,(R (R Z6834 u94 94) u108 108),Z1408,Z1408⟩,(R u113 Z2733 113),Z3885⟩,⟨⟨(R u79 Z550 79),(R Z5778 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7345 u94 94),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z3071,(R Z4478 u38 38)⟩,⟨⟨(R u79 Z753 79),Z6236,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2135,Z3264,(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5146 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1288,(R Z6612 u108 108),Z1288,Z1288⟩,(R u113 Z2540 113),Z3651⟩,⟨⟨(R u86 Z283 86),(R Z5550 u36 36),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1464,Z6929,Z1464,Z1464⟩,(R u120 Z2793 120),(R Z4070 u76 76)⟩,⟨⟨(R u15 Z621 15),Z5968,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R Z7440 u94 94),Z1817,Z1817⟩,(R u63 Z3126 63),(R Z4584 u36 36)⟩,⟨⟨(R u18 Z878 18),(R Z6290 u122 122),(R u18 Z878 18),(R u18 Z878 18)⟩,(R Z2237 u108 108),Z3325,(R (R Z4931 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z5224 u84 84) u96 96),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z6704,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R u49 Z2598 49),Z3764⟩,⟨⟨(R u40 Z366 40),(R Z5616 u36 36),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1507,(R Z7108 u98 98),Z1507,Z1507⟩,(R u120 (R u88 Z2903 88) 120),(R Z4146 u96 96)⟩,⟨⟨Z692,(R Z6028 u122 122),Z692,Z692⟩,⟨Z1911,(R Z7650 u98 98),Z1911,Z1911⟩,Z3190,(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R u18 Z972 18),Z6436,(R u18 Z972 18),(R u18 Z972 18)⟩,Z2338,Z3434,(R (R Z4982 u38 38) u76 76)⟩⟩,⟨⟨⟨Z147,(R (R Z5269 u36 36) u84 84),Z147,Z147⟩,⟨Z1392,Z6776,Z1392,Z1392⟩,(R u120 Z2679 120),Z3848⟩,⟨⟨(R u65 Z452 65),(R (R Z5720 u38 38) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1619,Z7295,Z1619,Z1619⟩,(R Z2990 u42 42),(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R u15 Z726 15),Z6120,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1978 40),(R Z7727 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 (R Z3247 u47 47) 63),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨(R u86 Z1059 86),(R (R Z6496 u94 94) u98 98),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u106 Z2392 106),Z3510,(R (R Z5020 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5104 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1259 u17 17),(R Z6560 u98 98),(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u113 Z2525 113),Z3617⟩,⟨⟨(R u65 Z227 65),Z5520,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,(R (R Z6838 u94 94) u122 122),Z1412,Z1412⟩,(R u113 Z2744 113),Z3927⟩,⟨⟨(R u79 Z557 79),(R Z5791 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1789 u36 36),(R Z7351 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3087,Z4510⟩,⟨⟨(R u15 Z761 15),Z6248,(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R (R u106 Z2185 106) u108 108) u122 122),(R u63 (R u48 Z3270 48) 63),(R (R Z4911 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5151 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1296 18),(R Z6628 u122 122),(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u49 Z2544 49),Z3716⟩,⟨⟨(R u86 Z293 86),(R Z5558 u38 38),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1471,(R (R Z6987 u94 94) u108 108),Z1471,Z1471⟩,(R u63 Z2821 63),(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R u79 Z646 79),(R Z5986 u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z7577 u122 122),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u63 Z3140 63),(R Z4614 u38 38)⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z6316,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,(R u48 Z2248 48),Z3357,(R (R (R Z4957 u38 38) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5237 u36 36) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1349,Z6719,Z1349,Z1349⟩,(R u113 Z2624 113),Z3795⟩,⟨⟨(R u1 Z415 1),(R Z5661 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,(R Z7120 u94 94),Z1516,Z1516⟩,(R u49 Z2921 49),Z4166⟩,⟨⟨Z696,(R Z6062 u98 98),Z696,Z696⟩,⟨Z1920,(R Z7680 u108 108),Z1920,Z1920⟩,Z3197,(R (R Z4759 u38 38) u72 72)⟩,⟨⟨Z980,(R Z6448 u122 122),Z980,Z980⟩,Z2345,Z3456,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5277 u38 38) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1396,(R Z6788 u108 108),Z1396,Z1396⟩,(R u120 Z2690 120),Z3860⟩,⟨⟨(R Z483 u42 42),(R Z5741 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1630 u24 24),(R Z7321 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3031 63),Z4374⟩,⟨⟨(R u15 Z732 15),(R Z6132 u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2027 u104 104),(R (R Z7743 u98 98) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3251 127),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u86 Z1112 86),(R (R Z6516 u94 94) u108 108),(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u127 (R u79 Z2443 79) 127),Z3524,(R (R Z5027 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5118 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1265,(R (R Z6568 u98 98) u122 122),Z1265,Z1265⟩,(R u113 Z2530 113),Z3632⟩,⟨⟨Z247,(R (R Z5532 u36 36) u96 96),Z247,Z247⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6875 u108 108),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨Z587,(R Z5805 u38 38),Z587,Z587⟩,⟨Z1800,(R Z7389 u108 108),Z1800,Z1800⟩,Z3115,(R Z4530 u96 96)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z6256 u98 98),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z2189,(R u127 (R u120 Z3292 120) 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5159 u38 38),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1302 18),(R Z6676 u108 108),(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R u49 (R u18 Z2548 18) 49),Z3739⟩,⟨⟨(R u15 Z309 15),Z5579,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1495 u94 94),(R Z7027 u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u127 (R u120 Z2837 120) 127),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z658 79),Z5994,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,(R (R Z7633 u94 94) u98 98),Z1871,Z1871⟩,(R u127 Z3154 127),Z4706⟩,⟨⟨Z923,(R Z6406 u94 94),Z923,Z923⟩,Z2300,Z3380,(R (R Z4968 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5248 u36 36) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1363,Z6736,Z1363,Z1363⟩,(R u113 Z2635 113),Z3813⟩,⟨⟨(R u1 Z426 1),(R Z5679 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1525 u22 22),(R (R Z7127 u94 94) u122 122),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u113 Z2953 113),(R Z4206 u84 84)⟩,⟨⟨Z708,(R Z6084 u108 108),Z708,Z708⟩,⟨Z1959,(R (R (R Z7692 u94 94) u98 98) u108 108),Z1959,Z1959⟩,(R Z3224 u122 122),(R (R (R Z4774 u36 36) u72 72) u84 84)⟩,⟨⟨(R Z995 u24 24),(R Z6456 u98 98),(R Z995 u24 24),(R Z995 u24 24)⟩,(R u48 Z2352 48),Z3465,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5305 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1400,(R Z6818 u94 94),Z1400,Z1400⟩,(R u49 Z2705 49),Z3868⟩,⟨⟨(R u106 Z503 106),(R (R Z5755 u36 36) u38 38),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7330,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3050 127),Z4416⟩,⟨⟨(R u79 Z744 79),(R Z6150 u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,(R (R Z7768 u98 98) u122 122),Z2083,Z2083⟩,(R u127 Z3255 127),(R (R Z4863 u36 36) u72 72)⟩,⟨⟨Z1142,(R Z6528 u94 94),Z1142,Z1142⟩,(R u48 (R u40 Z2468 40) 48),Z3557,(R Z5046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5136,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1283,Z6588,Z1283,Z1283⟩,(R u113 Z2534 113),Z3639⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5542 u36 36) u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6890 u94 94),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u120 Z2781 120),(R (R Z4014 u38 38) u72 72)⟩,⟨⟨Z591,Z5855,Z591,Z591⟩,⟨Z1811,(R Z7423 u94 94),Z1811,Z1811⟩,(R (R Z3121 u108 108) u122 122),(R (R Z4554 u36 36) u38 38)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),Z6272,(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,Z2198,Z3320,(R (R (R Z4926 u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5182,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1307,(R (R Z6688 u108 108) u122 122),Z1307,Z1307⟩,(R u113 Z2568 113),Z3759⟩,⟨⟨(R u79 Z341 79),(R Z5600 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1501,(R Z7081 u122 122),Z1501,Z1501⟩,(R u120 (R u88 Z2889 88) 120),(R Z4130 u87 87)⟩,⟨⟨Z685,Z6016,Z685,Z685⟩,⟨Z1899,(R (R Z7642 u94 94) u122 122),Z1899,Z1899⟩,(R u127 Z3165 127),(R (R (R Z4740 u72 72) u76 76) u96 96)⟩,⟨⟨(R (R Z965 u84 84) u87 87),Z6414,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,Z2326,Z3417,(R Z4973 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5260 u84 84) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,Z6767,Z1371,Z1371⟩,(R (R Z2668 u36 36) u56 56),Z3823⟩,⟨⟨(R u65 Z441 65),(R (R Z5709 u36 36) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7166 u108 108) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2972,(R Z4234 u84 84)⟩,⟨⟨(R Z720 u94 94),Z6106,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z7702 u94 94),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R (R Z3228 u94 94) u122 122),(R (R Z4816 u36 36) u72 72)⟩,⟨⟨(R (R Z1044 u17 17) u22 22),Z6482,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,(R u106 Z2381 106),Z3491,(R (R Z5013 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z5464 u36 36) u38 38) u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1404,Z6827,Z1404,Z1404⟩,(R u49 Z2717 49),Z3878⟩,⟨⟨Z512,(R Z5762 u36 36),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7340,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3061 127),Z4450⟩,⟨⟨(R u79 Z749 79),Z6162,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u106 Z2115 106),(R u127 Z3259 127),(R (R Z4870 u38 38) u72 72)⟩,⟨⟨(R Z1153 u24 24),(R Z6538 u98 98),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2509 49),Z3589,(R Z5061 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5072 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1248,(R (R Z6552 u98 98) u108 108),Z1248,Z1248⟩,(R u49 Z2516 49),Z3614⟩,⟨⟨(R u65 Z221 65),(R Z5511 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,(R Z6835 u94 94),Z1409,Z1409⟩,(R u113 Z2738 113),(R Z3895 u72 72)⟩,⟨⟨(R u79 Z551 79),(R Z5782 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7348 u94 94) u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z3074,Z4482⟩,⟨⟨(R u79 Z757 79),Z6242,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u106 Z2169 106),(R u63 Z3265 63),(R (R Z4904 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5147 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1290 18),Z6616,(R u18 Z1290 18),(R u18 Z1290 18)⟩,Z2541,Z3661⟩,⟨⟨(R u86 Z290 86),(R Z5553 u38 38),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1465,(R Z6971 u94 94),Z1465,Z1465⟩,(R u120 (R u86 Z2794 86) 120),(R Z4074 u76 76)⟩,⟨⟨(R u15 Z622 15),Z5970,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1854,(R Z7441 u94 94),Z1854,Z1854⟩,(R u63 Z3127 63),(R Z4590 u38 38)⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z6292 u122 122),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,(R Z2238 u108 108),Z3326,(R (R Z4932 u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5225 u36 36) u84 84),Z88,Z88⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z6706 u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,(R u49 Z2610 49),Z3765⟩,⟨⟨(R u40 Z368 40),Z5630,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1510,(R Z7117 u122 122),Z1510,Z1510⟩,(R u120 (R Z2906 u104 104) 120),(R Z4150 u36 36)⟩,⟨⟨Z693,Z6032,Z693,Z693⟩,⟨Z1912,(R (R Z7651 u98 98) u122 122),Z1912,Z1912⟩,Z3194,(R Z4756 u72 72)⟩,⟨⟨(R u18 Z973 18),Z6438,(R u18 Z973 18),(R u18 Z973 18)⟩,Z2339,Z3437,(R Z4983 u76 76)⟩⟩,⟨⟨⟨Z153,(R (R Z5271 u36 36) u84 84),Z153,Z153⟩,⟨Z1393,Z6777,Z1393,Z1393⟩,Z2681,Z3849⟩,⟨⟨Z455,(R (R Z5723 u38 38) u96 96),Z455,Z455⟩,⟨(R Z1627 u24 24),(R Z7296 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z3018,(R (R Z4334 u38 38) u87 87)⟩,⟨⟨(R u15 Z727 15),(R Z6126 u94 94),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2016,(R (R Z7729 u94 94) u122 122),Z2016,Z2016⟩,(R u127 Z3248 127),(R Z4848 u72 72)⟩,⟨⟨(R Z1075 u87 87),(R Z6500 u94 94),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u106 Z2393 106),Z3517,(R (R Z5021 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z5106 u38 38),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1260 u17 17),(R Z6562 u98 98),(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u113 Z2526 113),Z3618⟩,⟨⟨(R u65 Z233 65),(R Z5521 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,(R Z6846 u98 98),Z1413,Z1413⟩,(R u113 Z2745 113),(R Z3931 u96 96)⟩,⟨⟨Z580,(R Z5794 u38 38),Z580,Z580⟩,⟨Z1796,(R Z7359 u98 98),Z1796,Z1796⟩,Z3091,(R (R Z4514 u36 36) u96 96)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6250 u94 94),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R u63 Z3271 63),(R (R Z4912 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5152 u36 36),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1297 18),Z6660,(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u49 (R u18 Z2545 18) 49),Z3733⟩,⟨⟨(R Z295 u72 72),Z5560,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1491,(R Z6988 u94 94),Z1491,Z1491⟩,(R u63 Z2824 63),(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z5988 u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z7584 u94 94),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u127 Z3151 127),(R Z4618 u38 38)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z6336,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,(R u48 Z2249 48),Z3359,(R (R Z4960 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5238 u38 38) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,(R Z6720 u94 94),Z1350,Z1350⟩,(R u113 Z2632 113),Z3797⟩,⟨⟨(R u1 Z420 1),(R Z5662 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1519,(R (R Z7123 u94 94) u108 108),Z1519,Z1519⟩,(R u49 Z2930 49),Z4170⟩,⟨⟨Z697,(R Z6064 u98 98),Z697,Z697⟩,⟨Z1922,(R (R Z7681 u108 108) u122 122),Z1922,Z1922⟩,Z3200,(R Z4767 u72 72)⟩,⟨⟨(R u18 Z984 18),(R Z6450 u94 94),(R u18 Z984 18),(R u18 Z984 18)⟩,Z2347,Z3458,(R (R (R Z5002 u36 36) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5283 u38 38) u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1397,Z6806,Z1397,Z1397⟩,(R Z2697 u84 84),Z3861⟩,⟨⟨(R Z484 u42 42),(R Z5742 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1631 u24 24),(R Z7322 u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z3036 63),(R Z4378 u96 96)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6136,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z2028 u104 104),(R (R Z7760 u98 98) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3252 127),(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6520 u94 94),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3536,(R (R Z5028 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5127 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1274,Z6572,Z1274,Z1274⟩,(R u113 Z2531 113),Z3633⟩,⟨⟨(R Z268 u22 22),(R (R Z5533 u38 38) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6876 u108 108),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z4002 u72 72)⟩,⟨⟨Z588,(R Z5806 u38 38),Z588,Z588⟩,⟨Z1808,Z7392,Z1808,Z1808⟩,(R (R Z3118 u108 108) u122 122),(R Z4534 u96 96)⟩,⟨⟨(R u15 Z766 15),Z6260,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2191,(R u127 (R u120 Z3295 120) 127),(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5160 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1303 18),(R Z6678 u108 108),(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u49 Z2549 49),Z3741⟩,⟨⟨(R u15 Z314 15),Z5586,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1496 u94 94),(R Z7057 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 (R u120 Z2840 120) 127),(R Z4114 u76 76)⟩,⟨⟨(R u79 Z660 79),Z5996,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,(R (R Z7638 u94 94) u108 108),Z1885,Z1885⟩,(R u127 Z3162 127),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨Z934,(R Z6408 u94 94),Z934,Z934⟩,(R Z2316 u47 47),Z3393,(R (R Z4969 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5257 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1366,(R Z6737 u94 94),Z1366,Z1366⟩,(R u113 Z2636 113),Z3814⟩,⟨⟨(R u65 Z434 65),Z5701,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R (R Z7136 u98 98) u122 122),Z1553,Z1553⟩,(R u113 Z2955 113),(R (R Z4210 u84 84) u96 96)⟩,⟨⟨Z712,Z6088,Z712,Z712⟩,⟨Z1960,(R (R Z7694 u94 94) u98 98),Z1960,Z1960⟩,(R (R Z3225 u94 94) u122 122),(R (R (R Z4775 u38 38) u72 72) u84 84)⟩,⟨⟨Z1023,Z6460,Z1023,Z1023⟩,Z2358,Z3467,(R (R Z5010 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5312 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1401,(R Z6819 u98 98),Z1401,Z1401⟩,(R u49 Z2706 49),Z3873⟩,⟨⟨(R u106 Z504 106),(R (R Z5756 u36 36) u38 38),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7332 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3051 127),Z4422⟩,⟨⟨(R u79 Z746 79),(R Z6152 u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u106 Z2110 106),(R u127 Z3256 127),(R (R Z4866 u36 36) u72 72)⟩,⟨⟨Z1145,(R (R Z6532 u94 94) u122 122),Z1145,Z1145⟩,(R u48 (R u40 Z2469 40) 48),Z3559,(R Z5049 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5137,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1285,Z6590,Z1285,Z1285⟩,(R u113 Z2536 113),Z3641⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5543 u36 36),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1447,(R Z6891 u98 98),Z1447,Z1447⟩,(R u120 (R u86 Z2783 86) 120),(R Z4042 u72 72)⟩,⟨⟨Z618,Z5862,Z618,Z618⟩,⟨Z1812,(R Z7424 u98 98),Z1812,Z1812⟩,(R Z3122 u108 108),(R Z4560 u36 36)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6276 u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z2214 u47 47),Z3321,(R (R (R Z4927 u36 36) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5192,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1308 18),Z6692,(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R (R (R Z2593 u82 82) u98 98) u122 122),Z3760⟩,⟨⟨(R u79 Z344 79),(R Z5606 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1503,(R Z7096 u94 94),Z1503,Z1503⟩,(R u120 (R u88 Z2892 88) 120),Z4134⟩,⟨⟨Z688,Z6018,Z688,Z688⟩,⟨Z1900,(R (R Z7647 u98 98) u108 108),Z1900,Z1900⟩,(R u127 Z3166 127),(R (R (R Z4741 u36 36) u72 72) u76 76)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6416,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2327,Z3418,(R Z4977 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5266 u84 84) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,(R Z6768 u94 94),Z1388,Z1388⟩,(R (R Z2670 u36 36) u56 56),Z3830⟩,⟨⟨(R u65 Z446 65),(R (R Z5715 u36 36) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7171 u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2978,(R Z4246 u84 84)⟩,⟨⟨(R Z721 u94 94),Z6108,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z7707 u94 94) u108 108),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R (R Z3229 u94 94) u122 122),(R Z4824 u72 72)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z6490 u122 122),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2382,Z3493,(R (R Z5015 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5472 u36 36) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1405,(R Z6828 u122 122),Z1405,Z1405⟩,(R u49 Z2718 49),Z3880⟩,⟨⟨(R u15 Z518 15),(R Z5763 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z7341,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u127 Z3062 127),Z4466⟩,⟨⟨(R u79 Z750 79),Z6164,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u106 Z2116 106),(R u127 Z3260 127),(R (R Z4871 u38 38) u72 72)⟩,⟨⟨(R Z1154 u24 24),(R Z6540 u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2510 49),Z3595,(R (R Z5062 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5102,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1256 u17 17),(R Z6556 u98 98),(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R u49 Z2518 49),Z3615⟩,⟨⟨(R u65 Z225 65),(R Z5512 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1410,(R Z6836 u94 94),Z1410,Z1410⟩,(R u113 Z2739 113),Z3903⟩,⟨⟨(R u79 Z555 79),(R Z5788 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z7349 u94 94),Z1765,Z1765⟩,Z3085,Z4494⟩,⟨⟨(R u15 Z759 15),Z6244,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R u63 (R u48 Z3267 48) 63),(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5148 u36 36) u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1293 18),Z6618,(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R u49 Z2542 49),Z3668⟩,⟨⟨Z291,(R Z5554 u38 38),Z291,Z291⟩,⟨Z1467,(R Z6972 u98 98),Z1467,Z1467⟩,(R u120 (R u86 Z2795 86) 120),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u15 Z634 15),Z5978,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z7442 u94 94),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u63 Z3128 63),(R Z4598 u38 38)⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z6310 u98 98),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,(R Z2240 u108 108),Z3327,(R (R Z4935 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5235 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R Z6708 u122 122),Z1341,Z1341⟩,(R u113 Z2622 113),Z3767⟩,⟨⟨(R Z374 u24 24),(R (R Z5653 u36 36) u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1512,(R (R Z7118 u94 94) u98 98),Z1512,Z1512⟩,Z2912,(R Z4154 u38 38)⟩,⟨⟨Z694,Z6040,Z694,Z694⟩,⟨Z1918,(R Z7655 u108 108),Z1918,Z1918⟩,Z3195,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u18 Z974 18),Z6440,(R u18 Z974 18),(R u18 Z974 18)⟩,Z2343,Z3451,(R Z4989 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z5275 u36 36) u84 84),Z158,Z158⟩,⟨Z1394,Z6781,Z1394,Z1394⟩,(R u120 Z2684 120),Z3854⟩,⟨⟨Z459,(R (R Z5724 u38 38) u96 96),Z459,Z459⟩,⟨(R Z1628 u24 24),(R Z7297 u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3024 63),(R Z4350 u87 87)⟩,⟨⟨(R u15 Z728 15),(R Z6128 u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2024 u104 104),(R Z7730 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3249 127),(R (R (R Z4849 u36 36) u72 72) u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6512 u94 94),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,Z2394,Z3521,(R (R Z5023 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5113,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1262,(R Z6564 u98 98),Z1262,Z1262⟩,(R u113 Z2527 113),Z3619⟩,⟨⟨(R u65 Z238 65),Z5530,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1414,(R Z6851 u108 108),Z1414,Z1414⟩,Z2750,(R Z3939 u38 38)⟩,⟨⟨Z585,(R Z5795 u38 38),Z585,Z585⟩,⟨Z1798,(R Z7360 u98 98),Z1798,Z1798⟩,Z3096,(R (R Z4518 u38 38) u96 96)⟩,⟨⟨(R u15 Z763 15),(R Z6252 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R u63 (R u48 Z3274 48) 63),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5156 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1298,Z6664,Z1298,Z1298⟩,(R u49 Z2546 49),Z3735⟩,⟨⟨Z300,Z5564,Z300,Z300⟩,⟨Z1492,(R Z6989 u94 94),Z1492,Z1492⟩,(R u63 Z2826 63),(R (R Z4088 u38 38) u76 76)⟩,⟨⟨(R u79 Z648 79),(R Z5990 u98 98),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7586 u94 94),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u127 Z3152 127),Z4646⟩,⟨⟨Z917,Z6338,Z917,Z917⟩,Z2252,Z3375,(R (R Z4964 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5245 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,(R Z6721 u98 98),Z1355,Z1355⟩,(R u113 Z2633 113),Z3799⟩,⟨⟨(R u1 Z423 1),(R (R Z5663 u36 36) u38 38),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1521 u22 22),(R Z7125 u94 94),(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u49 Z2932 49),Z4182⟩,⟨⟨Z702,Z6068,Z702,Z702⟩,⟨Z1923,Z7685,Z1923,Z1923⟩,Z3201,(R (R Z4772 u72 72) u84 84)⟩,⟨⟨(R u18 Z985 18),(R Z6452 u94 94),(R u18 Z985 18),(R u18 Z985 18)⟩,Z2348,Z3460,(R (R (R Z5003 u38 38) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5290 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1398,(R Z6807 u94 94),Z1398,Z1398⟩,Z2700,Z3863⟩,⟨⟨(R u106 Z492 106),(R Z5752 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7324,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3045 127),(R Z4386 u38 38)⟩,⟨⟨(R u79 Z742 79),Z6140,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z7761 u98 98) u108 108),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,(R u127 Z3253 127),(R (R (R Z4859 u36 36) u38 38) u72 72)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z6522 u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,(R u127 (R u79 Z2447 79) 127),Z3540,(R Z5030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5128 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1280,Z6580,Z1280,Z1280⟩,(R u113 Z2532 113),Z3635⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5540 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6878,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R (R Z2778 u22 22) u38 38),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z589,(R Z5810 u38 38),Z589,Z589⟩,⟨Z1809,Z7393,Z1809,Z1809⟩,(R Z3119 u122 122),(R Z4546 u96 96)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6264,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z2193,Z3317,(R (R Z4924 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5163 u38 38),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1305 18),(R Z6680 u108 108),(R u18 Z1305 18),(R u18 Z1305 18)⟩,(R u49 (R u18 Z2550 18) 49),Z3756⟩,⟨⟨(R u15 Z317 15),(R (R Z5598 u36 36) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1497 u94 94),(R Z7067 u122 122),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z2846 127),(R Z4118 u76 76)⟩,⟨⟨Z669,Z5998,Z669,Z669⟩,⟨(R Z1894 u38 38),(R Z7640 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3163 127),(R (R (R Z4734 u72 72) u76 76) u84 84)⟩,⟨⟨Z935,(R Z6410 u98 98),Z935,Z935⟩,(R Z2318 u47 47),Z3395,(R (R Z4970 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,(R Z6738 u98 98),Z1369,Z1369⟩,Z2645,Z3816⟩,⟨⟨(R u65 Z437 65),Z5707,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7144 u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2956 113),(R (R Z4216 u36 36) u84 84)⟩,⟨⟨Z715,Z6092,Z715,Z715⟩,⟨Z1970,(R (R Z7695 u94 94) u98 98),Z1970,Z1970⟩,(R (R Z3226 u94 94) u122 122),(R (R Z4782 u72 72) u84 84)⟩,⟨⟨Z1037,(R Z6474 u108 108),Z1037,Z1037⟩,(R u48 Z2364 48),Z3488,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5421 u36 36) u87 87),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1402,(R Z6824 u108 108),Z1402,Z1402⟩,(R u49 Z2707 49),Z3874⟩,⟨⟨(R u106 Z505 106),(R (R Z5759 u36 36) u38 38),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7333 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3056 127),(R Z4426 u96 96)⟩,⟨⟨(R u79 Z747 79),Z6156,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u106 Z2112 106),(R u127 Z3257 127),(R (R Z4867 u36 36) u72 72)⟩,⟨⟨(R Z1150 u24 24),(R Z6534 u98 98),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u48 (R u40 Z2471 40) 48),Z3572,(R Z5050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5138 u36 36) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1286,Z6596,Z1286,Z1286⟩,(R u113 Z2537 113),Z3642⟩,⟨⟨(R u86 Z281 86),(R Z5546 u36 36),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1452,Z6920,Z1452,Z1452⟩,(R u120 Z2790 120),(R Z4046 u72 72)⟩,⟨⟨(R u15 Z619 15),Z5938,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1814,Z7426,Z1814,Z1814⟩,(R (R Z3123 u108 108) u122 122),(R Z4568 u36 36)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6280,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2229,Z3322,(R (R (R Z4928 u38 38) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5213 u38 38) u84 84) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1317,Z6696,Z1317,Z1317⟩,Z2594,Z3762⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5608 u36 36) u38 38),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1504,(R Z7106 u122 122),Z1504,Z1504⟩,(R u120 (R u88 Z2898 88) 120),Z4138⟩,⟨⟨Z689,Z6022,Z689,Z689⟩,⟨Z1901,(R Z7648 u98 98),Z1901,Z1901⟩,Z3175,(R (R (R Z4742 u38 38) u72 72) u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z6430 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2328,Z3420,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5267 u84 84) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,(R Z6774 u108 108),Z1389,Z1389⟩,(R Z2671 u36 36),Z3842⟩,⟨⟨(R u65 Z449 65),(R (R Z5716 u36 36) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7172 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2986 u42 42),(R Z4250 u84 84)⟩,⟨⟨(R Z722 u94 94),Z6112,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z7724 u94 94) u108 108),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R u63 Z3238 63),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R u86 Z1057 86),(R Z6492 u122 122),(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2384,Z3495,(R (R Z5016 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5497 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1406,(R (R Z6829 u94 94) u98 98),Z1406,Z1406⟩,(R u49 Z2719 49),Z3881⟩,⟨⟨(R u15 Z519 15),(R Z5767 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z7342 u122 122),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u127 Z3063 127),(R Z4470 u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6168 u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2121,(R u127 Z3261 127),(R (R Z4874 u38 38) u72 72)⟩,⟨⟨Z1235,(R Z6546 u98 98),Z1235,Z1235⟩,(R u49 Z2511 49),Z3596,(R (R Z5063 u36 36) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16460 ok16460)
