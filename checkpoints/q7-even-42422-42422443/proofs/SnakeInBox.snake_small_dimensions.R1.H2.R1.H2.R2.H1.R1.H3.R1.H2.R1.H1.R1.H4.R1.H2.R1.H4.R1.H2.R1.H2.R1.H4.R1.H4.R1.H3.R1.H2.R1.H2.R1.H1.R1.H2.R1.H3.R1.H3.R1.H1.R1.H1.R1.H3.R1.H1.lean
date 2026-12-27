import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131954482741264) (lf 91266713714726) (lf 90117)) (node (lf 6509830173) (lf 9297942725255005323292) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967695) (lf 118760074706952) (lf 131405666967695) (lf 131405666967695)) (node (lf 1693423836756607080) (lf 6272559592575707807752) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5033385995) (lf 117660831187030) (lf 7248314416) (lf 5033385995)) (node (lf 12617859212) (lf 837761896110571560) (lf 12617859212) (lf 12617859212)) (node (lf 1761367) (lf 122605479460884) (lf 1761367) (lf 1761367)) (node (lf 2023615) (lf 101164197412872) (lf 2023615) (lf 2023615))) (node (node (lf 114909770817673) (lf 9297978747454954586128) (lf 108863999934534) (lf 114909770817673)) (node (lf 136352328261814) (lf 131953073061934) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990885) (lf 105015306387506) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 101164465389580) (lf 3424553) (lf 3424553))) (node (node (lf 85232590957988797898440714) (lf 131953072652312) (lf 1098992666072973380) (lf 85232590957988797898440714)) (node (lf 1597507) (lf 963883576398102606) (lf 1597507) (lf 1597507)) (node (lf 17181843694) (lf 118760544133190) (lf 17181843694) (lf 17181843694)) (node (lf 3359063) (lf 101165002752020) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 138546786885656) (lf 1098979475557613610) (lf 1089541)) (node (lf 1876101) (lf 9297996768450533867548) (lf 1876101) (lf 1876101)) (node (lf 132505178595473) (lf 860278797688422412) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255135803) (lf 828753600028393480) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206980094371930122) (lf 864770297587499024) (lf 6980075568) (lf 1206980094371930122)) (node (lf 35737416572945) (lf 1080980470076440616) (lf 35737416572945) (lf 35737416572945)) (node (lf 16644776150) (lf 1004411579695415334) (lf 16644776150) (lf 16644776150)) (node (lf 17249018049) (lf 945830694041976840) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161191059) (lf 1080977169930895376) (lf 14497022044) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 981884780768084022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2007269) (lf 108864470450246) (lf 2007269) (lf 2007269)) (node (lf 3506485) (lf 891789696731480076) (lf 3506485) (lf 3506485))) (node (node (lf 51129237020685) (lf 963875879145439256) (lf 972888583474593862) (lf 51129237020685)) (node (lf 127007486173319) (lf 1117024663211278420) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846315699) (lf 945870277333106768) (lf 16846315699) (lf 16846315699)) (node (lf 3539297) (lf 891794097059708948) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 864786790262095907) (lf 118758665060394) (lf 9597689991)) (node (lf 1035927981531660455) (lf 1080980469271134236) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410819158163) (lf 76972190040076) (lf 120410819158163) (lf 120410819158163)) (node (lf 68726792364093) (lf 765686710691774472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973579) (lf 7895909104260166680592) (lf 945853783786160178) (lf 1140973579)) (node (lf 1089973376620322962) (lf 7084369475098456277038) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555817045) (lf 1004406082405629994) (lf 53332555817045) (lf 53332555817045)) (node (lf 3260685) (lf 936823495458422792) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 1135039057157390352) (lf 103361072889916) (lf 117108525670547)) (node (lf 12953559227) (lf 9298140900131284402234) (lf 12953559227) (lf 12953559227)) (node (lf 1925227) (lf 122608163717180) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 747678906567671828) (lf 3522881) (lf 3522881))) (node (node (lf 846764701413228684) (lf 119853210615832) (lf 118761349513298) (lf 846764701413228684)) (node (lf 7047094281) (lf 1135043453861691488) (lf 7047094281) (lf 7047094281)) (node (lf 139104664576213) (lf 14496366687) (lf 139104664576213) (lf 139104664576213)) (node (lf 3482023) (lf 101166210220070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2751602697) (lf 1116999922454822970) (lf 14497022000) (lf 2751602697)) (node (lf 58827831894059) (lf 6715398561528040243240) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158293) (lf 846758100181942292) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007735) (lf 801715505026449416) (lf 1007735) (lf 1007735))) (node (node (lf 26939175854089) (lf 9150341744470226436112) (lf 118759873773628) (lf 26939175854089)) (node (lf 101717107957927) (lf 1080969475362652206) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 105015977410608) (lf 778327) (lf 778327)) (node (lf 3244315) (lf 1098953083654602760) (lf 3244315) (lf 3244315))) (node (node (lf 14429642899) (lf 819747494782369816) (lf 103361341521980) (lf 14429642899)) (node (lf 1564859) (lf 963875879816708160) (lf 1564859) (lf 1564859)) (node (lf 1639378441399517284) (lf 115455096930372) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 81370840170516) (lf 3293515) (lf 3293515))) (node (node (lf 1564833) (lf 7895963154052764991516) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 860285394489851912) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 134153237332072) (lf 7986667575) (lf 7986667575)) (node (lf 3359103) (lf 846767996390572070) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213658325016) (lf 93463052156970) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 7822239228152575868956) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 122604674056200) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956283609) (lf 6936642379230459625480) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11476770955) (lf 1117012567442522202) (lf 108858631045168) (lf 11476770955)) (node (lf 25841409253391) (lf 7600923341861002149928) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748119) (lf 105014500917286) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445859000902036996286) (lf 7305757404690416893960) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 936836693155233932) (lf 1080966174814453776) (lf 945866984770912330) (lf 936836693155233932)) (node (lf 33539064487979) (lf 1135039059170656302) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 122610043469874) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 76972793659404) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 954863182198259736) (lf 115455969345604) (lf 14698127515)) (node (lf 680003) (lf 1135020364117311566) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 108864469794886) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 972880883537641492) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 878301993364799516) (lf 936842186350690346) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 8043645193033766928412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 122604942131212) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980598971) (lf 972868788104249352) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731940491) (lf 981863889643962384) (lf 846777896961278002) (lf 9731940491)) (node (lf 1369129474381381648) (lf 1080981569588084776) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 67626206978131) (lf 122610043371558) (lf 67626206978131) (lf 67626206978131)) (node (lf 3187075) (lf 74774039003144) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 1080980468465827856) (lf 12348883036) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 1117024661198012470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 14967046328) (lf 7986798631) (lf 7986798631)) (node (lf 3506487) (lf 76973062258700) (lf 3506487) (lf 3506487))) (node (node (lf 85837127537679366701088780) (lf 1116998268757737496) (lf 118760544206918) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 131955757416534) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867123) (lf 114356457824336) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342691) (lf 945837292588253204) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208351879) (lf 131954482987054) (lf 1098971775352242218) (lf 11208351879)) (node (lf 1384489) (lf 963856088607408156) (lf 1384489) (lf 1384489)) (node (lf 133605361344659) (lf 122604942589964) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067245757) (lf 74771354484744) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9731956875) (lf 9150287701274697891856) (lf 97863783186482) (lf 9731956875)) (node (lf 7852236821) (lf 9297978763947629002798) (lf 7852236821) (lf 7852236821)) (node (lf 51133398294557) (lf 1004411579963850794) (lf 51133398294557) (lf 51133398294557)) (node (lf 3440913) (lf 945830694713180168) (lf 3440913) (lf 3440913))) (node (node (lf 116558702747794) (lf 819740897712504856) (lf 891816086486958140) (lf 116558702747794)) (node (lf 16980091067) (lf 1117024661466447930) (lf 16980091067) (lf 16980091067)) (node (lf 8255266891) (lf 105015977803836) (lf 8255266891) (lf 8255266891)) (node (lf 3227973) (lf 765693303735009300) (lf 3227973) (lf 3227973))) (node (node (lf 270359) (lf 16106913816) (lf 1098993765584797778) (lf 270359)) (node (lf 58829979639883) (lf 860264503768612872) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104664461525) (lf 14967046252) (lf 139104664461525) (lf 139104664461525)) (node (lf 3375481) (lf 118758396264486) (lf 3375481) (lf 3375481)))) (node (node (node (lf 92918464454789) (lf 981891934036115520) (lf 134152767569968) (lf 92918464454789)) (node (lf 12550791339) (lf 783718700582027304) (lf 12550791339) (lf 12550791339)) (node (lf 64327135043605) (lf 122605479165972) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138689183988937637950) (lf 801715506637062152) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 44533509398541) (lf 7084333429808762830864) (lf 1098981675520393276) (lf 44533509398541)) (node (lf 135802102669479) (lf 927837187193028654) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 111057050353712) (lf 1827023) (lf 1827023)) (node (lf 3473693) (lf 7674512144379207122956) (lf 3473693) (lf 3473693))) (node (node (lf 963870385950048390) (lf 954855485616750616) (lf 936857579513495620) (lf 963870385950048390)) (node (lf 11806208975238779502624) (lf 981890278326222912) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7449731119) (lf 6376095812) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 801722102096216084) (lf 3457359) (lf 3457359))) (node (node (lf 1564827) (lf 9150341751067296202780) (lf 1564827) (lf 1564827)) (node (lf 13960298636) (lf 860290892048072712) (lf 13960298636) (lf 13960298636)) (node (lf 16712130743) (lf 5460866824533992112136) (lf 16712130743) (lf 16712130743)) (node (lf 3473791) (lf 118758396428326) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 107215269134360) (lf 828760199379959850) (lf 1597573)) (node (lf 12953329821) (lf 1080963976596471836) (lf 12953329821) (lf 12953329821)) (node (lf 1712209) (lf 105012488142856) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284696) (lf 7748299118475156291592) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13624369291) (lf 136355549569144) (lf 114356189265968) (lf 13624369291)) (node (lf 131403384971431) (lf 1080969474959999016) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 105015709843494) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067521) (lf 972880882732335112) (lf 8658067521) (lf 8658067521))) (node (node (lf 1543675923) (lf 7822284257551779889168) (lf 118761215950928) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 1080969475899523126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1089999768121016514) (lf 122607492726834) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522863) (lf 118759604977676) (lf 3522863) (lf 3522863))) (node (node (lf 14698111115) (lf 864793387331960856) (lf 14496399428) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 963886874932985940) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 1099000917913403462) (lf 7718199347) (lf 7718199347)) (node (lf 3277149) (lf 936830091722784788) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10000343173) (lf 85768349966364) (lf 93465468239914) (lf 10000343173)) (node (lf 96218610196615) (lf 9298023790048298139676) (lf 96218610196615) (lf 96218610196615)) (node (lf 102157552558725185994768402) (lf 105012756250636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846250171) (lf 9002758780282980319240) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731940485) (lf 1134986279256260624) (lf 101167015985202) (lf 9731940485)) (node (lf 102816619585683) (lf 9150566937645734903848) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 91266445205542) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 972886380290555912) (lf 3285391) (lf 3285391))) (node (node (lf 1677893651) (lf 9298122862643030704144) (lf 134152767570024) (lf 1677893651)) (node (lf 68723839311931) (lf 864793389479493690) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 134153237889140) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 9002902897670079692812) (lf 3440955) (lf 3440955))) (node (node (lf 85837127663781805736230924) (lf 131955220398104) (lf 108858899759174) (lf 85837127663781805736230924)) (node (lf 7047012421) (lf 9298276023513268551766) (lf 7047012421) (lf 7047012421)) (node (lf 68727597867093) (lf 115455701016658) (lf 68727597867093) (lf 68727597867093)) (node (lf 3391851) (lf 1098997066267262996) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13356032135) (lf 927848737836482614) (lf 118759201587248) (lf 13356032135)) (node (lf 57727649128457) (lf 9150566931048665137180) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206032956583854226) (lf 860278798225293332) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153060609606975676) (lf 945830694041813000) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745222795) (lf 6862945479326081286160) (lf 118759202029618) (lf 11745222795)) (node (lf 1387172460931465236) (lf 837765194645454894) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 68725987057693) (lf 122606955757610) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178773) (lf 118756383358984) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 954848888546885656) (lf 936852083566051388) (lf 1237015)) (node (lf 139101174472861) (lf 7896134310629814681664) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943787) (lf 108864469516356) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 801722100888240148) (lf 3162439) (lf 3162439))) (node (node (lf 221199) (lf 138554572242968) (lf 14496399464) (lf 221199)) (node (lf 12175328519691862294538) (lf 1004384089891045384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117027414004498644) (lf 14966128732) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3506553) (lf 801732000116785190) (lf 3506553) (lf 3506553)))) (node (node (node (lf 92368171745412) (lf 1116999922857476160) (lf 103361072824368) (lf 92368171745412)) (node (lf 15772115115) (lf 7084369471799921393704) (lf 15772115115) (lf 15772115115)) (node (lf 134704738771155) (lf 936830092729516052) (lf 134704738771155) (lf 134704738771155)) (node (lf 2105567) (lf 846777894142705672) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072140) (lf 1080959577744588816) (lf 14497022020) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 954858784957300782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095471648) (lf 6376095792) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440927) (lf 747674507178983436) (lf 3440927) (lf 3440927))) (node (node (lf 1261021641035644936) (lf 131952669949976) (lf 108858631045188) (lf 1261021641035644936)) (node (lf 106115557171361) (lf 1116998268757999680) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194287) (lf 14966128708) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 101165002424340) (lf 3162451) (lf 3162451))) (node (node (lf 1826967) (lf 7084333436405832597532) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 122604673859592) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781943) (lf 6936606350433440595976) (lf 16577781943) (lf 16577781943)) (node (lf 756683904920084496) (lf 1098969576328691750) (lf 756683904920084496) (lf 756683904920084496))))) (node (node (node (node (lf 1204363) (lf 119859854393368) (lf 909828291207708714) (lf 1204363)) (node (lf 352291) (lf 8043618171436002656284) (lf 352291) (lf 352291)) (node (lf 6510223377) (lf 1099000913752653832) (lf 6510223377) (lf 6510223377)) (node (lf 1153058410180837560) (lf 666607518889443336) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 15944059559947) (lf 756683904919994384) (lf 1098993765584617520) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 1080977171541508136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1004406082137194534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050873) (lf 9002857859474782650376) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570453523) (lf 1080969473349386256) (lf 118761350168658) (lf 5570453523)) (node (lf 138001394393267) (lf 1080977172481032246) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 12348588095) (lf 7047258181) (lf 7047258181)) (node (lf 3326257) (lf 1098979473544347660) (lf 3326257) (lf 3326257))) (node (node (lf 15944730714125) (lf 1116994970222805016) (lf 134148203970628) (lf 15944730714125)) (node (lf 5302181895) (lf 9298140914424935563348) (lf 5302181895) (lf 5302181895)) (node (lf 16443662515) (lf 111057050501194) (lf 16443662515) (lf 16443662515)) (node (lf 3440993) (lf 81370840334356) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1220741) (lf 1116985074618007587) (lf 891806191956049962) (lf 1220741)) (node (lf 127004935774343) (lf 9150512887853136592924) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410953392339) (lf 936825694683004940) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926889558109) (lf 765686708007419912) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537246853) (lf 6862891436130552741904) (lf 972880885550907442) (lf 10537246853)) (node (lf 102266796662930) (lf 1134999473396383784) (lf 102266796662930) (lf 102266796662930)) (node (lf 999919527894007962) (lf 1098983323579875366) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 9002902895471056437256) (lf 3326217) (lf 3326217))) (node (node (lf 1677893637) (lf 131951059795984) (lf 936852081955340348) (lf 1677893637)) (node (lf 4362575901) (lf 927843784262795322) (lf 4362575901) (lf 4362575901)) (node (lf 8121032805) (lf 118760075132988) (lf 8121032805) (lf 8121032805)) (node (lf 3375425) (lf 76972794019852) (lf 3375425) (lf 3375425))) (node (node (lf 103914654638229) (lf 131955623100440) (lf 1098989367538286666) (lf 103914654638229)) (node (lf 7047012361) (lf 1135039062123446362) (lf 7047012361) (lf 7047012361)) (node (lf 8389566549) (lf 14497079388) (lf 8389566549) (lf 8389566549)) (node (lf 3260781) (lf 81371109064724) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1677795333) (lf 1116999922186387510) (lf 12348588080) (lf 1677795333)) (node (lf 101716168335497) (lf 1134992876326617116) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045651) (lf 122605479002132) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056891) (lf 74774038839304) (lf 1056891) (lf 1056891))) (node (node (lf 13892968591) (lf 7895963147455695224848) (lf 103366441599036) (lf 13892968591)) (node (lf 11437260579116744491030) (lf 7600923345159537033262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12839492374438441811996) (lf 93465736896554) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3424537) (lf 74773770764296) (lf 3424537) (lf 3424537))) (node (node (lf 5838675991) (lf 131951864545304) (lf 118759873118268) (lf 5838675991)) (node (lf 516155) (lf 9150512907644345892928) (lf 516155) (lf 516155)) (node (lf 1126030764498567338) (lf 111057050353732) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457353) (lf 936830091722620948) (lf 3457353) (lf 3457353))) (node (node (lf 86441664369572614215221262) (lf 6862945485923151052828) (lf 134148204101736) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 860280996443275272) (lf 13893197963) (lf 13893197963)) (node (lf 8121147507) (lf 134155384815708) (lf 8121147507) (lf 8121147507)) (node (lf 3375485) (lf 101166210678822) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1006739467) (lf 1117005970372755534) (lf 115454224400432) (lf 1006739467)) (node (lf 1548459) (lf 1080963977401778216) (lf 1548459) (lf 1548459)) (node (lf 134154915848402) (lf 81370236551188) (lf 134154915848402) (lf 134154915848402)) (node (lf 2056415) (lf 936849886690279432) (lf 2056415) (lf 2056415))) (node (node (lf 114908697059465) (lf 7822239221555506102288) (lf 134152767569988) (lf 114908697059465)) (node (lf 136902151184567) (lf 963865984212058158) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 7248535600) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 747674510937079820) (lf 3211559) (lf 3211559))) (node (node (lf 3959660571) (lf 864786790262095896) (lf 118761215098948) (lf 3959660571)) (node (lf 1153027620231151800) (lf 9298276011418640646208) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911023) (lf 14966161476) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 945857086750343188) (lf 3293523) (lf 3293523))) (node (node (lf 1318945) (lf 8043564128240474112028) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 909801897895477256) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926621122665) (lf 630578720796672008) (lf 70926621122665) (lf 70926621122665)) (node (lf 927848735286345744) (lf 118758396723238) (lf 927848735286345744) (lf 927848735286345744)))))) (node (node (node (node (node (lf 286725) (lf 1116999919636250640) (lf 1098969576328986662) (lf 286725)) (node (lf 2214797329) (lf 6863008536317934354460) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 118756383383560) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775554777) (lf 666607514862911496) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5033517067) (lf 131955758227542) (lf 134148203774000) (lf 5033517067)) (node (lf 1433647) (lf 1080966176425066536) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 81371108990996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1958111) (lf 101164197445640) (lf 1958111) (lf 1958111))) (node (node (lf 720655664502898824) (lf 7084387473004291375120) (lf 108864000032838) (lf 720655664502898824)) (node (lf 136351858475176) (lf 1116988373153349678) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876163) (lf 122607492431922) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 76970377740300) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 1116988373152940056) (lf 118761349333060) (lf 10537361555)) (node (lf 565315) (lf 981897974907617358) (lf 565315) (lf 565315)) (node (lf 16175186128) (lf 122610043633734) (lf 16175186128) (lf 16175186128)) (node (lf 3424599) (lf 1098979474081218580) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 138546787147800) (lf 846770192997908522) (lf 872488965)) (node (lf 15302197380) (lf 7600923335263932383260) (lf 15302197380) (lf 15302197380)) (node (lf 16174948497) (lf 747674510333100044) (lf 16174948497) (lf 16174948497)) (node (lf 16980599027) (lf 6936723444023752441864) (lf 16980599027) (lf 16980599027))) (node (node (lf 1206980094170578948) (lf 927820693310210064) (lf 134148203970608) (lf 1206980094170578948)) (node (lf 11215908654132681310224) (lf 9150539916047970631720) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16644776148) (lf 909832139229970470) (lf 16644776148) (lf 16644776148)) (node (lf 17248952513) (lf 118756383162376) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013723795) (lf 9150512881256066826256) (lf 14497022056) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 131953609932854) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 108863999959110) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 936825693676273676) (lf 3359031) (lf 3359031))) (node (node (lf 51131384569877) (lf 981890277923356696) (lf 972891882009526342) (lf 51131384569877)) (node (lf 127008023044231) (lf 1135039061720793172) (lf 127008023044231) (lf 127008023044231)) (node (lf 16309182643) (lf 118761215221840) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 936830093333495828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 118758665158698) (lf 10134560903)) (node (lf 1035923583082487942) (lf 9150539909450900865052) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133605361377491) (lf 122604942491660) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672658419804) (lf 801715503818473480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154255887) (lf 8043483056850111528976) (lf 118759201734706) (lf 3154255887)) (node (lf 4094058517) (lf 7822239238048180518958) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057755) (lf 105014769516586) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293453) (lf 936823496263729160) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 9298275985030361579536) (lf 103361341325372) (lf 117108525670533)) (node (lf 106115557187741) (lf 131953878368314) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449976939) (lf 103361072848956) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 972868788909555732) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 131956025802776) (lf 1098997070428012626) (lf 846763051944411276)) (node (lf 1477224662940811272) (lf 1135043461646352504) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 139104933028069) (lf 14967046248) (lf 139104933028069) (lf 139104933028069)) (node (lf 3228021) (lf 846767993437683750) (lf 3228021) (lf 3228021)))) (node (node (node (lf 2751668233) (lf 927848738507571264) (lf 12348784688) (lf 2751668233)) (node (lf 10994736881380318601250) (lf 6862972514117985091624) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045637) (lf 1004406080929234964) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007711) (lf 7305712368694143107080) (lf 1007711) (lf 1007711))) (node (node (lf 26939175837705) (lf 9297915697060171284496) (lf 103366441795644) (lf 26939175837705)) (node (lf 101717107957911) (lf 9150449847353957941294) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 122608163455024) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 666609713886167052) (lf 3375389) (lf 3375389))) (node (node (lf 12282159239) (lf 837761893560287256) (lf 1098981670956793916) (lf 12282159239)) (node (lf 1564855) (lf 1080981571198697536) (lf 1564855) (lf 1564855)) (node (lf 200119438647396) (lf 122609640030276) (lf 200119438647396) (lf 200119438647396)) (node (lf 3359055) (lf 81371108605972) (lf 3359055) (lf 3359055))) (node (node (lf 1826977) (lf 8043537106642709839900) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 1004400582565707784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130803) (lf 134148204068959) (lf 16712130803) (lf 16712130803)) (node (lf 3383707) (lf 891803990382641190) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 107214061027352) (lf 118758664699946) (lf 1106053)) (node (lf 6509830161) (lf 7896026204447548293148) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 105012488110088) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303956283577) (lf 666607516205088776) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624254603) (lf 16107724896) (lf 108858899480624) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 7822284270745919422504) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415303) (lf 860285396503117862) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105473) (lf 7453331357280361742344) (lf 2105473) (lf 2105473))) (node (node (lf 936836693155233928) (lf 9150422809263519252496) (lf 118760813297738) (lf 936836693155233928)) (node (lf 32439015923739) (lf 9298276001523035996206) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 105015306584114) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 846777894411141132) (lf 3326251) (lf 3326251))) (node (node (lf 12550627475) (lf 100062001020952) (lf 1098993765584617540) (lf 12550627475)) (node (lf 1630403) (lf 1117024662808625230) (lf 1630403) (lf 1630403)) (node (lf 7852679251) (lf 108858631249990) (lf 7852679251) (lf 7852679251)) (node (lf 3391835) (lf 846758100785922068) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 878307490923020316) (lf 945849385739649066) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 864776896805077020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026200147) (lf 105015709630476) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315739) (lf 747672311108517896) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537246859) (lf 79171279847440) (lf 101167015690290) (lf 10537246859)) (node (lf 1466419) (lf 9298122875837170237480) (lf 1466419) (lf 1466419)) (node (lf 67626206978123) (lf 105014501277734) (lf 67626206978123) (lf 67626206978123)) (node (lf 3219847) (lf 1098953083654275080) (lf 3219847) (lf 3219847))) (node (node (lf 14161436819) (lf 9298113855443775946768) (lf 12348915804) (lf 14161436819)) (node (lf 1548349) (lf 1135039059707527222) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 12348883039) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 972886380558991372) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663781805736280084) (lf 1135012667535654936) (lf 118760544239686) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 1117010363385905238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121131123) (lf 122610043732050) (lf 8121131123) (lf 8121131123)) (node (lf 3178857) (lf 9002956945263654748180) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355835527) (lf 1116999921649516590) (lf 101167015542832) (lf 13355835527)) (node (lf 26940786663433) (lf 9150548916650155622428) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056162730178) (lf 76973062479884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141304224719037) (lf 891787497708060680) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956871) (lf 9297861653864642740240) (lf 1098976173398458418) (lf 9731956871)) (node (lf 169328817618964) (lf 7084387489496965791790) (lf 169328817618964) (lf 169328817618964)) (node (lf 68725718605853) (lf 909820589593149482) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457297) (lf 945830695518486536) (lf 3457297) (lf 3457297))) (node (node (lf 116558232961156) (lf 837755296490422296) (lf 891816087292264508) (lf 116558232961156)) (node (lf 139100906021021) (lf 1135039059975962682) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 122608163848252) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 765693305077186580) (lf 3260741) (lf 3260741))) (node (node (lf 270351) (lf 136347495694360) (lf 14496366684) (lf 270351)) (node (lf 12175328519692063694914) (lf 630578720997998600) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9298276040563618513108) (lf 134154915668084) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3408249) (lf 91266444820518) (lf 3408249) (lf 3408249)))) (node (node (node (lf 756683911430455428) (lf 105559559266368) (lf 103358656905264) (lf 756683911430455428)) (node (lf 11745452171) (lf 1080959579355201576) (lf 11745452171) (lf 11745452171)) (node (lf 12544308438262509879316) (lf 891794096455729172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105595) (lf 801715507442368520) (lf 2105595) (lf 2105595))) (node (node (lf 44533509398537) (lf 7822203192758487072784) (lf 108863999754308) (lf 44533509398537)) (node (lf 100617327796375) (lf 1080977171944161326) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695248) (lf 114355585286192) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490077) (lf 972858892767887372) (lf 3490077) (lf 3490077))) (node (node (lf 10330320810210796666888) (lf 963862685005709336) (lf 945864778902454340) (lf 10330320810210796666888)) (node (lf 11806492703664705601568) (lf 1080983770221985856) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 14966030404) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 972875385979420692) (lf 3490127) (lf 3490127))) (node (node (lf 1826971) (lf 9297915703657241051164) (lf 1826971) (lf 1826971)) (node (lf 1654924) (lf 846751503112175624) (lf 1654924) (lf 1654924)) (node (lf 16577880279) (lf 6124949611188743929864) (lf 16577880279) (lf 16577880279)) (node (lf 3506559) (lf 91265639677990) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 113262784528408) (lf 801734199140040746) (lf 1138823)) (node (lf 12953329809) (lf 9150404801462079504412) (lf 12953329809) (lf 12953329809)) (node (lf 6510223439) (lf 74774039224328) (lf 6510223439) (lf 6510223439)) (node (lf 1153058410315284664) (lf 972858892499451912) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624500363) (lf 138554572824700) (lf 118761349333040) (lf 13624500363)) (node (lf 855780147877691534) (lf 9150449844055423057960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 122607895887910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658034785) (lf 846751502910849032) (lf 8658034785) (lf 8658034785))) (node (node (lf 1812111379) (lf 7896071233846752313360) (lf 114361558171728) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 9150449851752004452406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 122607492759602) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 101164465750028) (lf 3178801) (lf 3178801))) (node (node (lf 14698373275) (lf 954865381221548056) (lf 134154915053636) (lf 14698373275)) (node (lf 1630279) (lf 1080981572540874836) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 936859779543466058) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 945837291111743508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 107212853477404) (lf 93465736675370) (lf 1122437)) (node (lf 127005338443943) (lf 7896134290838605381660) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438002440724053245970) (lf 76972189843468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846119099) (lf 765686706665242632) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537279629) (lf 6198808649475800924176) (lf 101167016017970) (lf 10537279629)) (node (lf 133603213631667) (lf 9298140890235679752232) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 105014501408806) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 891787499184635912) (lf 3293443) (lf 3293443))) (node (node (lf 1946329107) (lf 981863890047156240) (lf 134152767570028) (lf 1946329107)) (node (lf 4094124061) (lf 1080969476167958586) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 134152767570015) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 945832894541742092) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 1117005965339246616) (lf 1098987168515031110) (lf 86322065875085)) (node (lf 4765294601) (lf 131956025851994) (lf 4765294601) (lf 4765294601)) (node (lf 8389599349) (lf 122609640210514) (lf 8389599349) (lf 8389599349)) (node (lf 3178861) (lf 81370840530964) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7305658333200028598407) (lf 981891933365026870) (lf 97862709297200) (lf 7305658333200028598407)) (node (lf 1333122667058085896) (lf 9298140883638609985564) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8929206034056095482002) (lf 860280997248581652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754468946108) (lf 118756382998536) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 13892706443) (lf 7084306408210998558736) (lf 1098997068280528946) (lf 13892706443)) (node (lf 169332575797268) (lf 1080966176827719726) (lf 169332575797268) (lf 169332575797268)) (node (lf 68725718556701) (lf 105014769811498) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326229) (lf 118756383457288) (lf 3326229) (lf 3326229))) (node (node (lf 1677910035) (lf 963856087935844376) (lf 945859282015502396) (lf 1677910035)) (node (lf 16980091037) (lf 8043708263219759530048) (lf 16980091037) (lf 16980091037)) (node (lf 16846250187) (lf 108858027065412) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 101165002260500) (lf 3211591) (lf 3211591))) (node (node (lf 778267) (lf 1135043453861691416) (lf 134154915053672) (lf 778267)) (node (lf 99740291233317385788735498) (lf 860278797419986952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135041812513980628) (lf 7248535644) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3539321) (lf 101166210383910) (lf 3539321) (lf 3539321)))) (node (node (node (lf 92368641532038) (lf 1135014321366990912) (lf 1098981670956531760) (lf 92368641532038)) (node (lf 102816082649227) (lf 7822239234749645635624) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311307530389) (lf 945837291984273428) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105535) (lf 101164197117960) (lf 2105535) (lf 2105535))) (node (node (lf 82209907429036952849072136) (lf 9150368766067990708240) (lf 12348784708) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 1080980470479093806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450596896) (lf 14966030384) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490079) (lf 828753600296828940) (lf 3490079) (lf 3490079))) (node (node (lf 1261025489527685128) (lf 1116985074618007576) (lf 108858899480644) (lf 1261025489527685128)) (node (lf 141300197728441) (lf 1135012667535917120) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943823) (lf 7248314431) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 891813891221798932) (lf 3195219) (lf 3195219))) (node (node (lf 1564815) (lf 7600842270470639566876) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 891817738707189768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 630578719186059272) (lf 16577650871) (lf 16577650871)) (node (lf 878297594512916496) (lf 891803992664358950) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1597579) (lf 13087014936) (lf 118759605223466) (lf 1597579)) (node (lf 417827) (lf 837755299040804892) (lf 417827) (lf 417827)) (node (lf 1513262256791076880) (lf 860268902083624972) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8389615707) (lf 9002677715489687502856) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944059559941) (lf 783705503086870544) (lf 14496268336) (lf 15944059559941)) (node (lf 35737416622121) (lf 9150512894450206359592) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043093) (lf 105014501081126) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249050865) (lf 891787497708224520) (lf 17249050865) (lf 17249050865))) (node (node (lf 10134659219) (lf 9150449830861283524624) (lf 115461069701202) (lf 10134659219)) (node (lf 102816351084699) (lf 954863183003811894) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 12819300420) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 972880883000770572) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 1135009369000722456) (lf 7248609348) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 131955623198804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880275) (lf 111063493050442) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 81371108769812) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 1116985074618228776) (lf 945849386410852394) (lf 1105927)) (node (lf 100617059360903) (lf 9298086840443081441308) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 945832893937762316) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329366109) (lf 7305676339897124077576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1155205) (lf 7084252365015470014480) (lf 846774592655032370) (lf 1155205)) (node (lf 133053390700723) (lf 1117024660258488360) (lf 133053390700723) (lf 133053390700723)) (node (lf 1126021967331868826) (lf 1099000915765919782) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 909801898499457032) (lf 3178765) (lf 3178765))) (node (node (lf 5704458261) (lf 1116971880478933008) (lf 945859281344299068) (lf 5704458261)) (node (lf 8389140541) (lf 1080980471284400186) (lf 8389140541) (lf 8389140541)) (node (lf 7047258153) (lf 122610043551804) (lf 7047258153) (lf 7047258153)) (node (lf 3408193) (lf 76973062553612) (lf 3408193) (lf 3408193))) (node (node (lf 6936696433977169445004) (lf 1117009263874179096) (lf 118761215295568) (lf 6936696433977169445004)) (node (lf 7047094341) (lf 9298276025712291807322) (lf 7047094341) (lf 7047094341)) (node (lf 112434676557187077582389332) (lf 14496292956) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3309933) (lf 1098959680724336660) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2751537157) (lf 1135014320695902262) (lf 108863999754288) (lf 2751537157)) (node (lf 12416524425) (lf 1117024659453181980) (lf 12416524425) (lf 12416524425)) (node (lf 51132995624981) (lf 801722103908155412) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056887) (lf 1098953083654111240) (lf 1056887) (lf 1056887))) (node (node (lf 7600842263877932630150) (lf 8043537100045640073232) (lf 891816092660973628) (lf 7600842263877932630150)) (node (lf 11437512784544503578662) (lf 7822284274044454305838) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 122606955888682) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 1098953083654471688) (lf 3473689) (lf 3473689))) (node (node (lf 3691175955) (lf 1116978477548142616) (lf 118759873151036) (lf 3691175955)) (node (lf 516151) (lf 9298086860234290741312) (lf 516151) (lf 516151)) (node (lf 1639378441399517284) (lf 114355585286212) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 945837291111579668) (lf 3162443) (lf 3162443))) (node (node (lf 1319067) (lf 7084306414808068325404) (lf 1319067) (lf 1319067)) (node (lf 15772377291) (lf 765686709819359240) (lf 15772377291) (lf 15772377291)) (node (lf 8121147495) (lf 12818677864) (lf 8121147495) (lf 8121147495)) (node (lf 3391869) (lf 1098979475289178150) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1812045835) (lf 1135020368882270286) (lf 14496071728) (lf 1812045835)) (node (lf 1400973) (lf 9297978760649094119464) (lf 1400973) (lf 1400973)) (node (lf 118761551708308) (lf 122605479362580) (lf 118761551708308) (lf 118761551708308)) (node (lf 2056383) (lf 945857085945036808) (lf 2056383) (lf 2056383))) (node (node (lf 88520417976457) (lf 819734303461523472) (lf 909835988728627270) (lf 88520417976457)) (node (lf 136901614297257) (lf 1080981569990737966) (lf 136901614297257) (lf 136901614297257)) (node (lf 106994141370981130044981282) (lf 14966161456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 765688907030675468) (lf 3227943) (lf 3227943))) (node (node (lf 6107144219) (lf 927837185984806936) (lf 114355383959620) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 954876377143345230) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040714415) (lf 134153237332036) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 118759605043220) (lf 3342675) (lf 3342675))) (node (node (lf 2214830105) (lf 783712103512260636) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300559) (lf 936823495659749384) (lf 114912858300559) (lf 114912858300559)) (node (lf 1693423836756623476) (lf 630578721601978376) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 954870333050617872) (lf 118758396756006) (lf 954870333050617872) (lf 954870333050617872)))))) (node (node (node (node (node (lf 90119) (lf 1135014318145765392) (lf 101166478655530) (lf 90119)) (node (lf 4362346521) (lf 7084369465202851627036) (lf 4362346521) (lf 4362346521)) (node (lf 131405532684431) (lf 122610043125768) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554745) (lf 6567707497755597504520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9597722763) (lf 1117010368419266646) (lf 118760543928368) (lf 9597722763)) (node (lf 26941189349415) (lf 9150422822457658785832) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748167) (lf 122605479493652) (lf 119311441748167) (lf 119311441748167)) (node (lf 1958079) (lf 1098979473275912200) (lf 1958079) (lf 1958079))) (node (node (lf 7674566190327676371080) (lf 7822257235954015617040) (lf 108864000065606) (lf 7674566190327676371080)) (node (lf 136352328261800) (lf 1135002771931267118) (lf 136352328261800) (lf 136352328261800)) (node (lf 1925351) (lf 1004411580500721714) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 891789696731316236) (lf 3195179) (lf 3195179))) (node (node (lf 10537361547) (lf 1135002771930857496) (lf 115454895603780) (lf 10537361547)) (node (lf 581699) (lf 131955220545614) (lf 581699) (lf 581699)) (node (lf 140753663541456) (lf 108858027245638) (lf 140753663541456) (lf 140753663541456)) (node (lf 3473751) (lf 846758098370002964) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1409359877) (lf 138551552344088) (lf 846770195413827626) (lf 1409359877)) (node (lf 1368103) (lf 7822284264148849655836) (lf 1368103) (lf 1368103)) (node (lf 131955422773392) (lf 1004393985764278284) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980599019) (lf 747672309497905160) (lf 16980599019) (lf 16980599019))) (node (node (lf 1206980094371930116) (lf 954842291477086224) (lf 7248609328) (lf 1206980094371930116)) (node (lf 1369129474381430824) (lf 9298113868637915480104) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 909818390569893926) (lf 1794139) (lf 1794139)) (node (lf 1157563659344281792) (lf 74772965261320) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14161207443) (lf 9298086833846011674640) (lf 14497022060) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 1116992771199860790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 122608835559494) (lf 7047274567) (lf 7047274567)) (node (lf 3408183) (lf 118756651597836) (lf 3408183) (lf 3408183))) (node (node (lf 51131384569869) (lf 105559559241752) (lf 936857581124190278) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 9298276022413756923988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224480056519836713138) (lf 114355585384528) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228003) (lf 972892978165727252) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208302727) (lf 95663954616366) (lf 93465468436522) (lf 11208302727)) (node (lf 1035927981128999046) (lf 9298113862040845713436) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410953375891) (lf 105012756545548) (lf 120410953375891) (lf 120410953375891)) (node (lf 114852675792889672658419772) (lf 101164196954120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301739535) (lf 702640713149677584) (lf 97862709444658) (lf 5301739535)) (node (lf 7852236851) (lf 819750796135940142) (lf 7852236851) (lf 7852236851)) (node (lf 53332555816989) (lf 93464864260138) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326221) (lf 9002947931467330224136) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 756690501989793816) (lf 1098981670956597308) (lf 85771907383428)) (node (lf 139101174472891) (lf 1116994970223116346) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742795) (lf 105015977771068) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 747678908178284564) (lf 3178821) (lf 3178821))) (node (node (lf 846764701413179532) (lf 1117012562409111576) (lf 115455700992082) (lf 846764701413179532)) (node (lf 1477237857751449608) (lf 12818571332) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 139104933028053) (lf 14497079404) (lf 139104933028053) (lf 139104933028053)) (node (lf 3277173) (lf 91264028901414) (lf 3277173) (lf 3277173)))) (node (node (node (lf 79790579942186610048679940) (lf 954870336271843392) (lf 12348882992) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 7084333443002902364200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 105013293121556) (lf 51132995510293) (lf 51132995510293)) (node (lf 974959) (lf 7748434226463977652232) (lf 974959) (lf 974959))) (node (node (lf 44531361882121) (lf 6715398548333900709904) (lf 103366441893948) (lf 44531361882121)) (node (lf 135802102669491) (lf 9298023799943902789678) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 12818350128) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 828743704692031500) (lf 3391773) (lf 3391773))) (node (node (lf 14429642887) (lf 864783491727163416) (lf 103361341620284) (lf 14429642887)) (node (lf 1564847) (lf 9150548936441364922432) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 14496292932) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 1098959680723877908) (lf 3408207) (lf 3408207))) (node (node (lf 1269911) (lf 756690505747988508) (lf 1269911) (lf 1269911)) (node (lf 14027415693) (lf 101164197339144) (lf 14027415693) (lf 14027415693)) (node (lf 16712130791) (lf 134155384815720) (lf 16712130791) (lf 16712130791)) (node (lf 3408255) (lf 936839987327434790) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 107214597963800) (lf 93464662769706) (lf 1138821)) (node (lf 6510092321) (lf 8043600157037493141532) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 74773770788872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641107641) (lf 7305577260705321746440) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13624270987) (lf 136352529055840) (lf 111056849027120) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 7896071247040891846696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 801731999512805414) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067577) (lf 7674692286165279014920) (lf 8658067577) (lf 8658067577))) (node (node (lf 936836693155217544) (lf 9297996761853464100880) (lf 111063023190090) (lf 936836693155217544)) (node (lf 94902964506261946789871642) (lf 7896071254737473241142) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925315) (lf 122607492628530) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 101164465553420) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 131953609588760) (lf 14496268356) (lf 14698111123)) (node (lf 1663171) (lf 1135039061318139982) (lf 1663171) (lf 1663171)) (node (lf 7852679219) (lf 108858899685446) (lf 7852679219) (lf 7852679219)) (node (lf 3178845) (lf 9002857866071852417044) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630683653) (lf 963877533110681628) (lf 118758664863786) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080969474154692636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033483997203) (lf 122607895674892) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315707) (lf 747672311913824264) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155211) (lf 131951059206160) (lf 118759605289010) (lf 1155211)) (node (lf 3959873587) (lf 981877084186689576) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 122606687322150) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 7453376393276635529224) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 963849491537641488) (lf 134152767570012) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 9298276005921082507318) (lf 4362575931) (lf 4362575931)) (node (lf 16040911047) (lf 14966784104) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 891789699013197836) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663781805736280076) (lf 954876376337989656) (lf 108858631225414) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 1135024762163822678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389566579) (lf 115455097012306) (lf 8389566579) (lf 8389566579)) (node (lf 3211625) (lf 118757188665364) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 1135014320159031342) (lf 846774590507466800) (lf 11208417415)) (node (lf 57727649128487) (lf 981870487116922908) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043744303020015894674) (lf 122604942622732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754468946164) (lf 909801896485978120) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 11745239183) (lf 6420223621556246741008) (lf 891810589734125618) (lf 11745239183)) (node (lf 169332575797298) (lf 7822257252446690033710) (lf 169332575797298) (lf 169332575797298)) (node (lf 68725987057749) (lf 936842187357421610) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490065) (lf 945830695786921992) (lf 3490065) (lf 3490065))) (node (node (lf 954848892909928580) (lf 864776894657298456) (lf 909830484996472892) (lf 954848892909928580)) (node (lf 12953559197) (lf 9298276008120105762874) (lf 12953559197) (lf 12953559197)) (node (lf 109412288176133265261412394) (lf 1098983325056270396) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3293509) (lf 972870987932844052) (lf 3293509) (lf 3293509))) (node (node (lf 778273) (lf 138546787385368) (lf 14496399452) (lf 778273)) (node (lf 12175256455500754599946) (lf 860268901815189512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135043461982863588) (lf 134155385634932) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3424633) (lf 1098969576328527910) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79174032212100) (lf 107215269396544) (lf 118759872757808) (lf 79174032212100)) (node (lf 15772016811) (lf 9150368779262130241576) (lf 15772016811) (lf 15772016811)) (node (lf 12544308434414017740820) (lf 1004411578487455764) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105591) (lf 801715507710803976) (lf 2105591) (lf 2105591))) (node (node (lf 82209907356971112272592904) (lf 7895990169053459496976) (lf 114361557975108) (lf 82209907356971112272592904)) (node (lf 135801968418983) (lf 9150512897748741242926) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600452128) (lf 14497079344) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522845) (lf 666609716838957068) (lf 3522845) (lf 3522845))) (node (node (lf 10330320810210796666888) (lf 981877083783626776) (lf 118760543928388) (lf 10330320810210796666888)) (node (lf 96718788228421268288176160) (lf 9298140903429819285568) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175194343) (lf 12818645060) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 801722104512135188) (lf 3539279) (lf 3539279))) (node (node (lf 1237135) (lf 6715398554930970476572) (lf 1237135) (lf 1237135)) (node (lf 1704076) (lf 105012487815176) (lf 1704076) (lf 1704076)) (node (lf 16577880247) (lf 630578717843881992) (lf 16577880247) (lf 16577880247)) (node (lf 3539327) (lf 91266444984358) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 116561319460888) (lf 846777896424407082) (lf 1204359)) (node (lf 105563922071696) (lf 9297978754052024352796) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 1121531563521802424) (lf 666607517815701512) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7453250302387237781643) (lf 1135043458626453624) (lf 115454895603760) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 9298023796645367906344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 860290894061338662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658034753) (lf 846751503716155400) (lf 8658034753) (lf 8658034753))) (node (node (lf 3422724115) (lf 8043645186436697161744) (lf 114361558204496) (lf 3422724115)) (node (lf 103916399648939) (lf 9298023804341949300790) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1099000916571226162) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 101164465848332) (lf 3211569) (lf 3211569))) (node (node (lf 8043618171440365453450) (lf 102261024309272) (lf 6980075588) (lf 8043618171440365453450)) (node (lf 5839118407) (lf 981901273442500692) (lf 5839118407) (lf 5839118407)) (node (lf 16846332147) (lf 118760813355082) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 118757188468756) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 131954482839580) (lf 1098971775351947306) (lf 10000375941)) (node (lf 100616656707719) (lf 927827291588378652) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020455122562727954) (lf 891789698409218060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298289549712696230074) (lf 828755799051681800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537279629) (lf 6420169578360718196752) (lf 1098979476094484530) (lf 10537279629)) (node (lf 133602945163411) (lf 131952670408744) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855771) (lf 91266713640998) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 891787499989942280) (lf 3318163) (lf 3318163))) (node (node (lf 1946361877) (lf 1080983767000760336) (lf 891816085010546748) (lf 1946361877)) (node (lf 8389107771) (lf 9150449853951027707962) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 105015977476156) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 118756651794444) (lf 3522875) (lf 3522875))) (node (node (lf 103914386186389) (lf 1135020364117164056) (lf 118760812544074) (lf 103914386186389)) (node (lf 7047094343) (lf 1117012562409160794) (lf 7047094343) (lf 7047094343)) (node (lf 8121131109) (lf 115455969452114) (lf 8121131109) (lf 8121131109)) (node (lf 3195245) (lf 81371108966420) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1122313) (lf 107214598307894) (lf 97863514603568) (lf 1122313)) (node (lf 12416524455) (lf 131951865102364) (lf 12416524455) (lf 12416524455)) (node (lf 1744981) (lf 105013292957716) (lf 1744981) (lf 1744981)) (node (lf 139105000128700) (lf 74772965097480) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 11745222791) (lf 7600815242275805528080) (lf 97863514947634) (lf 11745222791)) (node (lf 1499191) (lf 9150422825756193669166) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 93465468461098) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3375385) (lf 118756383490056) (lf 3375385) (lf 3375385))) (node (node (lf 1677910023) (lf 981870486713761816) (lf 9002956967253887303740) (lf 1677910023)) (node (lf 1135012671898730652) (lf 927847082797678656) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250155) (lf 122608834625604) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 846758097833033748) (lf 3227975) (lf 3227975))) (node (node (lf 188431) (lf 6420223628153316507676) (lf 7248609372) (lf 188431)) (node (lf 14698537163) (lf 747672311309844488) (lf 14698537163) (lf 14698537163)) (node (lf 1135043461982748884) (lf 14966161500) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3187075) (lf 118759605190694) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92368641532036) (lf 113262784675918) (lf 108856349327408) (lf 92368641532036)) (node (lf 129205167022219) (lf 7896026211044618059816) (lf 129205167022219) (lf 129205167022219)) (node (lf 134704470319253) (lf 118760074805268) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056439) (lf 891813890416492552) (lf 2056439) (lf 2056439))) (node (node (lf 82209907429036952849055752) (lf 9297942718657935556624) (lf 12348883012) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 9150539919346505515054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 12818645040) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 747674508521160716) (lf 3522847) (lf 3522847))) (node (node (lf 1261025489527668744) (lf 1134999473395925016) (lf 1098987168514752580) (lf 1261025489527668744)) (node (lf 141300197695649) (lf 1117024661869101120) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943791) (lf 12818677828) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 909828289731313684) (lf 3227987) (lf 3227987))) (node (node (lf 1826959) (lf 7822203199355556839452) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 891787499385962504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039929) (lf 7305541231908302716936) (lf 2039929) (lf 2039929)) (node (lf 878301992559493136) (lf 945847188192903206) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1597587) (lf 16107724824) (lf 101166479015978) (lf 1597587)) (node (lf 1384581) (lf 1080966175619760156) (lf 1384581) (lf 1384581)) (node (lf 16174948559) (lf 666609717040283660) (lf 16174948559) (lf 16174948559)) (node (lf 8389615675) (lf 6272640657369000624136) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887580933094851559428) (lf 819734300642705424) (lf 14496366640) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 9298086847040151207976) (lf 26941189333009) (lf 26941189333009)) (node (lf 14564376788) (lf 91265841004582) (lf 14564376788) (lf 14564376788)) (node (lf 17249050817) (lf 909801896486141960) (lf 17249050817) (lf 17249050817))) (node (node (lf 10403094675) (lf 9298023783451228373008) (lf 115461069799506) (lf 10403094675)) (node (lf 138001260109995) (lf 1080980471015964726) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 12348809284) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 846753701934104588) (lf 3391797) (lf 3391797))) (node (node (lf 51129505521677) (lf 927847081589604376) (lf 134148204068932) (lf 51129505521677)) (node (lf 127008023109831) (lf 1117009263874277460) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 111057654505546) (lf 16577880243) (lf 16577880243)) (node (lf 3490145) (lf 1098959680724041748) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617319431) (lf 1116999921246863400) (lf 945849387216158762) (lf 2617319431)) (node (lf 127005875364007) (lf 8043735265026314502172) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 118760074739724) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329366077) (lf 972870987127537672) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286285) (lf 7600761199080276983824) (lf 846774593460338738) (lf 1286285)) (node (lf 133053122240658) (lf 1135039058768003112) (lf 133053122240658) (lf 133053122240658)) (node (lf 1126021967331803290) (lf 105014769352746) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 9002920909869565952008) (lf 3195149) (lf 3195149))) (node (node (lf 5704491029) (lf 1134986279256850448) (lf 118759872823356) (lf 5704491029)) (node (lf 68723839311901) (lf 9298113878533520130106) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121032745) (lf 105015977672764) (lf 8121032745) (lf 8121032745)) (node (lf 3440961) (lf 1098955282677825548) (lf 3440961) (lf 3440961))) (node (node (lf 720662262378037388) (lf 1135023662652096536) (lf 114356189364304) (lf 720662262378037388)) (node (lf 5436383241) (lf 136355548954720) (lf 5436383241) (lf 5436383241)) (node (lf 139104933028083) (lf 14967046236) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342701) (lf 765703203097755686) (lf 3342701) (lf 3342701)))) (node (node (node (lf 22541666230281) (lf 878307492936286266) (lf 114361557975088) (lf 22541666230281)) (node (lf 101166412513416) (lf 1135039057962696732) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158341) (lf 105015709696020) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056879) (lf 828760197098258440) (lf 1056879) (lf 1056879))) (node (node (lf 1187857) (lf 756683908678221840) (lf 909830491170488380) (lf 1187857)) (node (lf 11437512784544503578646) (lf 7896071250339426730030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794719) (lf 105015306240048) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 74774039298056) (lf 3490073) (lf 3490073))) (node (node (lf 5838921751) (lf 1134992876326060056) (lf 1098997068951617596) (lf 5838921751)) (node (lf 516143) (lf 1080980471687053376) (lf 516143) (lf 516143)) (node (lf 200118431989860) (lf 122609505796164) (lf 200118431989860) (lf 200118431989860)) (node (lf 3195211) (lf 118757188304916) (lf 3195211) (lf 3195211))) (node (node (lf 1319063) (lf 7600815248872875294748) (lf 1319063) (lf 1319063)) (node (lf 14698504331) (lf 105012487651336) (lf 14698504331) (lf 14698504331)) (node (lf 8121147479) (lf 7248609375) (lf 8121147479) (lf 8121147479)) (node (lf 3416479) (lf 846767993974652966) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2885787659) (lf 116561319559252) (lf 6174572592) (lf 2885787659)) (node (lf 12684976269) (lf 7084387486198430908456) (lf 12684976269) (lf 12684976269)) (node (lf 134154714497172) (lf 105013293416468) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023663) (lf 118759604944904) (lf 2023663) (lf 2023663))) (node (node (lf 114908697043081) (lf 1080963975791165456) (lf 936857586492899398) (lf 114908697043081)) (node (lf 136902151184553) (lf 981880382721572910) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892581) (lf 134153237332016) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 765688908641288204) (lf 3309863) (lf 3309863))) (node (node (lf 3959644179) (lf 954858784151683096) (lf 114356189265988) (lf 3959644179)) (node (lf 1153027620231151776) (lf 1080980472626577486) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8855513644349823500462) (lf 134148203995204) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391829) (lf 101165002620948) (lf 3391829) (lf 3391829))) (node (node (lf 2214830097) (lf 1080959578549895196) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967751) (lf 1004417075240370184) (lf 131405666967751) (lf 131405666967751)) (node (lf 1693419988264583272) (lf 9002641686692668473352) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 963877532305375248) (lf 1098997067475222566) (lf 963877532305375248) (lf 963877532305375248)))))) (node (node (node (node (node (lf 155659) (lf 107212852920344) (lf 846770192460939306) (lf 155659)) (node (lf 6509830169) (lf 7600878299267658596380) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297862) (lf 74773166784520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775325369) (lf 828743704423596040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403029131) (lf 119859854442586) (lf 108857825738800) (lf 10403029131)) (node (lf 61026184060971) (lf 9297996775047603634216) (lf 61026184060971) (lf 61026184060971)) (node (lf 135804250415315) (lf 860280998456541222) (lf 135804250415315) (lf 135804250415315)) (node (lf 1827007) (lf 846751501300236296) (lf 1827007) (lf 1827007))) (node (node (lf 936828446616682632) (lf 837748701971038224) (lf 1098987173078532166) (lf 936828446616682632)) (node (lf 1531963) (lf 1117024660661141550) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 118760075051058) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 118756651433996) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 864791188308672536) (lf 115455700910148) (lf 12550643867)) (node (lf 614467) (lf 1117005965339394126) (lf 614467) (lf 614467)) (node (lf 17181843664) (lf 122608834805830) (lf 17181843664) (lf 17181843664)) (node (lf 3490135) (lf 7305757411287486660628) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 878297595318222876) (lf 891806189405896746) (lf 4630585349)) (node (lf 30239724216359) (lf 7896071240443822080028) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1004396184787566604) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 7748380183268449107976) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321394720907) (lf 963849490866044944) (lf 134148204068912) (lf 86321394720907)) (node (lf 1369121227842846736) (lf 963862685677174824) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51133398278219) (lf 936839988334166054) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 74773770567688) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 954842292282884112) (lf 134154915610740) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 1135007169977778230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 14497079480) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 76972793823244) (lf 3424567) (lf 3424567))) (node (node (lf 85835946946058649289785356) (lf 131954280759320) (lf 118760544108614) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 981902372954128470) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 114356189388880) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 945837291782946836) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355786375) (lf 107214061436974) (lf 93465736970282) (lf 13355786375)) (node (lf 1035927981531652230) (lf 8043744272225569259548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605092909203) (lf 76972794044428) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672658288700) (lf 846751500763267080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301985295) (lf 1080949682139791376) (lf 97863514751026) (lf 5301985295)) (node (lf 7852154901) (lf 1080963977804431406) (lf 7852154901) (lf 7852154901)) (node (lf 68725718605909) (lf 122606955561002) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375377) (lf 972892977360420872) (lf 3375377) (lf 3375377))) (node (node (lf 954848892909928580) (lf 783712100156669976) (lf 972886383780216892) (lf 954848892909928580)) (node (lf 12685107357) (lf 1135009369001033786) (lf 12685107357) (lf 12685107357)) (node (lf 7315742763) (lf 122608163815484) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 747678908983590932) (lf 3195205) (lf 3195205))) (node (node (lf 270363) (lf 1135026961187029016) (lf 1098993765584699474) (lf 270363)) (node (lf 1663051) (lf 12818645087) (lf 1663051) (lf 1663051)) (node (lf 136905641205973) (lf 14496399455) (lf 136905641205973) (lf 136905641205973)) (node (lf 3252619) (lf 945847186716229670) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92918464454791) (lf 963877535526600768) (lf 12348915760) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 7822203205952626606120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 81370236354580) (lf 64327672045589) (lf 64327672045589)) (node (lf 974943) (lf 972875385174114312) (lf 974943) (lf 974943))) (node (node (lf 26940249612301) (lf 6862972500923845558288) (lf 103366441926716) (lf 26940249612301)) (node (lf 101717107859607) (lf 7822347324439237607470) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 6375899184) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 666609715228344332) (lf 3440925) (lf 3440925))) (node (node (lf 14429905047) (lf 927833887449874456) (lf 1098981670956892220) (lf 14429905047)) (node (lf 1581121) (lf 9298122889031309770816) (lf 1581121) (lf 1581121)) (node (lf 7449960495) (lf 14967046212) (lf 7449960495) (lf 7449960495)) (node (lf 3440975) (lf 828760197903564820) (lf 3440975) (lf 3440975))) (node (node (lf 1269903) (lf 1080956280014962716) (lf 1269903) (lf 1269903)) (node (lf 1704138) (lf 122607895642120) (lf 1704138) (lf 1704138)) (node (lf 16712130775) (lf 134155384815724) (lf 16712130775) (lf 16712130775)) (node (lf 3441023) (lf 945847186716393510) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 107214866432024) (lf 93465468076074) (lf 1204357)) (node (lf 10805813393) (lf 819740900531290140) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 122604674154504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956054201) (lf 7674512142180183867400) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476885643) (lf 138551552344160) (lf 111057654333488) (lf 11476885643)) (node (lf 96218744414351) (lf 864783493874843688) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 1004400584578973734) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067553) (lf 7748479262460251439112) (lf 8658067553) (lf 8658067553))) (node (node (lf 1204243) (lf 7600923328666862616592) (lf 111063023288394) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 864791190456238134) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990851) (lf 105015306682418) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 891813890684928012) (lf 3506479) (lf 3506479))) (node (node (lf 12550627467) (lf 1135007169977434136) (lf 14496366660) (lf 12550627467)) (node (lf 1728707) (lf 9298276019115222040654) (lf 1728707) (lf 1728707)) (node (lf 7986896947) (lf 122608834936902) (lf 7986896947) (lf 7986896947)) (node (lf 3244381) (lf 891794094777991188) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9463472261) (lf 85768349704220) (lf 93464662933546) (lf 9463472261)) (node (lf 100617059377319) (lf 9150449837458353291292) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222141603906) (lf 1004406080392364044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250203) (lf 747672312182259720) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321394720901) (lf 1116971880478343184) (lf 101167015886898) (lf 86321394720901)) (node (lf 63225878437907) (lf 1080983768611373096) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 105014501376038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 7674737322161552801800) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 1080981567977472016) (lf 12348915816) (lf 1220629)) (node (lf 35738222026781) (lf 7822284280641524072506) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 12819300460) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 891789699281633292) (lf 3391803) (lf 3391803))) (node (node (lf 85837127663780156267462668) (lf 113256140750872) (lf 108858899660870) (lf 85837127663780156267462668)) (node (lf 5436399685) (lf 1135039061855010902) (lf 5436399685) (lf 5436399685)) (node (lf 68727597867109) (lf 122609640112210) (lf 68727597867109) (lf 68727597867109)) (node (lf 3260777) (lf 118757188763668) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13355901063) (lf 878307492667850806) (lf 97861098684464) (lf 13355901063)) (node (lf 57727112241161) (lf 1080983767806066716) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 1099000914021089292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153060609606975676) (lf 936823494652854280) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13892722831) (lf 6715371526736136437776) (lf 945853785262669874) (lf 13892722831)) (node (lf 1387172460931465236) (lf 8043618181331607306286) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 53332555767837) (lf 118760074985514) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522833) (lf 9002956938666584981512) (lf 3522833) (lf 3522833))) (node (node (lf 116558702747780) (lf 927827290380009496) (lf 909830485801779260) (lf 116558702747780)) (node (lf 16980123837) (lf 7822347334334842257472) (lf 16980123837) (lf 16980123837)) (node (lf 16040943819) (lf 1099000917242314812) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 765693306687799316) (lf 3342661) (lf 3342661))) (node (node (lf 221207) (lf 136355548954648) (lf 134154915053660) (lf 221207)) (node (lf 12175328513094792527882) (lf 666607518017028104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135043461982863572) (lf 6980100188) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3449251) (lf 828760199111524390) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756683911430455428) (lf 131954483134528) (lf 103360267518000) (lf 756683911430455428)) (node (lf 12550758539) (lf 9297942731852075089960) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262509764628) (lf 909808494965243924) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105583) (lf 9002812823478508863496) (lf 2105583) (lf 2105583))) (node (node (lf 82209907429028706310520840) (lf 783705506442493968) (lf 115461069619268) (lf 82209907429028706310520840)) (node (lf 9076653869361651925158) (lf 7896161322331974303790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 12818546736) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 666609717644263436) (lf 3359007) (lf 3359007))) (node (node (lf 1261025489527685140) (lf 92365419511832) (lf 108857825738820) (lf 1261025489527685140)) (node (lf 11806492703664705503264) (lf 131954281021504) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16175194319) (lf 6980100164) (lf 16175194319) (lf 16175194319)) (node (lf 3211601) (lf 846777894948012052) (lf 3211601) (lf 3211601))) (node (node (lf 1564823) (lf 6862972507520915324956) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 74773166587912) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 828739306377019400) (lf 16577781975) (lf 16577781975)) (node (lf 107212047581200) (lf 91266713419814) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1597575) (lf 117660831105048) (lf 101166478819370) (lf 1597575)) (node (lf 319523) (lf 7084387479601361141788) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 1098953083654496264) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153058410315055288) (lf 666607518621007880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1155085) (lf 702640708586242064) (lf 115455700910128) (lf 1155085)) (node (lf 1071961176664260750) (lf 927833888658145320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 846767995786592294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8657838145) (lf 846751503984590856) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570207763) (lf 864770299735310352) (lf 1098992670636671056) (lf 5570207763)) (node (lf 103916399648923) (lf 927841585239539766) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 105015978426428) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 101164465881100) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 131953878056984) (lf 7248511044) (lf 1286173)) (node (lf 6912860231) (lf 1080983771564163156) (lf 6912860231) (lf 6912860231)) (node (lf 16443662547) (lf 118760812568650) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 81370035027988) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155205) (lf 1116999920441557020) (lf 891806191687614506) (lf 1155205)) (node (lf 127005875314855) (lf 1080977170736201756) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222074355730) (lf 909804096918732812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 6936741458422261956616) (lf 2072701) (lf 2072701))) (node (node (lf 1187981) (lf 6715317483540607893520) (lf 846774591044419634) (lf 1187981)) (node (lf 133603213598867) (lf 1116985074618466344) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126021967331868874) (lf 122606687453222) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 891787500258377736) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 9298140877041540218896) (lf 909830483788464188) (lf 46731190542357)) (node (lf 68723570860061) (lf 9298023806540972556346) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 103360468910140) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 118756651892748) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 116554675683352) (lf 118760812642378) (lf 88521223348365)) (node (lf 5436399625) (lf 1135026961187078234) (lf 5436399625) (lf 5436399625)) (node (lf 8121131093) (lf 1099000918718709842) (lf 8121131093) (lf 8121131093)) (node (lf 3244397) (lf 1098959680724238356) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13745036271623) (lf 131954483052598) (lf 103366441533488) (lf 13745036271623)) (node (lf 11342766217) (lf 1116978477548699676) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 81370236190740) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754468896956) (lf 74773770403848) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 13892706439) (lf 7822176171160722800656) (lf 1098976173398753330) (lf 13892706439)) (node (lf 65424633258023) (lf 9297996778346138517550) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492372788973043740) (lf 122606955855914) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3408153) (lf 1098997065461956616) (lf 3408153) (lf 3408153))) (node (node (lf 3691192343) (lf 85768349646872) (lf 118759873019964) (lf 3691192343)) (node (lf 532543) (lf 1080977173152120896) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 111063492804676) (lf 15772246187) (lf 15772246187)) (node (lf 3424585) (lf 81368424251412) (lf 3424585) (lf 3424585))) (node (node (lf 778263) (lf 6715371533333206204444) (lf 134148204068956) (lf 778263)) (node (lf 15772278987) (lf 1004393985495842824) (lf 15772278987) (lf 15772278987)) (node (lf 2023543) (lf 134153237332060) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 101166210580518) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 131955221356622) (lf 114354578554928) (lf 1138699)) (node (lf 1053944579064422538) (lf 819747497601056808) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704738771093) (lf 118757188689940) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056431) (lf 909828288926007304) (lf 2056431) (lf 2056431))) (node (node (lf 114908697059469) (lf 7084369458605781860368) (lf 12348915780) (lf 114908697059469)) (node (lf 106115288719529) (lf 9298113871936450363438) (lf 106115288719529) (lf 106115288719529)) (node (lf 876647) (lf 6980100144) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 747674510131773452) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 837765192095219736) (lf 111057922768964) (lf 1269787)) (node (lf 869299194305118368) (lf 1135039060378615872) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911055) (lf 7248535620) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 936849887495585812) (lf 3277139) (lf 3277139))) (node (node (lf 8191210140627507527822) (lf 7895990175650529263644) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858300615) (lf 1004411577682149384) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440393833) (lf 972854494452875272) (lf 66528440393833) (lf 66528440393833)) (node (lf 878307490117713936) (lf 118758396624934) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 873778601320824964) (lf 136352529055768) (lf 101166479114282) (lf 873778601320824964)) (node (lf 1876137) (lf 9150422815860589019164) (lf 1876137) (lf 1876137)) (node (lf 14027448465) (lf 1004384090159480844) (lf 14027448465) (lf 14027448465)) (node (lf 8255332411) (lf 747672308155727880) (lf 8255332411) (lf 8255332411))) (node (node (lf 1206973497100812292) (lf 837748699420622864) (lf 134154915053616) (lf 1206973497100812292)) (node (lf 35737416622097) (lf 954855486422417448) (lf 35737416622097) (lf 35737416622097)) (node (lf 136354006221012) (lf 122606687125542) (lf 136354006221012) (lf 136354006221012)) (node (lf 17249018097) (lf 936823494653018120) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013707411) (lf 927820694518611984) (lf 1098993770148298834) (lf 12013707411)) (node (lf 138001260109979) (lf 963870382258569270) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 14966784068) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 846753702739410956) (lf 3424565) (lf 3424565))) (node (node (lf 33537050976269) (lf 954868679756480536) (lf 134148204101700) (lf 33537050976269)) (node (lf 118211393151111) (lf 1135023662652194900) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315731) (lf 111057922941002) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 891794096254402580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 878301994572759086) (lf 9002956957358282653738) (lf 4765048839)) (node (lf 819750800968704134) (lf 954848889352650780) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605361361107) (lf 118756651819020) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329235005) (lf 765686710423339016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1171471) (lf 7822122127965194256400) (lf 891810587452407858) (lf 1171471)) (node (lf 133053390676114) (lf 9298275998224501112872) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956382669815962) (lf 105015709876266) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 972891877848776712) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 1117024658647875600) (lf 103360267583548) (lf 83418980732527781374738436)) (node (lf 8389107741) (lf 963872581281824826) (lf 8389107741) (lf 8389107741)) (node (lf 13282196222757368004648) (lf 103360469106748) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506497) (lf 747678905225494548) (lf 3506497) (lf 3506497))) (node (node (lf 846764701413228692) (lf 117654187327512) (lf 1098992666073170000) (lf 846764701413228692)) (node (lf 7046995977) (lf 138554572243040) (lf 7046995977) (lf 7046995977)) (node (lf 136905641320661) (lf 14497079400) (lf 136905641320661) (lf 136905641320661)) (node (lf 3285391) (lf 801731996492890150) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677860873) (lf 107214866743354) (lf 115461069619248) (lf 1677860873)) (node (lf 1400875) (lf 9298275991627431346204) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 860290892853379092) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056863) (lf 6936777487219280986120) (lf 1056863) (lf 1056863))) (node (node (lf 26939175854093) (lf 1080956279209656336) (lf 945859288189517884) (lf 26939175854093)) (node (lf 11437512784544503480342) (lf 864786792409727022) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778331) (lf 12819300400) (lf 778331) (lf 778331)) (node (lf 3522841) (lf 1098953083654569992) (lf 3522841) (lf 3522841))) (node (node (lf 12282159251) (lf 783718697226534936) (lf 103361073086524) (lf 12282159251)) (node (lf 1581247) (lf 9298113881832055013440) (lf 1581247) (lf 1581247)) (node (lf 200119438647402) (lf 115461539381316) (lf 200119438647402) (lf 200119438647402)) (node (lf 3244363) (lf 81370034864148) (lf 3244363) (lf 3244363))) (node (node (lf 1319055) (lf 7822176177757792567324) (lf 1319055) (lf 1319055)) (node (lf 15772246155) (lf 74773166424072) (lf 15772246155) (lf 15772246155)) (node (lf 8121147447) (lf 14966161512) (lf 8121147447) (lf 8121147447)) (node (lf 3539325) (lf 846767995585265702) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5033271307) (lf 981902379597906006) (lf 6979878960) (lf 5033271307)) (node (lf 1548429) (lf 7822257249148155150376) (lf 1548429) (lf 1548429)) (node (lf 134154915848340) (lf 81370840555540) (lf 134154915848340) (lf 134154915848340)) (node (lf 2023647) (lf 101164197314568) (lf 2023647) (lf 2023647))) (node (node (lf 114909770817677) (lf 9150404794865009737744) (lf 118760544862278) (lf 114909770817677)) (node (lf 105565532897448) (lf 1080983769014026286) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925349) (lf 105015709941810) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 765688909446594572) (lf 3326247) (lf 3326247))) (node (node (lf 6107389979) (lf 95663954444312) (lf 114356457701444) (lf 6107389979)) (node (lf 1153027620231119008) (lf 9298113889528636407886) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140753663541456) (lf 134155384815684) (lf 140753663541456) (lf 140753663541456)) (node (lf 3424597) (lf 101165002719252) (lf 3424597) (lf 3424597))) (node (node (lf 4362346525) (lf 9150368772665060474908) (lf 4362346525) (lf 4362346525)) (node (lf 114912858267791) (lf 945830694914506760) (lf 114912858267791) (lf 114912858267791)) (node (lf 1693423836756623464) (lf 6124985639985762959368) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 107212048171024) (lf 91266445180966) (lf 107212048171024) (lf 107212048171024)))))))
set_option maxRecDepth 524288 in
private def p33884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e627284b8897b139425e52f987164be2987c52125014a3e108928ea457139c915510b86c6442a968c03125a20512986c16f26171e6436cc7cf0db10a5e11f82450a5e0a5a035c29301aa033403553098a0e1732380c7cf0e011e1e3cf87868e4f1f3c39353078ae21602982c26906414c0e0c381baa60308fc12092ff801613f411152fd84220df297dc5330c254be6028853507594bde06a80d1003d4bd626e869709dd47960c791e4a307460c230845d1f29460e7d284692305113e1c7844ea5e70d94066814ea5e307fc19792ef82f206aa8c2c46123094bb62348461230d4bae34984cf25c20804974c7a103561bb63a186eca5cf18a419144f389ba13ca972c56d0ad61442971c7990f9b1f3c3e652e189ba080426784eea5bf3a546fd819f1c2d4b7696e92df034606946f452df9c2a067c6fc52dd9c1237c40d08e92a38f3edc8cc845f238d4b6e33686750c99113e2d1844ea5b3061405581baa2ab1a6c3274f8d9f1a455422f9144889f04ac22752d7871a155c288432586c20c923d4c033008a01aa385c54700fa13ec13287a90e6e1c2a96ac12108a14b4e96692cea5a3005403552cf808a0912966c5330a5e1a22965c38f0242113a964c6290649496634d92588b1f0e3c227452985e6058c03842d78a52163c16b84fb04561adc3d4432786c20c9a963c3610c520c9a962c18703814b0e34685b30c8d0a661b28298a5830d7c1088376a5674acc95d52bf852a4af62bc85750a214aee10c807d04cd4ae695c918f077245b295cc3bf076646a295bc25505e2091a95ac3e307f20fb2959c7ad0d754ac601c8144a55f19d43358616a55b09441258ef8a55738bc72c824d1db94aa67e2824f20fd4a9e1b085950b320ca2907c3870a96483c95052a580564a72951c3610b2a166419152a18432020c133529f8b9e165c23d529d8a3a0e4294dc51d0a8e0e0c10c807d0056099c38183908e9b1e4c3a652998a42173294bc74f0da71cdc3694ec99d923b6c22e8ea4a52b14142838634a3ef14d48fb5293827a06aa948c69d0ca54a3e1a8928d8d3a0df2945c69106d54a26109837ca50f3c0c13f906a8eef146c3bb5285a4de1a643445283871613a427383ac821b020c1324107821a077c08352818072088a93fc0cf020949f6095845285bb0d6c16e525b86ae496a93dc38b009603641d65279803e47f415a82f0a4ef139c8ff801f030607da386c7e30e1949d626e84f1035249ce3cb92718fba1b92937c6250c461442085c213019a042a936c54f0af90dfe1af86a105f20dfa935c35f06fd49a6109810c881713a406c840aa4cf18ac21f84baa4cb0d4c32a5263819a041a930c73f0f3b1e7c3ce525f8d42188c2de925d869e193a92dc20d06dd1886310817f062149662b58688a4af13941b086330d114956111803908fd494e2d1812b0579494606681c58426040a0e1c1c303b6071291cc4fb24721582354d1230d52492c73e46198c521a2230ac6190cda1852927c69b0c9949363c087e30da9492e1df90f08d5f18ec2b046a98d521aba924c4fb24731ecc3ea87a2a233037403647b78a8a1572357d2390a42449c2818033003e43c4892851322323c4413f827b21c2406c31e85470ab61edc3578749070648bc7bd82c5023e42b288cc02b22321d2435787b709ea157431e8547248f438413c901aa2330e0c91783911ef611740909118a48b151c2ae52438c7a13d2920c03300d948fe2b0923d8e9248ee3e387b6a473011c87f9235876243c2918c197028d1c0e91a87028d531aa4878510b8be6059c178475b862a0afa354c6a92472442a354d123246248ec3a286a90eb60e0c27e80770036004c1d890ff07520fbc1e78545224948c601580271e2239f49189110a47748ec2909126a4770e0c289839108c6448291cd23921fe0ec4891523989fa006c00983a907ee444688883bb224548de3ad92358faa1d12919c013001a01b2918c013001a03f4036522f8a3e00b42348390a45b168431982bea45717cc0b38494a45308040ec84ef0dde1f8c3ca52278eb61f5435d522583420292911c1590bba48860b985ff243f1b743cf87d0a43b11dc03a521b883a48662b78584829f15c414c41498c4e12ea03ac14f001e0522039c075001601ca2b1c2e70abf013412244f58ac613d42af4587a42a05122c1c5830cde161a90bc5450ac1485608e811b03ed102e2bd840aa4270d9414b465789d215ec20746558caa19ac32b46ff89d2102a35bc6b70dfd1d863b08702a4231f543ad47518d521d423d6c7d50e05000e00180010a8e09923bbc63d0ac11ac635887768d571aac3d647538d561d4a907c3cf241b1ad4384520b8ac248263ad87618faa1eca37cc7d70df10a4e1b282928d6b1ad43b052078df21f5c38246f78faa1bda383c7c70e0d481609084730299480e3cd86cb8f821b2a900c20f015e06f28ffc16102ca007a8fec16302be007a1bec35f06f947ee3138189097547e6061829f01e547de0288244a3eb0d0c108837c86db0d5c1b651f3823e0af22eac06700d2007a2e7c5d50a02173a8f8d0f108ae44628f7c11f23db166415e51eb83ba07940e051e983be079c0e04eb187620efc75851e785c20c028f2c6730cd609bc19351e38ce619ac0c38324a3c321bc424829f1001477e024804d03ed4776338866b032612ea8edc20d06d5) (ReplayFast.packedGroup 6 0x1c7c16953e184860bca372c4d10dc94f7e1359212a7bb0d6439686b30622054415582f0a6d7079c25e46b587ea0fcc29286b507a147760c9936b23b94f6e29a8051075505f60be8310a7830d049e053d984d24c6e06c931aa7af027c9eac6c50e9d4f4e05a927ea7a318c41388326a7330d849cc53cf806249e400f53cd8822160a99cc62726714e9e1008137274e4b82992c20d26494f2e08f814aa79313fc28585d0a77b09bc9de41a9826e06a29e3c78b0f2d4f16375873ea787031407847938ade1e4a9e0d37504d20df40ed81df26e14efe0ef837ca77b0ac400f53bb8d464a229dcc183030a17529dbc269258d49de0579276a6df05e49b753b58306061400f536f866e4dba9d9c15702e54ec6109928ca75f06240e053ad8cca120a9d5d35901e54ea627993a7a61605d29d2c66d0cea194a9d1c56127431b143de539f8d3616029cec5eb0d114e6e2b483f2a73318b419293978b3a1a229cac69b260d4e4e10893918d460df29c7c56905154e3610892c4a7174d441b75389a62a0faa35ac6b50de14e1e01580a2a70b011c03645558aaa09da9c1c631064d4e062c985d0a6ff09a43ef81e7258d4df692984bea6f715ec3ef537989a21a3c27853778d464c1a9bac2690cd619bc19381e70fbd4dce3148652a6e31f7c33b8326a6df1874189536d897e4dae9298324a6d3096c08353678f8a1cea3acc7590f354d963c18482a6c7017c07953618c4e4d7e0c49338a6bb082c02f935b89e64c2c0b940b98172050c0de53598db21b229abd20309e50db69a8836ca6ab0dac98f8172a6a747f417953518e7e4d3e3ce84f2a69b031c1fa534b8c6612fa9a4c4230b054d1e05880a9003d4d161ca85e102ba120a9a1c62d03160adc1945341819a1f7e13492128ddb1bb43ef533f808a090a99ec3d509714cee0c484bca6730f5425e533787aa4cd60c9863309794cce05b8108a6630334909436d8d2e0db2997c03304454cb61e383eaa6571724326532983423d82993d27303594c9634b836d264749842785321816e0fb298fc6dd0e7d10a60bd861b085212ba98ec0cd04d215c4909531b8af6484a374c6cb0dd14c660198070a62f1ac43a553058c3612ba95fc7c50f2d4ade05a81bca56b1d34378529da0ce401482c929b1e014a2e37a8794a4f3010402181f6a4eb0024378525983b21e92914c56f0819489606280f2a41f1a3c2689310a3f315c414a51db8256168c15f47ed9cb2147472447eb812e041a385c2190e151fa61c692b48fcf4adc12147e586c649e23f1c4dd245114a61b1852885af085c16b47e186ca4afa3eec20124e91f6e8c1919289df1a4c27747d780524892357c51b0d5d1f561b093048f9f189492c47c78106483a3e0c35725151e7e1c1929c821b152c08647938d4616121b7c35706dd0a2e1ae828a84c7086413142678432099a132c21904c90f4e1c383d28ed708248fc44f189ba13c216fc35b05bd08ae10b822a8453085c114422d842e08b21e7c387079d0b6e1ad82da85b30d6c16c430f86b20c3a146c35d05191d0e1ab91da86d70d5c1b5436986ae0da21c8c383072110ce1c4843287370e141cd442f871210ba21bc389086d10c61c484308963137c25843f389c60fca377c7430ddd1d063a187408e6b1d0c39a472b8e861caa388c7430e211b7e3a186de8d9f1d0c36741d98f3e0762375c79f0dd51cde3cf876a8d9b1e7c36646dd8f3e1b7238cc7370e311b1639b86c48d731cdc35c40098f260022361c7930d851de63c987788ed31f043b447598f821d623bfc7cf0efd1c7e3e7871e8f071f3c3c147578f9e1d5a2a6c7dd0a991f163ee87da8f171f743c5477d8fba1df2397c7dd0e5d1c763ee871c8deb1f8c37a46b38fc61aca3c4c7e30f111e063f187808ec71f8c3b1472d8fc61cb2391c7e30e451efe3df87c48f231efc3c841818f8e06023c7c7c70f1d1d7e3e3875e8e2f1f1c38b46bf8f8e1afa3b7c7d70edd1c563eb87148de71f5437946a78faa1a9a3b8c7d50ee119a63f486688f631fb433447a78fca19a23d2c7eb0cd11e8e3f386688deb1f84334454d8f62153227dc7a509f51bce3d184fa8de31e9c27d41d98de60762377c6f503b11b8637881d88d671bbc0ec41818dc20602004c6b300111ab635680088d4f1a9c00446e58402137427887970fba1b940bc81ab0fb6187432387950fc61cb41638310a62b0f8c989c3f707d90c361ac830c86230d64188431386b20c4a257c4df095d120e270848287eb138c1fa43cd870e0f321e8c38707a10f2e1c383ca886b0e2421a531189ba13ba275c4dd09d513b626e84eca5eb083497a52e786c24b9a0a4c4e502911ea612b87a8a5930d8496452d5871e4b5292dc69724b54a862a592a0a4fb168c93e522f870648ba310c3590c41499e2729266829f0d940a7429586ca0a52207c4e9081d12de27284b687c70e341f1440989d21022203c4e9080d1036274840c85df0d8c17742f386c60bca17ac36305e9112e1c7844a86530d84194432386c20c8a190c3610641114e1c78452889b0e3c22643ab87160eaa24cc4e70931125e2738496892b139c24a42f186c60bc28fac36123e90eb61c583ac87530e2c1d443a587160e921d3c38b074d11461c784508923139c248449389ce124a1bcc35f06f10dee1af837a86ef0d7c1bb44bf89ca12fa25dc4e50975)) (q (ReplayFast.packedGroup 6 0x1fc04f54fd8946179c24e43cf80fe15141e754fb85c20912a7cc6290c9d53de293942ea9eb0b8415e54f38be65162a78c26f031e0c82a77c229054e1c5e38b86faa9db4c5c1c854eb8d2e13c2a74c28519d9539e34a836b29cb317c2fd54e38232164421a54dd8a8e1582a62c60d0ba134c630685ce98bf1d043e94b4196822d1c2628a2098ab1efc3dc4c538e960e4260dd4dd0f76158260ad4db293e306ca628d3104b630541df8de098370d841b182b90576142c1b2801904ee5394a6d94d917a619ec342867329c6306c629827f0c9e317c62a85810c7a0a1458454e3a93e538c618827f059234d2a71d4e304fe539aa71d4e31855539e1648d1704b62fa65f483bf1a8953966ba8d2f293e096c60883bf1bb5538e12d8bc9077e3112a70c391247a1572a6fc589057553763a6922ea9b70d841b18caaa98b0aaca6254d986c20d8ca0854d3850a0a926a8c5470d5d2fce5f98027004630c25f9cbed00562f225e9cbf31ada35445e94d898f761b0ca5c4c9b8e121b0ca554bf397a6534c5e98c9b17e62f4c64d83bf07663622a6bc5970b1d535631d9216a94b01f403f8cc3294a355a6a8cc9b1aa2534c1dc8beca9a7095ca4d54d182321a9aa67c15928a6533690f816ea997142c2e64c0b8b2e048423a858e97e7302c1d88bf2a993002c00a814aa98f005412354c586c20d8c6bd8cab1a0152e603e809ea94b0d841b2934f8aae024c13b4cb98a8e1bca659c54b079d32be12a928099474d3c3944c9b86c60d9464ac53500a2091a648c4851917011c1d54c898106152c1e84c87890a1272628c12b0b460b02610d23b0ac12f4e5e98c51184200ac64d4c5197a600041b0836304f609fc6598c87192a151c65c8c512822322c18482670f5a32bc3d994ba97a7328c6288bd3197232525e9cca3297209fc1a98c2119123144a52868503e619cc0f08c9104b62f4c081858101c6231c09a88aca97332cc1b0835f06aa065c13c827f190e30842a394b9295552ee28a855c99730d841b182c9058632e46458cab8b320aea651c36106ca52ec6558075032e5314643827b1842028c03b807f194553160cb94ab017a3082a55c07d014532ae65994bb08aa326c28e879f0e9248ec655827f04f23084643807d0a8e52aaa5dccb329761b143de8cab992a32aca61c64109e9530600c814aa97f0c24a5ec547257552ee13c8c871966151ca5cc6c50f7a157428e8c9a9947328c2ab8276a96f0d8c1af94b58c1a0c02a59c485259552c62c88119086552be23a94ad8242052aa55c36106be158405194a98c6e065c1aa52d58b2e4b52a53c67306c61a041af82ff0c2552961b1835f05fe3242a51c03329431484111549f86c20d8c15d82b90a0252760078222a9370d8c1b29499808a08fa914c4212451525e1ac861d0de95256198815d0bc20ab416e87c129271c8c39c44478a0e0ea42238498a9231a7c2c053978b424e5aa47c5b3222d4f7e00f92f727bd52362e085c92579522e909829904da08cc288539b818e4e6aa44c66d0cfa1602a43c4c30c361a3c1009379067e1ec2a0fc20b018a507c2795485816a1e1610781c08f0303143c287810ed21e541fa865d28dd520e0c9863309754afe34792bea903081c02f8419275151fe06480cb003d51f60bc861d062151ee1a492c6a8f30d2432954778be20bd2a3ac68f098613c2a39c69728dd51c61a6837ca787082c20b93c2a8df082c20c84f2a8db084ca31c2fd28c551ae26881aca8d31c9c3985467a1120ecc83f546589a22a92a31c6a124d551862388498a8bf132c2648b9ea8bb104c51b5327840205ec262932726210b7e0ab85df05bd516e0d181a51dd551660b38498a8af130c4ae5455840e05caa29c5dd0bf504a60ab944a824b04a409281f6a8a310e4248544f8062051aa26c00d002601c2a25c69326b7081c9ad5449840a511e19d87c0a88b0d840c381f6a887061c19354418d46486aa1fc05f276550f648d841716b1060e4a18417171d02e605c8183003d2e2e2098b8aa8772ef449f8417171550060ae9400a87306e490a54378832104c4915435830e4b22a19c5990ba150c61f183eaa76f061c9db53ab82ba17840ec872905b94d5e06a823b0531477633591dc8dcf082c9ab80f28dc707f409a805f275605d2370c439092903860bc835903fa03840d380df01c61b8436c816a81c31b9c37186d90d6603840b55423a846063415c542f807a08aaa02c57b280950b602f8172a847494ca1182baa85706aca14c1cf02d5509e09a81fb0355509636e8728a7d34fa40d554238b4212eaa10c03100d9507e1f9941d8ed21e6a962c0bd068e4b120c1c183028206f2a0dc2ad0c4150661568310a82f133410392be8e57057439554158e3a1b5aa09c71d05a5504608f82b8a81f059c24b52bfa6221ec695f86468e5713841ac85e1055a0b7439587b0a81b03140618aeca817114c23e53ad8ec61e049d683f4a1770ab485d5409a5ee0a62a03c38f071a12e2a02c0d90531500e0b981d501e550062f082dca7ff055c9aec41926b94ff61ee819109794fee018806d27f300540a253f787aa4fba9fac5b9027a3eda9b2d3650ecd1b7e36f876ca7e71f942885359a6b205aa9f8c27926354fbe335866f097a4fb60f386fe8dd303cc37481aaa7d71bb40d653e98dd61cca9f3d35901d94f9636c86e0a7c7) (q (ReplayFast.packedGroup 6 0x11c424b4d4f898a4c4240bc8170a21352e0ff8209040a225a3bac78f0ee935062678fac9a2b345409e8135133d34564a6813b1449344e10182071275344658180c31275343615682ce9a0b0d3c9d84cfb8ae61442679c66f0cee1932671c6990c21336e20f80cf04264cca668c20f27a53326108837a998f108c2c24cc182f632e265dc201035532e610081ac996f1a4ca294cad8ee210ca650c59708a5327e2cc85cc947b28f451f4c938a42324a64cc521006e324e12a8222991f1a4c9934c4f84b601c2621c26928f5309e280822297ef1484a624bd797ee2f5c1df8c26985b18346e14c2789ce13a464f4bf7aa7232845fb84fd04ae4cba5fbcc4317ee30b46134c43aa76328402281f10cfe0aac62182f104ae0912621d53b1885313600a82bc97ef139c2748bf698873284617c25b00665462616d5391942096402294fa97ef341497c8c8e97af139c2748bf725f22f5a613c4e709d2349497c8c92984b09649674c1f85c20aea3d7c7af0a7d2ebe1d88d66959f086428a8cb8889b113433c8671183e2b3c329827f06a654946164acf983e1134341867903ea19c40f584e5175e3324612827f04f6160490983271976331c2908d71195e309c6ea8cb719f6352c66d8d13050a0c2456784c315a1309e0f58679064e07d43419213184e33cc6868d4119a232b4614c309050a2b4a613c1f50d06484c272864119c632646888cc0984b1a0c0fa867109ca310c626863b0c82313c617852104f232bc9098c270b0230a46128d11850a2bfc2618b00999330b433f86711992184c30b84771a1302f403a4cc984fe32ec66385cf08ee372469d86411b79331e6f38dd90c82353a65dccbb0c7618fc626827f1a9532ee6218dd50c7a09fc6a04c63857a0ca25d7c44d0d0619e433881e303d616046318baf188609fc13d837d1a820c9c5bb832d1695318e2728bb8975f19c427381e303d62efc5d78c6328e22ddc05e820d0d2e07044e8832b19530564642c16f18f74c7c1b54c63aa2a297262cd51f14b9307e63d8c85089a307c341867903ea19c40f1827f04f602dc631865318b2484c2c0837d0c822f465bb8b09053e2502226cc0f17a235e46889537089a331ca9b8c0f076254a466446878c7616ea226cc0f089a1a1c2c48ddf1aaa37346b385891bbe36ac2c88d091ae236f422b830725351a1e2268c0f1ace1a1c293852519511a1e28a84fb1b79113610c8c0f0a2a54dc2268d550d0e32ec6b183892a5a1ecc93e4cbb981e11346aa86870a8e14541c1802b1b5e13ec2c48cbb1b6e115c2c8929b1a2a0c1c6a34cbb8a4211dcaa185d28d0f54dc60786870d0607d40f8867f09ca13a429185270a4a32ec29084772a86174c285859907c6004c9418ca124261f9a27dc02b0706151c10c84fb0de648e435f87452956134c9524daf843200e460784e509d236cc6ec852108ee550c2e985890a1613ec1f186bf003248c4a554d558a8e086428a8d550706551c6d98daf08ba162c95a92a49aab151c10c85151ac635546b583890c76162c91c55478706118c6a8923d254955162db8ba2aa8719e4338865306a601d26c7c28529dd35e66078d112a52363c1d88d78aa5f1d3c36294b8aa5b151c3d686f3297a16442c583071a0635c46bf551f977254562628bbea4fb35e49228cc6a4b3047c0a24c6d87224f5405146e983fa1ba2634c527007a093c114436f841a1a5c1b7926125e92f46634925918da54e41df8bd0a4b30ec46344de5882e03143734d5589ce13a42938525193f327c97c8d54895712b425592589953139c2748ca925f2360a6c8c03104b2546265dc4e709d232ec97c8d909bbf139c27295149b87139c2504d87aa72361a6d9c4e709d2149c2928cad25f2361a6b8c5991a8f047c15f4d2d8c82485a688c09707d5335e12d932e8eb716643ad4c81a9564f543cf4c0f981e139c6e184a10c1a34b2624c6410a8e308628e8560981f35c46f28c0f08aa54ba607cde50a3e3444015802d189232046e1844d1b66162c6968c0f04fe17d46ef8d4704f618f466b85bb0a8e30843e14c0f804e303c0158c490ce2078c12d827f06fa0c126e8d2e30bfd344668885f509ce547a688cde51a22162c28f83910e961efc2dd952d1ba134466f284e709ca36cc1c7927d1a22370c22682c719011136239844caa830564103868f2a7f4c34988553da46e1e7aa9dc047250554be234845d2a5e3202a9cc4e709d2543aa9bc4e509d254d6049855707c554ce2cc82bea52f00a408b838908be4a5c952553189ce1272a97c44d1b6554b631d8ddeaa57139c2729510aa53139c27284e92a4f0e941d3850500260f8aa92c0750cf207c4338867f2562193408f85210b8a0d3c65782f50601548e33c86710ca554864e685b3139525564aa9521138213444e35521898a132c4e6551f8942370aa8ec3530ca54e3e063938ea52f4a5c09f551b839213ca9b3c20d0d2e186c261833b288e4d9c3234c059b8630141df8d66aa3301140385517850a08a2a8ac12108a51ebe3df87ae889b139c272844caa27047c958444d82421132a88c38f24f9543e02383a6947b29142618a3caa1b18cc0c98326a9c31514a2bc51d29c113be26e84cd0b6213bc97185fa92ab2554a2b8956aa171a7c30b46198d361862a84c7a72a0f1cbc18855058c4e12daa81c507048954061f783cea9ff) (ReplayFast.packedGroup 6 0x5876103815726191786063815d82ba1782b0dc6470dda06aa9b2c3c7097d19162d986448bc30e542f09364ac331c9c16e560d89425834251561786764982b0acdb31fd9584e0ab960eac230564b07c68f26b543f688990fd076243b2b06c43929e5582e290919e89df081c27785b10cc2505ab04c4d1099a130c45d891122d22452b03c6932901581602f924ca99b53342fd56038c3a4f7244ec2f70bf6177c44e55bb826a56eab00c69309e50c3e391830ea5d34ba427655ff8f321dfc23555fd8032005406d430f8e5a0b64142830ea6b34d64076530da61a13b23eec1350d261f74ab955fb82ce0bd2afcc4130d264ea2afbc135067e4de426887990f2e1b64938816d039e32eaaddc33f2b7557d609a813b148157ce0ab86d90f9a05cc12880a4abe3081c279879724e204d4ab993a9039e038c0d34a7582ae056453a55ef85f2184aaf6c20704062372af5c693157532e69398cb88c8b191433085faabd319bc33e82fd0c254d969b283f4abcf055cae955e5841e35e2af1c2ab259149360ac95db249a05caaf0c4d1067a49826e4c019030a3722aefc15726b5576e0ac95da8fbb073c3ee55dd82ae48c2991c69726461d0a651c6931945576e1ca85dd0905328e1038ca2abb30ce4ab452b983aa0fd2651cca305bd044e95c8112abaf104cab455d5a42a05a29f2d3e502dd574e34b935a98f7081409a833918f605c2ae8c12703ed487e90f8172ab9f190431e912cab9b128c21c84a0ab97120425055c98a560e6aae3c19303161142ae2c6932b8705cc90f85faab83059c17955bf8f5a4f4aacdd28f0b9d40e68239033076240e2797cf3b1e5e3ca28d8cedd23360ecc8d85203841613cc90180ec8f17049cacd41c983fe0cf43e041c78f161cea0d7c13502d505d60d781c7036105c60ba81c902e156f674d83ea9e5f0ec479752eb827a4baaa15c1fd09a24de4add87990f2e038c36c92712855556e0e781aa9f73556c7dc55bb89a24de493981b0ab731a3c37255b7a5f249ec14955b5875203541495529ab4a0144a9455b383161752ad8c69526a956be6f78f15077e3c32ad6d5ad1d02093471055ad84a2092c7ec555faabe44ba9aac20526a956ae8ed82f4ab53010c24c55a783260ca2ad2c0510485568e38e8724aaef0344abb54938d2a0814a4955a186d6317c2ff559f96ba55a45cd5545934e49844e44eb98b6e04ec7d84eb18b66514a0c0c5b32a89044e7698eb11d45020675c8edf07623aaa02bc5b30d1a031427182030bf61f443e486dd0e6e0764a4b86f502de05cc1f981130102186c09a813900ae0604356559d809e12341d5559b862e0afaaccc8fd2b2f081c2ef81570d2613cc3cc95958db21c9c3e695948e5718743955595a46205bc16385faab273e646db8fbaab2304ec488558f827616dc169558d884a0edaac5c68d0b6617eaac4c2050826558aac3c04500860bd2ac2c6932b07081c27955818e6e1f42903d23d0f3d08a690382288e2f1c5c151557f85ea0bfaabec45500e9524e16f949306d51d663ac84f2aaf70814ab15579a3a63ebc16390d0aaef02241495575826a55ce98684f2aae30e54241556f89e604ec986556d82de55ae0e781a6aad30834ab1556783da040aab2c3b9077e45ca930d2f524c21d0aab1c69726a21d0aab0c21324d5557e87b83bf1d05557674180e31e2d556e70c83bf1f354aae12892aa9ba3374427955598c1a128a052c5df0bfd0286052800101414ad695a922eaaaf0ef48a85555a5c613caaa9c20f016a040aaa8d00304963b7aaa7c32502461752aa6c0cd0525552e5bb85b316e955262d990e8aa870a442be553b83b6079c0815537841e06eaa96c047075154a62bd8de6aa4b0ff46f34edb877e3b6aa8fc02b29c146061078102989b0b8462694fa9d8b46041df8ec4aa2b44e41df8e8ca9174af4a4553ab89c24eaa9d4c20727511fa62a787e88fcb143c3f24d2d8a3a34b2343c51b0d0d13ee28e84fa89df1a342774781882a1e02a0fc417283d51ae100946aa82f1a3ca0b543f840650fa9fac4d327e91b9619a86e4a5a7526c9694daf824e36ba6a7c2011a9d33062628cc08c330d8430c54b380560e4290bc51d242d517e262945e885313242144dd982c637626aac5f31aa9334620f8cd0a8fb093ca7b547b866e51f2a38c47329654ede1a493b6a6f308049bc52a587064a92086c21902191d0e34b8742a8b304bc22652d588ea4b52914c0cf245147ee27291faa81f076c0f38108a7a701f4999c54704c94b3e90a814ca50700c40a5527d8be6503a91cc21128e148c62ef82dca34b09a4a86517189e250741fa516988723fce0c484ba9d8719f433b85a525c93ad602783a69d5f07940ee81bc888f00540b0844692432484757841517093abe49089389d37153c1f149218832104c4904de78a5a0ea26efc04b03ed376611a82f29b9b10545aa4dc9829606f26dec20f019607da6dbc46308d23eca1dbcdc91b6e36f41dc83b69b6f37246db8e9f076a3a9a6e4cdc91b99375612d80729b9336f46e483b69b9b36dc74d4dc99b7a0f048b443b7876e45f26dec3bd1b79370e29382289b7b0efc1d991a4876f0f041db91709b6f36dc76183b11d5d36de1dd83af1d6936ce1df83b31fe536be0f581e91b574e5c15f4d7989d2033c0fb4d67840a05ba6b1c38b0a6a49ba6aad45902ce)))) (q (q (ReplayFast.packedGroup 6 0xbd2b89c71d00aa2ef44e78a5b16ea1a5c63d56f384ae0bca945d70116de2b84b798b3316ee2d8c26e84f306ba18742ee928aae23128c354535b88224d6c4e49569134d4d6eb8080550d0a1a0c208810103ee05449ad95b116dd1d663ac83c4ab8b081cae2570f8d2a0daab83c38b2e0d5c364ac95e113a10b660ab82d8ae1714b41d6570996222cac50895e116455be6b6496f8ae0f0e34b2f9705819e1022b81d6cd16660ccc51647c786121f1ab80c6930d2a2dbaad0c6952b415bfe0658052adfb19dc13e832523755beea8983471a8d59b621e84948e3b1c749e25041841a0804103894c9fef41041428ff68e3b02dc20f871d2cda0fac936852d02255be65bb96f7867e28b2b7ad159227a0efc74851bb8aa209da75fcebf22f20efc8dd56f396de081c4d356f18a5a0e92b77d1db08f5559e0ee9566addb032c0b18052adab13f4b6a56e38026002c11a91fd00a55b0609b8b5cacdf0b0c85a564996ee28b419b8b32a8c343a47b782c72151506e4c7899b2836271a9fec1ff040a256238ec0b7094259b410e821f27fa597ca3081032aa6084c38e5461819603246f39570a7fb041c33e80cf07fa040c0ee84992cde0e3c67d471d820e59b410e8411094619dc33e965f0e3a55c4064810303f20774a308cf327fa0fac93680932d7e0a04b70832b055659245de96ed14aa1a54b49873d0e3e0b3416581352a415926ab496c12d7956f651884c516d955c625184a10cfa47fc24c84392b791c76b368107082254ec25184a10cee159433e83930a5a379cace8051009612142be926d0026097408184bf0aa255c4b7081f905020aac195964912aa5b8c5de96ed14aa1a5409a969305961c7439d56e3aad25b06b6096e2ac9359245de96ed14aa1a54aad89c8addb2dcc51589a52d662da2b24d5692d7a13b43ca87970ec649c4b2496dea28f45648a383b91d211f966ec87e4a7e737649f94601ac6e1802b75c8710b6621cab74c32d06720cec51056e78cfa1264b37838f25c95af6b5e89a8adcb26940fd8a2aadc728bcb398b78adc35a1c18056df93e24d3451156dd894219f4b6dd66f043e4b92b6cd6c116dd4f1605b810683630ce4b4993c503615b5e140832504ed5b3e08f96ceacdb02dcb3656d589fe15f2b67d6cf28fd5b4e2e48cf2aa930cecaa456d183fe0ce4b4993c5034d5b3e28782bcad9b0ce41968a1cacbf1424b2f415d96ca2d640ae8b12ad970ce419d8a00ad930ce419d8a5cad871a1433b86830cde5b0ab63c32906a946b68d683b3232955c633b8cf308e212ec3f483ea810f1774043551b8b324a62043c39507ea1d9c3b187830f2a546cab84085810e02140fb56c591ba104c46a52b9824e0c5c15c404b80960ea2241c5dd072a4ae424156c3a59a091ab60cb772cc228b2b5fc52f04b95af64d5966112995aee09e8956ad7311ec23f85970b995ade23c812102895186a3084a0942728e452f8a1314ae055c209960e9bef0efc6fb56b59446104c51556b3826a504ab58c68f2c9904260ee810893e7575c4f9568bad161b52b57c4cf26195ab636a943ead5704d40fd868d0b6659fab41c3930931504e30d84cb02f65a0a3e5d4130f953ae675c8b1aad531c6c16656298b661a4cb1456a3917222dc30e85df2d455a9e262817b0fc55a960ab85df040e16ccacb80eb2b895a8eaca87a2ac8305642ee9640acdf59bc24c56a18b2e17042519638ad3f565c508569d8cee19bc327559582ae177caca569b899e5932b4cd69929e60e2c95e5699871e4af2a9fc68f2a7d5a5e209839509e650749a65695818e104c0ae569383fe0ce41b5569188861692b47c20b082e13cab46c4112ad1585e2669616ad1705ec3594d0d82ae3434156830f0e355a26283850b0af9556e09a833903f6556c1b5568784aa0bd2b42c137040a0cf426987c12ab71cf439f86d90dd6556ab41c1ab0ddb1bb496156819bce1262b3fc1570bbe5332b3ec3bf0bf959ee2ef94e4acf30bc41778163048559de1708322aceb170467956738d1e04d4268964c821307b40845659acb20bd2b38c677087253cc25b852d07aa49b2b37d633092d59b62118106a9cb51242d994e4acd71a4cb31566986660382b33c43b092959960ed837cacc704d4a40561b89a6586ab30c68d0402592ab2fc50d0af9597633b866f0ca5596e1d494f2a52705e41999292aa7f081c09d84cd2a7d59660f28328acaf083c06780b5083e0422b2ac135055a594e0b79425246159461ea84b6ac9f00d40a252e3a5c617f2b25c33f2c9559360fd93110f321e5c36c92712ab7556c0b7564b89a216ccb14d6292621592610381350356073c98653e9a8f60cdc0bc93e8ac8f379ca794eb989463ae267dc57719f558161019604ac8b133c09b84ed26174c2c0b6563f82ce58fca795643887e3fcab1dc2052c75590609d85b7299958fe2d182f4aaeb055c1039574ac7b08bc17d95c0ac7704d419c8c84ac7312542488165075158de1c7838b092158d61c785a30a2157ce10396012be61e62b19c43b094558c620a80c502b918068ff84968bfb180432d85fcac5f036c0fb562d840222eab15c5b70b662a92b14c7990f2e1f343e285fb0cc24b0a65cccb909d94ba62098201099e4ba28d1d1bb22f20ec48d1562794be5896acb8a14ac4712fcb10c1e50931587e09d89de95932c1458595971591) (ReplayFast.packedGroup 6 0x76c19380970cde48e417b86930aca5c2427987990f2a1e5c36c872d24e25cdc1ae95972d4622dc19f8900965b33049e68b2cac47130c514556384160a7cb659562965b02f4596560384160a7cab19447065a2b5a596cb2d0ed6025c33b866f04fe194cb0197332d79580e105869309e61e843a097332e812cb666093cd16594d4610684f2965b02f45965337841a4d441069602965b1dac08486770cde5d74b168693266e2cb2b01d563288e0cb44865337ae86558a686c6770cde09fc3274cc18cde330499b975897731a4c993964b1a1a59445dc544b8d261374b0093a928961e5409a81d5039e22e4b0188caa66f588c20c8cc12c460bdc99b876b0cde082c91c925d8d2613cc3cc87cd12b22634b2585df13a249742fd53378cde48e43b586772e76353e07584171a9e2844b52974714b9353e349813502e21b643cc8d4f2e8e082c349964b026a13746868b2b1772055c99b966916955cee10586932b2e2844b25972fae8e2caab11ccc10ed60424b119713198204243b596232e1319bc91c889704022276349964b09e622c43cc87cd113a49762d3925cac470bdc33792390d26081cb1188c711fa0d3c9b6d69d026a169cb3f532b866a2cca660c0bd1981190e3e2864299831dac084971923c21a4c04b86770cde33049b6972b145a5c240758417274e2d745ab932b2cea33eab84c6930cee19bcb8495f0ae570a7cb9589fcaad75cec588536d8212025c3b59719040e1a4c48c971b118e1cfc09a963b06721bacab54cc1ae32081c3498cc126da0a7c4fe964b16114db63498a2d2c962dda660d719040e1a4cb978b2d9176592c48e4ad5853e55a41968ad4938b5cfc401476b812e042433b876b115e273c4c197210ade4f344d989c52e8e274a4e2c66f2472256c33b868f067e1b949bc89990f2a1e5c1a0876324e20de41be939b19820bdc0ed83c726da27123b5c0bd0ed62cb433b9746965b5d54bb193cd0ed619bc596976585ee5d62596c56f281a025c596805f14252cb610381352b762cb49acc15700be4d62bb1c76b2eaa025c9f3c66f2ec60d3c1bc82f7040e106402f8b0727ce2ca2bb1cbc314b61a3cb31476baeaa0424b8e856f012e1dacbb0c6770cde5d7613f8652945f28bc14f89fe8ed72de43478207286e51bcadd805f0f3628bc4ff86cb0ed55d5605e809702122324bae975f0ade19dc10397472ea95d7e084893eaebb0424b8e891b0ade0ce4ac4892296f32c2c14f8b78aeb72de4b098b12aeb309fc1bc546b92b2265c4e8817909a21874376946aaeaf01d4afa81810b9e3e0abaac8af127623244a194372b755d4e0958450aea33a141d990f8810f246c474890f122e244c06384130d26021aba7c04b0931572601f95c8ae9b00bc036574bae662524b30898eae6b080c02f973527cf50fc06193e6ae9316cc2db892aae8f0d3c9484dd184161a4c20c8dd0ae8b0a7cb9194372bb227faba1c33b0672232aba0c29f04125c3c4a3833d13095cfe438829f1095202e408829f10155cd6b9a89faad471a4c26e82072ada5a8c465573d8d2a2462b9dc29f158d5ce61cf8052aadb07ec09a956cae6f22d447388e511ea0ab4a3d5735958a5aac58257338d26017c20c935d03aa480ab98c93d115623ecb5588c4a4bb19dc337925cae5f2504af088c68e3b16cc38e572d8d2a5cae09a963b039e5b42b94cafb125d5c7eb8f893895f72bec14f8b62ae4f2694b92c29f12fd5c8e581829f16e15c864d4829f13055c7e5b7829f16015c7649f8b75053e2c1ab8dc9192d26231ab16c20d2c595c664d388ad053e2602b8bcdcd122d5c56b8a829f2d955c5619c88c4ae271064456570d9d22038c78d567b850219dc8dd967b2dad5c1e180867d237647f415996e0aa8b55142b796f12a395b6693581dd05e559ee15b801eaa8b5514b3d56b3ac4624fab3dc4a1022614b41d2840307cd597e10f9432ac9b068452a5623918e2504b5588fcabcf2ef45e184d114b556ce0d288caaa9f24ec4a184d11191552e2cb9298aa8b042421283fd2a3b1284089548f8cee19f4b11545d818e0a32a07c2ad27d1493651a924d1491270e5078b2713862c8291ac68d16e543fe87f9235224504269a48108a6b70ec47b85117807e53ba686d66117192e2e09793a88e3b04d430e8d0c82131c74337810904b6558258cca55177e5aac59149c383f65aca084c9c30212269c4e4965713624ce4aeb833b13a1042638e89c3041e015434286830cfa0424b2b96892cbe096cb7993b903ee03e45c5933925322c64aa58b6f16ae104c88b4b19ae022c6299cc6770cde547258cd29916324ce4591967b177d4ce6209933896332c64b3d8b8ca673523c0948b2a97172ef45ba8b8b2bce2ca2084c71d016e015433b815103ca07b40848411281e512c4458b6f26b60cac196828126722d0aa07cbbd2ba62dd29fec18f2b654ce6137954e938702dc38e80550cfa5c4cb6c970d27fa27244d389592a8a4104ab195d7098a10444d889c3281e4ce29fed70127fa2dbc516813527525934afc8411098a2d5ca07933916d54ff6b8086770cde4ff4b87873d0db205c4afa97152af61044b8396d30c9a170467d8c7b28b95c3633e871d2e265b6433b866f2e130cac32956d9adf25b64b84970d13915c26b6c80552b6205440ab97092de7096cb79571598f6295212cc2f104b2)) (q (ReplayFast.packedGroup 6 0x514c1fa8a2707262c62660d6dd24f92ee6084871d0ade24d40d8904115fe28c4349964a963349f40b396dc94631a4cb318a3095ff1064ab141b1a0825c845178b79036250f457dd5bb01c657da0d8c4d10d1e0cfc09a81b101d250aa49ac935122e24ec455893d118a352cba1970f0b6604d49f1873c926b410449a88a1112e22bc45886972c9524d649a88bb123a598448d4935ae864f34abd492f96e61c9614f8b048e3b1c7499c872491ff056490f94528e4b0424337871d24725c6447f82032e3a5c7cb168725121613bcb1484c3283658b433b8565125e2dac8b4935f2516105c5ab492f853e330457f916915f5242e19d932a8e4b0424337871d24725c6447f971f2e3a1b24b1696a52ad60d1c39248ff8e3a4ce4084866f0e3a48e4b8e971f0cde48e44a097190cee16ccb9e891929ca4d9cb0b85dd126a24a48b4892e8e4b478433b8187064a0acc15894430aa209bc33e821d043e007c8fe85112de614b48f496e28e3b042433b866f0cfa1c7439282f706f249ac1958341069e07e40ed81dd05e20aac8ed88ff1216273c4e4869328d603a44ac89970dca2742485c90b14b6297450e8a550b66187495f84c30976293a485c90b026a2c645df941309762eca58cc6932be203a420b8bb8921704d45a4890b178523fe47f89cf112e227c45889c90b66187426892be91ff23fc4a09673127123fe46488cb118a58a426184bb11851c9639281092e3223fcb8e8a2d026a5c7cb80948091ff0424b8c971d0e4a0a7c4fe971f06721a54af880e92d451c9608497192e3a1c74b9e87252e362464463873d0e7e0ce438f86eb11fe563c49448ff82125c74b8c8919026a227448492f12e3e2464b9e84c52c7624d40ac9671125d22761a4965c8e4b0424b8c8941118e5be4b39971e8e3b04242b2889d06562c641a0834f0e3a344c392898d06b6177c4ac899713a20ab430e868d11fd1c963928a11165659cc59147258aca0d6c2ef924d14ba287434682ad0c3a577439287270e5e1e8c0e98310a49b353c5a596a51685353e09a8157055a05e4b3495dd0cc6541c3924d13939e2ca41018a5b16922f0c09a82ad1217579c9f4471d8e3a22b247fd47b0e621cbc39387a703ae48c238ec8fd11fe231c47889090e3a250247fc9cf11fe2324485894303f604d4156954f27d12c6644e832b02125c74b8c956b1a9e344c1a4820302ae2c64516813502de1b5439195dd055a2cca689c1092e325c74ab5889d0656344c58c8b769a9f0424b8c956b2e3a22741958d4f069259440ab8b19117659544814d4faad65cf44a085df29ca5aac45d4d138d1a177ca7296ab14592c660ab95b129260154112924c913b344c44e81091a9e5c7c4e4866f06fa076c101936d1631353e689889d0212353c20c9719041649726a7c89d1a2619dc9f38d4f0cee565cb4f96612e5d4f9e689889d021255acb52965d2c59344e44e81090cee5c744e78d13177a4f9c07180e92e8e5cda44ec1090cde5d7c44e971f139223141be81fb03b65cea44ed75f02122274b89973f0cee5d1cb59489d82125d7cb9f9599112e19bc1be81f906f2042444e573f8d265c64820956b2b2a1cf4b8d573b91f6055c46281352e6205bc36a87232bba0aac15692c9120d5cde5de8a5b2bee2f0aab5d56b11f95cd691a8b73292e0cd4b544f4d9e860a147a6572d86660cd4518572586720cb445c46c9817a1b224d5c985053e26aab84c9a52e4a22aa57cc29f160a330457c53598ffe211c14f886ca49b0c0412e52358d2a48d2688c0c501862ba2596cb0f053e2b123b5d72312751b26b84866f2eca1b2433797090ed619dc5969747139a272c346898b0bbe15bc4d784e30aca09fc13d837d03b6562c19387c9292e2652364d709165a15bc3b58097021219dc2b280ad0176160c20897471a22231452c8a5713f628d441982030d1a16cc061805f249a03b48ff86c90d8e1f34aca87630bfa283c9a683b105ee0e4cb6e90f09a235c24337972d2e122cb42c184110cde1dac04b81092eb20bdc688813504fe04243b5866f2e122cb42c186772e8e5d6417b9731012e1044aa2856f06fa077410f96e71bce0054b27805f2e6a382470a8e190c822c9a688c1fb12763444592813526b15cb613f825b06f15cae19f8b46ae132cb42b7876b012e159433e9709015a02ec2c184112e465cb443689a516aa2b7c10180c500be03b436486c70f061d8caed934d16c20e4c8ff972aae5b1dacb849723053e1a544bf89fb00be31eab95d6dd0c0106c609a81b0ae131dac04b8109122e24ec455972d1189578eb4496d50ba133062d9868d0412511c62f9452965b02f43b581090cde2ef46608b2d069e0de41be82f7139207e40ed893926db2954591813502ae4db40b7865f0daa59a43918b432bc65772b65c05f02e15a8e34a972aa837506c5ae5651840a07ec45d4cc18ed627245968cc10ed62ef41018a55177e04d419f868d0b665aaca67941316462ea45d982f72ce25d5ab16cb77053e2c22a0dc29f15e53306084876b12712cb6084971f0ed733049e6866f165a5d6413d867704fe19bc596837d03b60c9c66092390b065d841f282f72c5a082c3b58693012e13cc3cc87950f9a1cb425e941b2b16177cba5541bae66266c4ae8333283558b666093cd0cde2cb4bac866f165a1dac084867704fe09ec1be976103f2) (q (ReplayFast.packedGroup 6 0x1fdc38dd6a10a211b963b588c902b6246c19c95888dbf317c2fe46b598be562a2dac94d053e251a2d5c97b053e26722a4c991053e25da277c71d0ada15ac364867d05020b3c10e821f04de4fca167c71d0ada15ac3648281043a087c13797070a2106c60ab966883070cfc48e415b92462bb414f8b5880af2de44a140098e3a15bc08481b10012015c4e588ab12ae26bc4e6952112fe34440fe84e306ba060c1a093cd02b5060e4e68957067e19dc33785650cfa26540bc861d0306262c17b926b27ba076c0ee87d905e24b0c8ed84bb12a9060e30e868d0bbe0ab43d3872f28f5056e1ae84e3067e1a3433b866f0aca0de41be82f703b607744c585df02b626fc0c19253064a26540bc861d055a54220c1c5650cfa12641c985fb2b024d320adc98b0cee15940ad83250e5626520adc98b0cee1594155925328024eac394817b0e6e27049b283f280af002438e856f0306015c0ad84151469056e38e8057030606c400484ef0ade34442a4841502b5015e38e81b10012060c2b78d1109de152433785650cfa0b3c51a89fb106220bc1ae85ab141e0bdc6ec837924d60d040ee82f123b6015cb408a4880af17740ac80568b5715bc51a882f106215942ef815700ad0b3e38e81b10012060c277856f1a22152434682030cde159433e815b026a16cc19f94cf0b560bdc1bc926b0682077417882ab23b60b3c390871b0e6e1cb41fa947b072653cc59f45ab8e3a06c4004818309de15bc68885490d1a080c0ad81350b66533c19f96ab13862c7c2d58a050ece1d9436c92712ada038c0b845ab887201d42e78eb882b71a34101866f0cee04d42d9833f299e504c5c08b832d56056c58b45498ade295c5c384150ade2e1c271866f067e04d4101867d0a920bdc1bc926b068207745a282f102f21874b3482ab23b60c440ac93e90e662eac2658737140a2ed22a4c56f170e138c09a86770cde2c940ab9669168a0d041be81db03ba0c9415592530a921c6c16545498aca19f4391876328020fd4b418baa89df15bc5e08a591712138c2778135040619dc3378b2702ae59a45a3834106fa076c19282ab2ca513be5c484e314b219bc09a867d05ee37641bc926b068207745a382f12cd2476c0ac96471759060e00481b1021224ec49e88c50d1a04d42d9833f03f6504ca678933125a5cc4337867702b70bdc1bc926b22160d040ed91db097500260d8871d030613bc004815b083215bcb30894f0cde16cc062868f0aca5a3c3cc87950f9a1d8c65b958b07ea254c2ef839312920bdca7983791426442a0adc68f041619bc38e856f0ad61b240848565103e5034a1b895b13661b94268899922e20d041c9837906fa095414081db03ba077c137821d043e096c97280532cf50026277871d0ade25744e98985136a10641ae80c30d262084411866f0cee159433e968f283e1e541e3872d0012263c17b837924d60cac1a081db03ba266c17882ab23b6188425f89c680131a4cb4787950ec60fd43cc87cd283e13742ef80a50dea17ec29285490b5616d437883990772480c04d809900121ad40ad96a689df1c742b78109112e226c45788b1114616cc34980c7082619bc33b856526f21b94a438795113e22a43b1834103260fcc1bc8325078e0bdc9be418383621b7c0c18a2108321a4c103866f0e3a15bc33b85650cfa58043cc87950e3e1f343b196610b665a94a298a07018a507c1fa83c7072613bc17b837924d60cac1a081db03ba58a417884c323b612f4a798a4689df159410396010f2a1d8c1fa83930d261e643e685b328a6282c525832b2c5213bc2618a0912622832525c6770cde19f41be81db03ba1264929832514060cd4b1484c3097a2832503c5b328a619bc5038a3305ee442c1bc82ab06560b3251dc1512db528860c186930dbe081c33781b10e3a15bc33b85650cfa1064b008a4b0f2a28ec396941f078e589c17b837924d60cac1a081db03ba288417882ab23b6188425f8a529497060c34986df026a4ea4071973294270d048ed41838dbe1c742b78109030650dc51889ff0ade28c451c868f040e159427987950ec64d341c988370ade28e4103856500be4d74b4b8a1302a233045254a31840e2bea0c1c56f281a04240c18a5f026a15bc5c782070aca017c0b886d50db21d8c3cc83f509da0e5426784c517622e945dd89318872281236fc1b10e3a15bc08486df1262598445a88bd018e16cc209866f040e159433e96012b2e1e643ca88b70f9a1d8c17b85fd07ea0de41dc832b0682512a498c56f11ea232c4928135018e104c3378693040e159433e96012b2e55cc3ca890102a205643b182f705e224c41fa837907260d0449ad1db29e51b7e08488c91286553c19f81352d6106c638e8109126a06c4b9381090e3a15bc49a81b1125e5c8c91a8a311b9a042438e856f126a06c4b919235125e28c42d98203145604d4a678b6116aa2b7c9ac96ab165a159458c805f072605c436f934c9463080c688829f2e2a2be4a2489fb15d21cf439f9685026a1b6439b8af128262bf421c8a0501d203aca1496d0940b15941fa83f307260f1ca4741b182121c742b78935036228144d58a312d792bfe01f822a94630a7cba0894712f61cfc20b879d26f128162b281090e3a15bc49a81b10d262bfc5188bb9105627c451180c3082e5a3c2d996a50f321e5450287cd0ec6) (ReplayFast.packedGroup 6 0x419482c83b120b5282602395a8940f14bca944a05808e010c4f9c4990941274e2968510939b081c98549cb801e005403849c7808e379a4e2c53d1741270e0b989bfa63e0da24dac6770cfa12644d9c1e5097526ae26a878f8f1e1d224ccd1c908be3eea4c7c98f1eca118c7ab498f88ce1194841498b85362bca4bdc0cd020525de5ac939b15c5256e297824092a70564586494f96de0a6c58049498a5e550a498ce4520ca093c7e0492f8a8a151c80c4923840204dcb5749018a5a0ff42be48a9840e4c32451d06520b20efc722489d88c60e4244dcdf5076237ea44bc3bf076646ca426c0831965211623184571d9d21067b082c720a920c601f9274905f3dc47c1845d1ef1208e297824290432084234845f223d208687c846121dd20162c5858d1cc91f663ec8e0b1c22117470d47d98fb211a422f8ece8fb33aac2308ea08f8b427c2348f5c8ed7421472983b921391da6729909d049e3f2239dd4f309411ca6394872b9c9e42441df90768e531ca41dd83c11c911ca672b83bd20fd1c7638e8e571c960ec4724471da8ce0ee41df90748e3743b473c83bf22251c367cc83bd1c2d1b963728e951d0e0eec74646e58dca0f041df91388dcb555c8a046c9880649b2334c5a32ea517662a3807d2746027a146c28d0bb11916a0e939a8bb743f41dd83b521d5176682096e48b6b19f429696392de116ae7d3845d1f2d1696842909d076241ea277c4ef134e5b04516454982f6131465d44ef945a2d5c5ae8b6b16de05ec974439987663cb21b6c1371a8106a60fd81a8859f083434b836c851b410410281ff12ad0576251843d0941056e1348187068e0c9a09cc1210b4904c62959116821316cc2db8b5f053e2bda043c6932aaa32da02bd62d2d925bda00dd231039e0c42004c0092672002433792390e3a15bc2b2801b00ae26acb9085ab10161a342d9808712f22694105841728de5a5c3cc879513421f343b1934d072617ec2ef8b19130d021e19d815c80af006c38e80090cde48e42b785650406015c04381311a2224bc91a8adf16aa37342d9835d09c6017c09c8b31066a1874084839307ea1d9c3b2876d0ed21b643ab87cd0e5e1f14367866902e60f0c323864501da17642ed81cf09f60c4a084c0870cde002491c813102722cc402b801b0e3a15bc5aa960516c204249ac8b190e3a15bc337800924722d54271892f0b66159459685df055a5cd209cc01b0e3a19bc00492390262017c02b86c9125e16cc08493590ade15b433b8187068e510c1378325059e087c64f91271d0a0874a9695708263006c20c8057010e006c101871d0d9219bc0049239032e15bc12486770aca58043cc87950db21f3438687632b2e056c2d9958b196e176c27780c507ea1a4ca0f8387018a5cccb65839900fe04e409880a30d761bdc353822b04320a3442044ef84062d44b65812f02762d3c8b48b530386130c195962882b7080cb0087950ec61a4c2b785650cfa2d6c43980c507ea58149ae839314762d9a043c0570036080c38e80090cde48e42b7829f0d2a021c688892f108a2ba4a2385b30676017c20a873d0e7e1ce439d95b129ca13bc3e686cd0e5a1f140e786610bb2176c56885fd01da191418985150e15021e00d841900ae006c27785b480af006c101871d001219bc91c856f021215944e2876b286e015c0ad940d0d1e13cc3ca87a10ec61d041fa944907262b8cb4b805f26ba2d94bad81511981006e38e80090cde48e42b78109003622c445088ab11460cecaeb401b821219bc00492390e3a15bc33b85650dca006c48e891711d2243c3468207018e104c04395972c1223dc8b881670726087cb73401b82121c742b7866f001248e43728565040a1a5400d893d26b223bc48f9449018e1cf439f94e52b2a1cdc2ee88fb125a059c2c1841107ea0e4c660401b8e3a4f3410281090cde002491c86772c021524abd8799030e0d1c19287270556577400d46e58ed6015c0ad891b067656222dac2032c021e843a096028a931a5499b44ef80120d1c10f81870cee0c9464f866f2472042414f84ef2a920cec167957b26b113be00483470cde48e4564884d09dd006e19d880509de2402004c67700125d1c37280090e3a15bc2b6856b00365c842d585b510161cac2a4821f02f21444199815d134a4bacb3a899e82bb0a7caeb897e80371cac38e821f00360cac0ae86e5040615bc2b287290fb25ad45158a232c021a4cb02879526ba289c3b181510e365b7a3ecc29f13e627ea394c71d0dca0574395821f00360cac2b78565026a1f64b358b311a222d546e684e32c0a5b2c0708b610daa05443b183f50e370e4cb73401b8d921c74004856f0ada15ac08486770cfa455414091bb003648cc28896a12a890576372871d0ade042433e876b145e50dca06815d026a13741018ad5166a017ca40833301c205e40b8865902a2055c36a8b130e5a4f7418882ab2dc10576372871d0ade5034084876b286e2714004856d0ad619dc2b2867d069213bc10f91552e8a1c6c0ae46e582121c742b786e51156225c45188a10672575a372c72b02121c742b786e5118a22ec45e97252b111b96084871d0ade0024372856d0ad619dc337821f0fb21ca432647d98e3a00242b7856d0cee19bc33e86952c7631ec0a880552a8a1934b5096e707164b92395c89d00111ca62b2867d010e))))) (q (q (q (ReplayFast.packedGroup 6 0x362c26e84e3192254b428389c709c22e04905848b090a449c26f8b8301f6136c69f85cb0c4e1a240f481489a7f482c07d860d244d34de1a6939098c334fc69b846518c1191e9f58646a24f13f43e98d8b2a5a32423e9c7d3224e10449fb4b6984260dda3e9d2752516449c26f81cd09ba2ecc34d86a3176e1f4c5b4528b81f6169c333865f0bf51f4e3e98741288d49d689384df09ba2ed434f8bb2a24f137493a84df224d49d620883d507cd332617c8cc887c3497428883e1097949362ca85971fe548d60c986330649449e90d8bb29923449c6488d6ea3bf1ecc92251278776449a6c5d1df1b15489e69583bb1a3912fe1c684bea41735941dd8dc0a10f063400f4c8b87b612da643c20f24fd03ee07d8c8b1b8112fe1eb851081f7138c26f84e109ba104492684bf174e2e0c07d8485080e15bc5d940fb81f6322c643908699ef1a7c90d4c879b6211746b74b91880e102433e887d83da126225fc4bf249a10445c8887d01f61154643487da49a12fc208887c9723101c204867726d521f625b84b90cee4fb22bfc193269512fe07d8c8b210e115491340fba49a138c27084dd172233dc07d8b8116f62e2421c950481f7138426e857f19ee2e4492680fb09ba12fc24d920a897f104443e8b9f097e189c67d8443096d482e20880fb249a33dc9458cf72b9a493433b84b699ef493464584e309be138426e8411174e2e0c5ca840b093627045da923524162ab437f800919ed2e4684384df09ba2e4493a8b95093616cc5da520b89ba137c2718b83019e24cc02f920aa4eb2e4484384e309ba49d45bd849b0b662e1a93ac41101f649345c892752517101c1c584bea4eb49345c8867724ea10e425b52758ade13745cd4b9189c213742bfcb9109c21374208924d09c62e0426f8ba701f649d45d493ef0afd49d627084dd09c62e0426f8ba7110219dc67d843f096d12fe20386ff090a0e740f384bf24bb18ac3178510a49b138c27084dd24ba0f545c0925d07aa322c8438dcf244e322c21c924d1b61489e27184dd244e2dea92ecc8b1b9e48849268db1090a362e6c583af1add4936645908709aa377291ac0632415489e6e784631add488626f84e109ba2e9a90fc4e309c213741ea8b80a417199c0e681d70cbe48828f0c4e309be13745c14c91877a30322c2c69b0b09322e8ef920b210e47841dd85171ad2135431d8d61191635641e08c9117dd477e1dd91dea4170eec6b251e1877635da8efc3b51aa5449e1e08bee9923137c27084dd090a543c1ea8ba68ee7118c6dd454b98761dcc61a8bcb0a0e32421e9c4e309be020c2a583d2a23f0a0c64a50fd890a2e42627c033189d32466488c3e9917151490583ca978f0f2c87e876e978b1a7c3bac5e70c2103ee07d9086879b138c26f83cc8ee730ec60e8c3528e230fa3b7c4df09ba449a20dc4df09c2162c21740fb8a06144c27e84df09b6138420d83bd07760ebc6068bc71b82362ca96959d008e322c2428db108ba162c21786b10e961dbc0678391245e00840158c7f188e03ec88f476f80da00841c8441b9ade0ed41e08d5317de011c9208d6f076a354c1e08bef1aca13f464584851ac2162ca9680472b3a138c26e80dd019e1dd45e287730ede106a5e2c4df09c210dc217810f022e1154a278c668eeb2f1428184db041e07dc01993b489ab137c270858b08b213543ba842e89ab137c26e863b08b2135207dc08501f65d3288bc4df09c211742c591170f3d449e31d84d4a23f007c07d9214a22f4c5c21743cb89c6137c2a283ca879b01fc1e65087a10e35f2889c4df09c2045c21850fda4221e32848c121003d421e1dd8de2a10b1a741bc43d18a8a0f4283bd32f09fa4cfa820c20d2645409e2de85c319f540661b185e90d113e9e0288fa69f93179c3094fc1a3be091a71cd02720620ee471c4f2b9e4a3cac1d88f369f4f14d41d44f65a72e0aea796c59f0b361a2275cc5950b261a22746c5210ba534a60a0814325ed1ec634784cd0b7218743d884ea9a4f34a469381f69cf317942f185109ccb15c4a484e4f8bce126c3084e4ba9fe489c1e74e118d4255826fac2032859373633b869d0b01350634c864c9a270d449dd4d1189ea4e840504cc18b7a338a65dc5e7092d32de233922f0f1e135a659ce53213a0efc83d4ca194d6237c14f8a9098bf506c4944bb9874a5bc45d8c5310d112d96b158b64975b5d448834baba7b60a642bd96f0971f115c23191c896f3007c97b804505312d9655185b9157d2d661c683ea96a711fc650847a965f0cd419d8b2e96a3141c2e84999933246723e2c7c520f52d3e283804a931f263c83e90a308d23d7a5a3c46520f101be023806e968b41f41df8e54967f41f484a845f1ebd2cd61a69288965b19dc3358580964f059c93e922b142656aa592c0bd03852c7e12a8304844f089c7e14b19841a4e2a589d38f27361cdc3874b0da6523c224e9c38b13a52bee4ed8a95066e29f2198c33114b92be63478b7695db28ac5b984cb16d12ba65d98bbf0996295256acab9099627924a7c94f156925268509087076241f22edd0fd0bb643d41d791028aa315444a44ad184065942564c5eb2ccd292e2f4963c948f17ccb1f4a3b8ad24d32223c5eb088d28be3159642944f189c99d4a218be65702509c5352b49283e1a594348957137c2554a0d9e2a3c3c1d88f0c9417) (ReplayFast.packedGroup 6 0x195e06c8656a803478c97e53f788220f9a9f9d53323b6049c0a453ef85f20de21bfc2f90bd20bc40ee837ea7db13f42838bf28b6316c4b3f53eb8d3e1a8c18253e99b16484a9f3c41d1f4d4f8e30486a4a7bb50146f38298a7af1a2425993cca7ab084c1bf53cd9e5a11429ddd34f07d54c0e1a39302a75727644f58cc913ad1d6629e8758a7531a6430986170b8a127298cc04726314e8e0ab9454a73b57844594085810a58ba9c7c94105422dda9c5d5f5027a25629afd35f12e14df65208b5d173657845d143318d32185a197d649065e287419e8b4a865f0cbc198536d89fe532a54cca99082e2ad29b5c8c7053e27f29b3c1df0cde484a3b0d2450ec204329b2c43d08f54d7e45682a1134d4d2e0b08dcaa677165c22853378bce59b2995c5bd0b86144294fc34d25814a2e5de8b23177e497e6648b42a2ab2aec49f82a116e942a64948aa105422d7259bc33f166d424634e94f89b8743b40748f0c84cb0a142a38dc3000a09927eac25b29453736952802b27ad372e2f384949317262c5ae4dc59b8a0a7414d89109b8b2b6c15088ea9b7f36fc14e829b123136fe47882a115c136e67ea8285203536562b88008933f006c4cf46ff819a0a62210c0cf0ade108437f4d5f8af2393a69cc20b2c0134de2f995fa9937326ca5e4d2d84e2349e318832899cb339497c4d0787ee3ad2676c705199f1c541534c7587ee3e9a61ec5610ec24a820d6c179066e06b249ac9352215300627f850b0ba5285e94f85cc93770a149e949ad8cf619cc32946f9834609f6b74972d142d000e5f680031b89098e23194b280070d841b180031b96098c6558d0684c7000c6e58bd303de07cc0f081e904fa333c4d682630e0a1be429080370446349c12d8ced1b7e30044c9c28518d1098e4d6827d199e264c2a38bd3061253a413149ad987a00ac13e8ccf0a3a26b40cb828117a60d841af83550c6e537467687b3050a56fa4d6cbd329561aec3d694e927a509f613e802b04f630f213ec0031b9607bc0f981e103d209f49878d2704b630041df8dbe84fb09f469c836506c24d3c6ca8c7504f630f403f819f01461b143de8d2d1b7109f61b28361269e09f41f540038006118c6dc40038a3a0e0c1b083650006333c9a78d950a8a09ec61e92a50e8a26b463a82c904f234e24d6cbd3042e5364683858d0de6149c6df4003935a000c61e49adaa8e36e2001c51d17a626b43d987bb19da1eb43a6828500060e424d6c5470eee264e13f8d3893130ab4854496989ce4e724a8c43929050c360bc830c914b084469b4441831a110425c4815a42a052a3bec31705811bbe50783250c5a174a0e5d00520960c2482b40f580624242077c0ef039603d21adc35b02ae1bba237d31108de1df43cb44b189e24f1c258422785f24c0200dc01b137626e44db928b114a1a8490d89ad082e264c98682f913124cac4b48d5f12a220546e693070b0226f44be895b067e0a741134dcd8d42373492f91550b862fca995c9b71372006c4dd86a105fa0de49e68992a647198418849939abe25441a78341137a56e44c945ff849e17fa00dc01b12d217d494588a500e6128c030853d1da54c36351837880374c8c17b8989261a0cac1a78341137a006c4c9530d8bea357c4a8930d13264cac19f89bd0d3a18a41be81db2592597c327532ba65626e2948c62925214cae9868993278217d435184a320da00242c0530da61a26f44dc9329965a5d1a991d31f137a4c344c9834106f21a8c4dc531f869e4212986cd5f12a20ccc4db85b30c3a34fa985c53d0bf94bc67d3927ca5174d244dc4d879cb6429c1df90829af71a8491c4d7589fa141c2e94d5f84220d349c889b899930cd400d482f8d423322410c821105d355eaea81f69a6b58dc24a81f7024251fa68dd3d50141340628e85190a3e4762672d22b23ed330e1b1815f2ba231962f482f097e74b942c04bed97e630546808ce517da361c1b086850ce60d8c1b2858115a60ab45634c3181c6027a5f9cbed198635d46728d8727a61eb43d985471abd2fb613d8c31294a33945f980e317da09e469a92f11a02355c3dd86c31ada346c6324d6d8052067c0514d579aea0d941b0934f1aae15146afd4bb1ad92fce1b28361269e355c6ba827b1862151413c8d3525e234049458bf31abe53fc6bd86c50f7a1dda978d4db29b235ec1648c64a5174a2c13c8d3525e2346e68d82c51af5346e987825b1a354bc61b28361269e355c6ba827b18621514632802929fe1b143de855ca51735d428a8d6c9abf0d941b0934f1aae35d413d8c31294a0e1c5e9821717da2fcc01e94ff0d76484435383d1023204542528d5f25aa31926d7c019001a05126c3cbd3050a330a455d21525050826102820911550c7e18f8dae8bc315a42f04d6ba74252aa604cd6b181e4a2c6c38c08a5d3086403e86a6a58711f424e4831842e20c26c3c3b11b0d4a2e1df8c0ea4eb1a0c3388580a44f1714671520b822e11842c58434845308a4132512792e204d44f3401b855a18742d9801b2d51421e351858080371c8c396801a9b17284c06c8fa69a7f134410092be9923179c24847d3ad1605ba2bcc5c70b7e144226dc3650af21a220c8c191210d03ee27084dd09c61f4c5c080fb0b4e199c0e681d70cbe482c26d849b135e2e1c64880552b85136e90580fb09b6182425144db8fa6)) (q (ReplayFast.packedGroup 6 0x19d433b87f68843561469c87ee87a30f441a5c41102ee0d2c0b743d1904e34140a3434b87160e3ca79869326a21e643e682df0b4e11f4097881d041a0e2c1c794f30d2655cc0ab885685bf17ec2ef885682ff081cab9417790de143428488730a06143c40b816f071e015441484112b0a1e6436c84a108f604bc0b8416f90e6209c1c5838f110253cc42a881b07a2222c0b781fb040a20cc689814682df0e34210887502ae513c44384df085a05bc39182df044a4bcc42380c70d6605ec0bf883302ee217a0b7c7e30daa05bc1a5885f026a20cc6898147065a216a1a5c34b026a20ca1a5c34b10d10f4640d838b071e53cc42a8157289e221c3ff82032d5a1ffc1e884df085a1c8c3598885246205fc1558a0f10bd25ee2098876912b36542c0488f894211e2431c0170022218a442c833085a1ffc0bd83d10d65218e250806d10c521fe23b81c290fb083c059897a90e7572c1c048698d364dca42dc2050d2a0e3c1b58c850e7a04bc3e688538bf6169c23e4829871a0f9a413c827112a0e0441284a107160e3ca79885b111e20a4acb4849a6b63dca414c87311251d0e19d8742904f209c414881f10362034ac587d10f3a1f24346835d07160e3426e9661100e507440c861b09861bd427585650ad2104443448298a1e140c2e6838f10fa212434685b31052081ca84941d08fa04bc42984c3262246643cc86d90f9a59f40b8482990fa20cc414814704220d349c8888a909350b441b482990fa143c28185cd067620a4424883690fb143c28185cd10f9209e28785030b9a209c40f884b10fe06b2424d41d111222342619260904f143c28185cd104e20a4442881a90531a341c694e510fa50ac4144827835a211c0d681472cc2209c108834d27222122442c33b071a4fdcab4487fa8921cfc3ce887d106e5074446888909864bd243ec01d00220e3c0cb814508f921ee0ac8d66901b143c281850d0a120e2c1c785dd0bbe205ca79880c90e7104420983f110f521c62b496968fc70e2c1c785dd0bbe52921e8c0c501860f421adc33725dd0a9610093110f4213741c5838f0fc60d6c0ac82a510b121be250886290530e2c1c785dd0bbe20a2429c38b071e533cb3f887f29e6214a321c6430f2d1cc6b0c873090d3101c40948318d321714a7c442d86ae0d740d6884688570e5451d43d190ea50f442343b583d61a221d7c5e905dd0e06431838128d6096c878438187160e341c091a1076246da1c0c3810a3a14648e8438190c6005c00883b528d6095c88c8545075e01fc015838107160e3c04f8e4b0d761b14908874f0f7a0f44a5994bb238246a47fc842b085a0e5c41843b5871646ac1d891d0875f0ebc792918f10d20e2c8b6886301fa0ed48bc43af90d2218c1c58f2b01fa468c1d783bb235121b627084df086d21a6a1b886290cf1a849444865a45a12da431c38b022521763508378909f14743db4843894e3222415c52b15fd1e967d8845f23850fd633a864e854b53cc44241478f4a051c211886e82ef0d2c0c39484828f21b41c587a5071a5c144318413035a210c063856909ba051c439835d071e513c0bb881110d220ac262820109da1e543b186b307ea0e541528866902302d41f64177828e21cca2788690f4a05dc0bd817f105621741a594848fef21f420747a590de051c439869b0fee0e34a278b5907ce21a404b886d0822082c05e882b02f6131465c832b0ca618a4199885c8aff10741f84147828e50b4415442984ee0a021f8c38b071a50a20a3c14710d90a96a79884f02ae20420a3c3f1028e21c434682a5035a210c1ae838d071e137410084d126221e543ce87a5292e512a1f8c1ad10860e2c1c685650ad221bca068862828f10a4436868f028e0fc4434882d10ce06b4421835d2d4e05644084429835a210c1c5838d0186031c3fb8863083e5c121f8c86d07160e341c7857f096e501c33b81e7081e218c42e833709a2065c31b838b071a0d54adc914907e245320a3c86d04021a3c1c6838f10ca051c2bf885d02f20cdc30e9466828f219443684d10402065c00e801107160e3c434842910ce53cc4278811028e055c09b8f9f1f2e0ebc1d9964488531344100868f08524f1c9885509802200740a2838f08f9541e24e94fd093106b60d69505871a53a605b83eaa8030d0ca0054dba4721a8418154d98422518aa65c67d0529529642a94f31101523e1039628a90f005c008838b084a01b41db534591221a4c445482d89364d120d6c82d035951ee21283e6a8eb171432a482da87a0e341f39377084920a641494f3105951ae281801104455156335837ca7871a741a29665259106b60d6857110dd4d162f39636854b0e2c1c785df0bba213ca798866835b21bc3fb943d10c60a0c1c6838f10da082c20b83eb012e02f441582a510e64d14268879724e206b4a48946a854b0e341c78637054a1314a2a42a5882e082c06284ed0f361b2c9e180ed00c251d415284f50e2a1ed2a3ac38b235e0ecc8cb5345a6f251d49a2546b90ba15fc43496eb290d519e09e85b92c355156a828868a89f0e341c79504a87b15eca1e544b90ba186c2bf8868a68b21a4a0e882a8f030e543c09344a87b0e2c1c680d9081d50de00b801100d950d689483bf1cfd50b61c6942b817a0faaa14c56f080d50760c49406a83746547529413877245baa06c41d080d) (q (ReplayFast.packedGroup 6 0x315606b801e815f02bca9b41c782f64c140e381c8987333b49e94bfb8ad251725f9c9351f4e28825dbc61b09861bd43ca83d0976319f4337861297230d4c0e14b798b321484a9982bb001e08bc1114b598a5a2ec235ac6b5288d0046008932a963300449f64aff8022502257cc0111abd03d600880f48af300442bc43e180220f82507c01124b9270e0088bf2832300440c8497b80222de244ac0111a51224e0089276912300449da488d802239e2445c01126a522260089026910f00449de488580224ff2441c0112771220600896e290f3004467d487780223b0a43ac011291921ce00893de90df0044a3f48698022522a05cc0110171218e00892bc90c300449e7485f80224d1a42dc01125c91f8600887e090b300449424857802249ba42ac01123f91f5600891fe8bab00442ea401f8022007a288c0110a211ce639e87390e4e1cb43ea48538c7613d2428c4f90d5d212e6a88c550d0d211e0a48354907f08144e143b583d20ed241ec6932be50d2e2ef834a906f0d249bf48358c4e1932044c0892df91fee21d87fa9067126c99b482d8d2e4d42414c6a127dd1df6093877c84c7147c1314209841a0822413c25720ed20962f18cc0903f1a5c57c40fb81f631c240ec0fb19d5206e07d8d5a903303ec5fd481781f6369a409c0fb1b49204607d8ca6901f03ec666480d81f630e2405c0fb1b51202607d8d92900f03ec6d0480581f6368a401c01125ed20061998d4e8fff0804afb47dd840e1f723f2c5ed0fc91ff619f96728ff7141cb2d47f983f656ea3fbc32d2e590c4e98d95b68623132ca1342618622098418947f5805652aa3f9c2fd10b90b5e10893ae84c3098416b47ef8cde4efa3f1c41926491f6e09a805d02e11f5699182dc8fa70c840ed945506451e962f482fe8d670e549d6465d8d2602922bfc48527b5143e30186090d111436232845f2235142633e866f0c2113262f28536895b460c3d287da8847201473785911d9d108626484d3099e2eda1c0c20103fe07f448b41ad9b7e32820a3c33b06722912078c0f11d0e0ee48a040f187660ec474a401d802216fc2e3948a802f018c70b4011803a51ac1c080f1002e00440d6885702ae5414036880100be50fc21086d908221e6444594732c1e051c449838b85fa4c7a0d6c57f002e313ca3580f10afe0bf41c583b70e3a104425681ad0ade108c00e8147040a0e0407885090fea1fe43f981570bc21ff4416850d26b114260a3801d07020a7c02f883f02ae574c9ac41ada92203c200ed46b070203c400b8509002200740d68147048e0bf4a36806d04b9007640d838b0cba207491488130702143c00e82bd0826575caec833b065a201c4128a0f101d19761b3838b286e207438e87ef095a202a281c7df03ce1f52210c38b076d0e3e2b49694871b58546d983b91fc50e06078838105f651aa1c0c42107160e3ca79857f103a1974359838d070221da1c6c88b08420e2c1c680cf2e0a554c20895d910690e062bf881d08420e2c1c794f31106056432e83811116140c02c849d08aa0e341ca90eb21f6538488246b39106056402a888b0a070e2c1c685032ba519762bf88010afe20741c5838f29e6220c0ac842111161a5c9ae457f802e00442bf934900d915fe1c5857f0b5f43ac87a83b91ce515fe1c5857f0b5339d41d88e808aff0e2c2a4c3b3077e440a286c7fb0d2e55ba210c14701e21a841bc83410841140e208970512f512b673280f0885b17a4b79442181e2143c00e82bf06fd0fce1df903687e317a417943d18d1e4c421abc4df026e1f4a16fc5af0b524ad2152c67d093103c607884a3070105de7528eb307623b62078c0f1111a03c4413838d05be0fac04b82a510060d5c43c84170cba05dc0d6884b01860d7440f8203289e222426f838b071e218ca79805f10b203b40ab86c70d961acc3b1879b07e612b4276435785be15fc9a242df904e05dc0a380f1289e22241c697470c520fac4308097017a20dc199932682ef03c41528803103e209ca27888906ae0f44210888d0d2e0fc443c80c52d1e0b7c42593b702ee20da1f8c0f1111a1a5c40f82a51006080ca1e884b05be0fc427942df81e20a94401829f05be22321e8c0f1111a03c41e888792ad20fc620883f111210f4607882a51006223420b9568854b03c444682a507a2212c0d6956901e2224444683d1109606b498e842181e20cb443043d1850603c44138d05028e0f4414d883d1122002434d8cc687a30a944138d05028e0d4634b8b1885bf1e843a0925a854b1044414417782f61314152416f826a1522078c16f02ee0b7c41480f106a2108c20895850f321f341c5838f29e61a4c1e8815702fe04bc2ef885287a3017c3fa435182de0e2c1c7817729e60b7c41480f1082204a4211857f0fea1044349838d10a20fac0628097240503c60b782df1052108c3f7880d069603c4404434b8a7a3742078c82702de0b7c4148423082210843cd86cb0fde082c078856f273d03c63f78411104e1a6c1c68813018a0fac04b889501e10b7e1c5838f02ee53cc0b78827071a0b7c5c8948712f61a4ca27834b2b0a13ac40c84c51022201a1a5c38b0f321b641db8055103a4e8c42b42df87160e3c0bb94f302de1a4c413801d002210441a581470d3a0f4421284210f321f3416f85a708fa10b43288351028910b61c5838d071e) (ReplayFast.packedGroup 6 0x29c44953718ab217c29aec9c9026a29529adc12318594d6631995a6a6a7019c627527b894249ec2515351831607dc0918328a357004c8d5532ba2164f6a4d8d32b185907ce0f081f30205191632289b0a68f57d49c589b89d130bf474453459a4a4a626c1c6a11b05497e5de925f16454cde6d4823ea66b083c0de532b85da0b9412e53278cea0c6417a5323a4a6462298ec0392d9d4c5e07f80f703ed4c162f88688a5ef19d418c82f0a57b0d9414a921300924af295bc0490489446e009911a99f733ec913489ba80a0ea21ccd2b711360efc1cc52f5809e0e9a979c05f11bd4bbe1d58112a5cb1a6468152d3890a5bc2967c4d12a814b3614782f4a57b2fc412252b79e423c9c1dc8df2a56b11942d552b38b5611a48e3511b8016446a4b4c9690bde1442942c015248149ee243847ca2df128c7e4849c922322fc48889272bc224aa8b5c3bf077245ac8ba845922dd49e602f89a4a4ef081c45052759a7611f2937d3310cde5582930c011176149763188510a4b70d945ac927aa4634c5ca585229941e5a4290aceef1bd20efc77352038d3220d28ffc47117ed2e96092858e94872e745d284d1148547f652f84cd14ad3e86234846723193e3e5ac83a89c1b38347cc8e1707663e82706cf8f077e0ec47064f8f9c160ee47c745f18be217b428851c38aa61a224e6c9cd2b054706302860b0d1146c62318f3ca35700640b451a9827605c28d1c12d100546864a1893b0ffa232260ccc19037206d48455183abea4e2c00d51798c0e183c3444f0f9bde3c341d98f0e9e6f175443780949e4b19cc342858097d32fa45f64e3d877e38f275bc7d51d6938ee44283269c7346c4ab28ea907623ada1f9ce391e4a0fcc71d4f2587620ecc71f49f382ba27ca744c88d0c2503c60788e89226937de79b8df71e4945b65d89490a2971a64327514990aa07da88dc01512f5446624d93da921f5c5c209890ea1f719d43358612a11705a40fb4e89a2960efc74442b7856e144283bcd250a21410624683a6a06f003c616502788ee173a80cc0472e993f0608f801e9f6f4acca5c4275856209d400f4fab8faa12627cfc19109753e5ea4184bb269e19dc37f4f93941e12da7b2c19503ed3ae610b8eb89e5b23bc14d89169e570a140d18a00886b13e42a08435094a0f8a767d34f290654d2616cc2d05793b0e2c6884a896b154c1f143b5896a0ed261ec54718792b7614e82a115b93ae62a283870a36162c92487b69d67476c99a95109cf31a24326836106a939d60c78ddf8316007a6e8d6c5082a106454b4c31804630c2322c64526f136f620c8350820b21bc08240a5a7460ee405247598d26082c03087589b6704ec34b83392d35322e21c8c8a84e709cc0c793709b570fdc97c4da9809a01240fb4da78b1610ca503ca0727d2284a6d2c1b303ed368e24a81610295368601885868b5716ac6d08fab08c63e4a6d0c45708b23e722d5c5ab1f6d364e5098c9505f6442a6c1c5e92bdd34fe30e83371a7d06be0ff81ae9aff07dc448858683c7429484083bf076239644e3908a809f078c0274b5983c62d6265cc1e31971143e0f1850e9acf078c7b2408583c602126afc1e327ad35760f193cc9aaf078c6ab481583c6205269ac1e31a69136e0f184da9157078c4554cc383c6330a6adc1e31b5534ee0f18f2c9a4b078c75c4bb983c62ee268fc1e31f81340e0f190189873078c9674c2f83c636f230cc1e30c3130b60f193969833078ca1c4c0f83c65112092c1e3024921860f188609813078c9cc4bfd83c649e23e7c1e30f9d2fc60f192cc97cf078c969485983c621622c3c1e30b0d2f8e0f192148d13078c34441f783c607da323c1790c3a191a489c29b053a244a5ebc1e30366161a5d7c1e3009e0ea25a9c33d2081278e2c58ace91870d3418246f981c6363a341c00b044519feb8c813b18bd19e61428c388ce3002c9fc41e39812078c68f8c0f077e2f9c1d895391a4913a602e80a089cf02dc039444d806205120fac2e10605078e0f18c2f03c608946078bd707720ec45f841f18986278a0f1c1f104b6303c0f181f5089a0efc6bf444d981e1134a2c8baf08fa54ac1df82c71a0507d6a2c8baf08fa54ac2268c19058e2f8a0f5c8cb1186130c46241e38ce207c434181eb0b02078c12d81f504fe040c274842507d907aea9181f103c65164616867106fa07ac0df844d175e1a0c33c84e709d234ec37c8325064e546c2cc82fb057a09c400a857909cb0e9c26441f1975e19e40f8867109ce19fc2728bfd28b2356c2908223001e2d4c17f860d05ea546ca3c95329ab72ff433f81f128b255fc5d784e709ca544423e4c058a3200b41c84bfda8b22ebc27384e517fa11fc5a9852129392ff6a2c8baf180a11f427384e517fa4cbc4e5850108a52ff693a8c0f03ea13a46a78425124235741df8bfc9a9f02dc0e24c058cf2139427485210c1a088cba3800d01764db4a184bafaa6230146078baf2a72360a654c205195134e610685dd0d6934a60ac817e9a272ae42d98ab699f7171496d462388a2165c311865099db1a3c9ae4ceb853e0a845344433822e117c2194ccd879e48243db43118d7652aa0bdc17b0621071e26581c6998f34dc1d6442b8e7e1cdc2154cc18c5611247f94c71831231c2027c04f1bbd32e643081bc994f083c05a8ca1912206f2638c20f256d)))) (q (q (ReplayFast.packedGroup 6 0x183c18f92f1ab0e313a18fc36329fe2824a799525063e3e3a84fc3ed213e190ea8785a4808b0114aa643b5876a190a84fc36302ce48ac97894ff289d3d96a5183ed1e0e272c3e2849b00e6107ca878033265e01c4a8c8501008642745058b3787da00cc03880432a324cbc20f89cb0936040407c935b0c0e183c17f835f06fa0d3484582791eca5534b6a8b36a13b040407c83630bd22d9ca27900b8f160afc18d82809e0f528c23f47c5ab02128ca51954500e603743e2909f213a3c1c83d8279276e0e44a97900aab03528cac055d1a3da16649f6c12702464fb415d5581aba20c0cac055d386be2da4ab0929f068219b4a3c55d187da01cc23f8033265e01c427f80472b97107cb069430ab8b0fac8e183e2ab833d4c83482c720953d961af837106823d92adfcc81200956b67f98354ab271a64309553786be113410895ad258136deac98db72a6d56ee2cc85d2ab6f4cbc2908614a2771a7489d55b1ad1234928e1c54f23850b5e1a682d6ab5b06d465c42b5856a0bd2ad4c4b51d36340aad3c13502e1154e2a7855322f15516aa2802d00563b8a7dbc5471f6d56962bc8bb0ab33170c42c520f8d4217a49074a2394464e6c4f855958a7a2dd26dbd5931b6e11948eb530586c64c1279acf35033e3eb2420c841214d54c61369530ab1f54d44a8934eab034c645054d118c820694688557faaca0a024c5c98b154155ce0c3808eaae3011ca92556f8cea19ac3085565aaca4d3aa9cd539145955b62ef81572b89559691a9534aac7155c1f54f93887e3e4a8d3d1cb231a0ec48d3555794b614f44f351d3aa9e2aea7fed1d3049a3ff2aaac941053a2c2251bca37118e105c52a554f960e0a7449f4a999532237a554caa9157a2ad4b088970aa93218c14c55459e0600a47ab50dba1b643941d890d8aa8719d4aa0c6770a6d4d5e9ab8872aa73279c14d89fcaa6f46742339194a9374a545f854999a6e127a14bc02b2a5d0116a4d80452932033414b4529aa3214a2a98c23d0a214fde2f8888a8627284c29a8312a6b74d24039520d88aa4fda84fd06d213e0b247ae4c89821a4834644520f85f25b622d8c68d0b6107be0f7935a8eb310643ac4c8180563202613c039184d0c662d0831899170804907462f8c5e322a139c0d104e520ce0b0883297e308945f8435783f60d5aa33c33f28cd1bbe0c386ee990b081464247618a3a1d82418c34910611ec619a87b0964f17cc593552b85420d42a94c01f056f062c15b5523850a0e14295858d0e1554268c6919308ce3e526e2cdc51516235c14f8a66a8731664a1c4b67ab0e2d9aa13c179284d5416a82833b2a11548642a82f0a56b4d641aa4c27984e351a8c5c45b256a462aa84c33f1455541652c833916e528965af833f144953fe2d195c723b526a63fe89a88ff712843fd84a2a9f312840ae94f2a9cb0d24b775101a1e644041d98e7ea94b09e4b63549784de0ca215bc2b7064d523609381f68f6f53fc9d087b6a917062c98b5037a06e088a631c019031e318aa43d0e520ae0944738547f807a149c6c75479a89a272c03884a117fa2824ae68194926356b4498443b88762822a35d46b06720ccc598546b94560cb450d546594ee2ae455b8cc915010e361c68e24a8bb0ae422382baa8b34a9c746545595720cfc4f252b38b92216a51cc9ff147628e215bc271056e0c9259bc3b508f91fde3fb8b36a38f1f5424a51bd84f64a8c746518590b64eb28bdc0690baa1f54092849896331a6c58c85810ad60044284408f811e09da57dd1c7256646142d54987add22bea4a9c7d5090a014a321c1251ab913c6347864309e10e3e1c789870d1e583caef89529d833b048bd83bf23790cc62f383308f9f1a6c7929489163245b43e7801082630a14098544f820203e40fb544b8b3259e24b4c9690d11511634f8b188dbf16cc36f8742a87b1a6c32954398b2e04b218cc319057550de6d48242a85b1284251847329e54b8e18c8d5aa5c31a4c2db92e325c144ee313868882e705640b986b30da936266c4924488c311a4230913aa8535b4ca14542b844a09045f8cbd317e150a6b3a885aa81b3ad4a06541d9a6e284ca79540d942651dc1d25409a0120efc71954078382070c0188890a7fb064425c53f9a8ca277a048c0190122422a9fbc44f09592d9e1b18855003e07dc09382f4962b055ca9f438f96b62c545b3838f15c9261e4c389a4a73330bc9cc508b97fa422a9f7c4cf099a27aa2f7c5ef0a6d11262248148a7db0d840fb4c398022193a529c035187113062608a528e371c6c9f4d3e907820ef487a53e99ce60eec74045cb89fa141c2e553d7812206441f14bc58d3e18443408bc4a083013c82081f6978b1a7c3088bc527ad4f7e8a18e97077e45929ebc67517714f3e7d383a51d6a51da978d2f11a6d4f367d38d36a78f0efc72c53bfa0e2391c1df906a9f8741c4723824f1f854ef602988909e0b3c2478183b11e0905a62f38168a773355467953b78a32145484053b58be20bc29d7c5f105e949d66929274a75b156428853a39502187455c49978d261a345df498d931a27444e78cc9132d4976194862d24b905d69398174a733032405c4a4f98b213442618a4ea72f33cc42c538b8c5a0ca29b8c67526e14dfe87b8e83076644129b9c4d12c45261e4c389a112f20e3c4ce52fba5f6184c2f482469127) (q (ReplayFast.packedGroup 6 0x2cdc498896d2692128c22a88a300b2261c195955f2b5e323c0718e7304f23f62647c8d32ad223724c3c05904ba160c4988b37094228849a4896d0822228c2518455083a2cb4a1e8281209a56bc64780e32a6a39c44a89169130d41364708899209a237202cc27f04ba160c4988b37269225b445180bd07ca128c596943d20be09ec8fc8bfd2abe017c02c8e72a0bf234c46e939d11c5323eaae80e3191d3d6e06b973883075d0c0c188ba991f39cc6f7951f1ced25b698686a304ba24c4a448b372db2128c22a896d1146557cad782791fb243d47398fd3202e038ca3f496d8b064d242088b2d0d4649ac10881db261a0cac04b83e5097a25b41a7834128ca3d6c47088b3191e236a826d597119d3d6eb99805f157e1ffc4f44eb981c619e2421c5271d7101664978455148e3d6ca1a94570aba289402c87b308e6210c73b4ffd858e42aa7eccf671eb53e9601594569ecf00ac7b2c54728ad3d6e80f83bf1c693d5622e8e8e8e071c0c9504f43858a0b247b34f07828206cc027801e86df2a2c1b78a9e984348f46104ebf89962ed20f8c4d103e13ad62e085c90a2138f68218e3d20593a8e5fe8898889734ec2254d5b8ae24d5a627c2710a212ff64b2829f12bd29b6549829f14d92f9e2b88afe832b00540ca4b679f4e2d9a5c6c4a719112d9e51083a51d6a14c41794b4d9d7e2d3476983bb1d452d361e083bd231d2cde73e8afba496448a554d3830a2125b64b78973128a323c4b64195802606546d442ef8be20bba523c5190a3a44ba512c027005a381a379c195009d16b62d686f2941f132c4994a0ba7b6157e91591f70922124c299855e908748444218e7a9397023c15f49c586660cfc5a644c1884213342604147828e28924bdcf951f4a115c7d64963a90656b24a7ceaf05e9212642483aa911f2ddc2618b6a862f0b8c18b81f690934a545ac44e78af65c2a022c4e7008920c631397468f8b283c25d477d8cfa4dc2327c4fd2611178e44585ab8cda0de2294c2bf2d12356a214c941177e105c5c6431f9eaa41cc163904c83df0cfc1998b4a830f25c44c0829b134d023e091948c80e315b429b404580e20d7c022803126320fb4039944d1396546407c81012a6e2184226814b036a061c1be866d0d420c0c5b38d711a8e476c523888e80e3011401881ef011e0fb4039810101f20114018944d139601c42268043181e0c7cadb8477294e2ec4a27911b036a4cbc14084ff04ed0c7e4b1808f808a00c404781ef9396052a047c30507da01cc08080f9008a00c418f931908224d6c4e5951900e211340218c0f265e4c3c613851309fe193c23984a1141219f434086ff289e253c0478f5a80d72bec2d5846723150116a51804503de0fb425194fd093a01cc080842906be3844350837d083e01aa214c04503de0fb425189cb289a53f424e8073263214a4019932f10921f5427f850105fe1264309905f08a21a64a2781892b8e0d542144529808a07bc25189cb289a01cc019884912f60bfc5d841efa9461f14294804507da01cc08080f9063e4d6c30a956f0a120bfc1af86a10c220df45f385e30bce2e9425681ef2af22cd4550824d23063d0a0f7c1ef0efa513a3e2d35b00e614a49ea8045063e4c6493e85e90c2a142497882e1241a1bfc4c545298a520c0c5054529a94601cc32787c52ac219b401985288f8b193c0398d0526b60fb42088045063e4c6493e89cb06c601cc080805500664cbc62795190f8a14045fe8b650b1e402c25689c52af11f167fe8aa88c9f0c145054045a94601121c7c7c512dd01161f68045166e272ca268f0726b60c7c0398e11020203e402a861521f6126c7ec932f09fe140482f908b071e1a6441888350c9e0d4c0ca438f929e104440f8f65050209dc20f9303051a54e427987a10e825a4c1c74f65857a09e47b293592815417e34086730c253f660228b3713962ec4a26803312f53d961aa818928153c1e039884900892cde02280731e0e1834a268f6527aa2cda7b2c04512c701cc17f8849939651341f68033265e546442447c58f8a2512424c8550a024272022cf0712c60fb40398101008a00ccae940459e0e0fb425089cb289a258c9ad807302020c7c98c841100664cbca5195190a2613fc2808a21057a01144a788491eb609e413b90db260654e40cf8a0c9eb70a0419595691b4e3c548818fd9203e42c48989523225d0116a2683ed0066272c0808365008a25ec13c82690cfa070ca3c4da7ab2a2a42424c8491efd282e98c90fe92c70fb403993190606258ca26932f09fe572a4b1cfd508fd1f164b195b912e90c7ea26831e8eeb107c1f5953505010c7e18f803100e2011c505831f139611341f6807301f2040401880710086303c3e2835f17fa06d41be866d0d421dd418147c5863e272c22683ed00e603e4080803100e2010c607830505fe17a43bacc272b0d0c7ea51831e8c87189c25a83ea876b3d5c22b8f5a863f3d943e2807307da107c321849d063e263c240954520ce3d4c83490590f3e1d143b88da720be1214505431f9eca01cc1f687c5083e190c24e94fd063e040430782ff06be0df4035c3ed020203e49ad8033265e313c13c951914122ff403596d50769190e830831f05fe1a843ba8642863f0fb41b1909f093a059ca27831f1442442c7d394ff29e50c7e1b183ed213e12740b3944f0bd2) (ReplayFast.packedGroup 6 0x3ffc128824d1c5510f600c843d238d43be1059276985b502c616509988c6115c84c4fc7836a0512778d25b05313afe1278fc69a9737b41278ef0929b352c4a6445b88b643ba5c0c4dd09c2138c5c048499d7e212455c4ae3853a2b8a8ded2a706a9414601a814aa09741448364f53a096415c1618f52a0a33d741619050a147006415b82769bbf3a541258fe086430c84a788dde9227244c4764a61853e2982774c0e31dd12d7e5af8e929da3463476883bf239542560a594ad29953c7684a845d21452d7e0718f1c898f21149ad83bf098d2cf65af8b3ca30f0ac48f24bd7849651fa0f4c1e917ad0996126826497770624a4244498cd62eea0c6c18d08910d0e1a1938ca27715dc8c3431d8aae0c72848c35f227519861a2909084c3198413049b18cda26c24a9c00b12a53cde0348f36976f137c5db42df87060b7a81bd49f206d3a2613f91bc98731a8474440a58d2602925ebc1db17ad2eee33b92e2947b1a6461c44c796be4282260ca3d0982131a558c8d7116623741b688988957177c2554a579562131455b4a519776295c52f84c314a14d9e1bc936706ed44fe0f281ed227d5466a7d81a503463b92a87c89103812f060a18141003d2eee5e084d1098a2eeaa7dcf6f21c6068478554cb82361262a60c2bd0576049c96353bda3d247ac9de81c0a94f2ef41a88b748d0319b434054a397e20bca764c14500325482422c8451d91526e82b9069058a412aa46c23705e546fe82b906905923d4a0c2c08f057102560c280949e7f093c79f440ba3ee195c8df40d78816284c06b51e5a3ca007a9c7d38f1579287e1188a1ea91708c4439547990e6091aa26c00f287753d428394faa86b550c288473b88e61cea5adcae527362d6aa06c20b010d286650d8335067e130c50c540b86c20ae29fcc26b10054bd656483aa915722ac0dd4f039af24bd24c3c9871e054fd61b0948aa1a7544c23e4ebba61209f2501c3730d49252e86983351296565c5014ead969e325225cc4a12b9a12e20cac1950485398e1d88e629d3b3ab475d83b11d394fbeaaa8abc9d8b34dca0647f7919e234466488e2877b3b143fb83bb077a3b7a5a7d31b169d2eae5d580d501b20e9a9f6c7e12686200a7d1c0e31da53e467c88fa3077e383a9eac335067e4e0c45c4b45968a42827ffced904963ffa5a7cb4f1f4e13f4ada4f07836e3c1a3f7c2930fde0a529d7d5ab08f949ae159926aa7574d3c0499528998f19c46a38cc6a343238c45993f511ad45769d589e8a1a758944ae4fb19c0603a46f44eeb81c63baa7adcf5b11313afe9f78a4c920f241c8ae8fb10586434a401c8030525287e1488872915f468445749c5938a297c19a8a1e9437286c199972a97833afc5e047b191a2235c47187b111b938c612682511c613bb67768f5ea3fb2afc55b84d113d1290e52191fd099e134c5e04f6b969e284a483c90705920b1c85c49079ed60b147c448fb927a23ec6648906a73b476c23e538393fa0a744f345fb8d2617ea9b8c29d16013bb670a80e31dd911e623f847903070484958405780ae060a9add0792106116483e4b47967e116c5a3532f8cee4cc2984c0352c9e496408e832090474f6c9158c9488130cb44ec4407877e382206bc409080e035c41152f192fe01745344b4fa6363e9c3f08b4f05254bb601c8caf02714a8601c93ca8b3f051c13e859f00d549d61ea9294a4d753c489852618be2492ea8992b102360bd291ec24705f6090a916ce9922ce0efc8a25215a6da4ebc18051a38526079c0f691a2a41b079c0ef81ba856b532c15a4139852a1f84149867d0cee200c08f8138a40f200c90951c5a2d2052c42a811f05e90ad63f0829303da0ad4401518b867e462a3fbceab0782467213ec27d2dd21fda8dfca13047e256c024840ea31f47bc929847aa3170cd44ec4c558832237a214c4290b6650ea4cbc9970d1e2f0a2bec57d0d11034e0698c549d8b3b148df5187873a17ba8bac681092945a600694c08afb2fc42be513f812a1f522d0d41123e61684a21513190aa0bd2891c485089512e6b1084b8a237526c12144018572359c15d808f08025a22881c1a3034a4852750cd3b25952e3e749913f077e457a5afcb8f230e11648ce4b3da3ae465422e91c4908b211475084591d552cbe9168ff294b32cbc5af832d167929369fc8a9e8b3f543433483230642167cae344c794b2131c52650db953e0d4454550ab8cd254348ed4fa985765a246b34a1b94b20cd450d46818cea19f4340896893334fb415e431d81260c7413b489793324bb47d4845d1f310206040889722ea0ee48ce46838a421a0a424c4d313c91bce4248013002a1bca2d7cc09189e16ba628cc510c6619a284fc02d004e382284ec00f057d2cde90384f48b5f302455445a9ade216022a4c5af0a9216a202cc8a304ba016434f930726922cdca2294890c2616042b585791b8a24c4751813b04ba4c3c7038f71077e3dfa59bc059288a1a7ca4486130b0215ac2bc856f04ba2cdc596926b03ba4c341a7835f0a42088c746800b0b2e422e24e8f8f093141ce86c90619ce20efc872505f8ad615b4930504d952a0d4455c4fd9ab9e44cc31f912a9eb7238c46e87fd11653d660b28f5a92cb017c4b24ee38d860282610c49b24ea502a4c3cf09077e37b24b6cc210f3d039677180e51eb101662c1841104ba))) (q (ReplayFast.packedGroup 6 0x2dc668819706560beca3685f5278a554c93283472ace10c420880c90196504412a803904f2007ca5683eb021e2ca424085e72696111c307908b0aa618d42528607130e131c5a284fb0f7a148ca04460781ba340430386c901422cf442286bb077e1eb48cb8feb137640ba680c0dd2b2a2cf442283bf1d5611647f38bd720552ca61d3849d022513960258229278a107c6d780b709ca1a6422444e5809651b41148075278a107c05b953b0ce20d5412a821f2562544c13c94a51066497433b84e492d300d405a8f348863559ca9d820f27324602025c229016e3e2402580750946084cab3953b247200e433694ad1b463c0c089404b816e3e241098103019e494417b8229263a012c14bd38d0501012e1148f89016e54ecab38f1b0426040c9588121021e341422a80cf01960dcc13c8341052e32cc38e89870942012c7c78b4509024a5425284fb276e50243de85471f4a491483c87b30ee210c23ded3c72101148e29183bf2a8e396a291d04f1d86420a27dd0a7201e4294aa3907e852f08a405b8f8904260bdc682953b2ace3c6c0818255043e4ac41b982790682048498e8455052e3e5c08942978452048408780b71f12041c20882130206033c06595672a760bdc1b382490942120414b804b1f1e148c94a84a501ba13ec364c6070d923fac8ca902f17ae3a92364cd0100560e443a2874f0ee21b1421894b9207513ee9a480dd09f61b245de8b2914b6273c4cb95748d9314e415487130e321dc43de84310d9239e41df91888d93214c922903e89f725a4a9484fb0d923be42ec802b1fbd3be68099031246240f2364cef91bf61b2477f4969a08e3b7480086c9807a1b2227dc63b233a3cf48e490d72092164427d429793e619d425d80dd073238e41f9896928360a5c9524969810238e49a489689fbf008c7534f978206033cab3949f22ea012a7c4c0b70452041cab3841f04aa00e41808f89094653249e58a5702253e26114830104aa02dc083841f2ace54ec78d821f2a2619c492592611a6e295c69684a12a82195413e91469e6b03dc07f85869e3730bcaa980c917811df63be82f49da34d2452a47178e2e516c79a47179f123c6c0d091568d93545c14287168a5b14b4364499985c22662766c0cd1a9d39e676694e31cd9338e2f38ce29bf354548a84d2788fe11f42428eb2845302dc1144ba589122e924b4c63b18b1210e8af91631fbe45848a6884322a510067f88f568453041c20f8229080211fc23e83eb2a760a0412a953512d2499c37f821f10c525a6a9a95652b9a0bec92944b5833e3ca2114d53b266a12d201fc285007e08a2303c6071bf1189691d84f48c0f3bdc79c8bd71df912d6200847f096a084c1b99463080211f408180c92a76559c6bc95cd24f65712224c44907d512d6200847f0802559ca9d8255096a0d5410f827908fa181c31284a1090a1c72303c47d04aa09e4aa6821f06aa181c312c49b05f6494ca528d2726b249749c5867708a625a4264460786aa4d2418086a5001249ec9938e78896b100412a821f096a181c30788351a8233cc9cb8625184225a600c9388896b0d2420095672a7609541809541275d1006200953b2669100620095672a7612d410982f724a20df46bc828107d64d3c8ee9534896b10047cb865526925bd476881472a0a440c2668a5c88033e5c20082fb28da09e4ab781072ace54ec06e84b506aa529418392531b96520c20f83eb2a4e51fa25ad56f1a81112641a84b50c9910067cb81072ace54ec12a9349043a09e4aa684490426341417b81c506e60d046bc8401019621bc0898f8f075204b4a4f84452529112612a82792a9a087c7cb81070822559ca9d93490602550417a83eb2b3e113c09591db0cd249f4224834907b6280c4808968ab3f0cacacf55418cea0b9496d94a49f2f128c303810704aa550420f849d07d6559ca9d821d0502024ca9a95ab090a3e5aad5d6ff0932111400f55418946181c17d8255020e1274195946d0822559ca9d9349043e5504242959f80d6567aaa0c2790932494c9cb8355294a550492e539799e613249cb5595a692567a9eed1f727b948c691894b2a2eb14148ba547796b20eaa52bcd3728ee0eb244bca5713d11f6644b82510fb1561e12a827b052556069eb83eaa71b55941f54f3f9ec23cfc70152ff874e4bfc1d252e39b4e4e3497155798c7a557e2a38c1aaabb1414b6b554384fa03c2896cf471fea117c7f650afa15e0b14896553780a2007aa97d0f30a1a3df2a94cd010a2a146c8ce4b5189fa2d42a91c6810931547e2cc94c09c5f3b741268e2e8a2f340428b919d0a36466a28bc5150a2e467aa78c2c51cd5532ea658f9aa06b429476e824b20013fc67b083bf1c053aae7f8919d1d562f5c81a54cb8592467a60dc51b1835529ea92871ca44f4e94913549f83e654ec781547f87323834a1ac02907e60e647db8e38a81718f471c5129a2523dfc0d08f14908f520c423533786be54ec9289336952f29a45538a770bc22a5a9c6c53d294d4dce42f9566a5c70d4455a44d983421362877c3251a5a50d2104c20921dd471e10491c70406245a953d083058a413a7dfcfbf058a3f32265c4cb09a22ab293bc2e50c3145168a290b7058e3e1292dc0370445479612790a6a38f082487789a4a3334dccade50c59c8e396c1628e429fff466416290c49c57) (q (ReplayFast.packedGroup 6 0x9242b08a13169e09ec04085611f4e0fbc1de8c750c4a476476f91b91e7a018402d8e4a8c4b094429d8ee11d7a33346fe45619c6255421e4d1db29e65172198c6890a1e4e0207ac0bd01ea43dc5238d2f225e0d4c0cb8f1700560eec88a833101ba083c05086c50e9e0efc1c88e8308aa011444180f911550cc607a90f7225e0efc74183b1220a011c92040f581ea02f4786833124ca0d4c31b819720b213d43dd86c3014203746e180e31ce648cc26b9241084a010c0e183eb07ae4d849d283c889af2cb4a1e40f5817a291c31b819701ea3c540158969221e1b1c80f926506620d4c0e1847723d64e9404985570c4903d61a98281148e0cc493283530c6e065c37385610f6a1aac1df80f512d237bc022824904ae3bcc293853f0bea21fc25140f5866249941a993a52cba26b48f581c308ee45a407a92d50946170c42c85050d520f2426b8457221103d6932833108ee53248b480f48dcf15142a0833124ca0d4c3738455274a47ac0e186a922d2115c51383c923f6293601c8102944f289c96a91088dcf15142a084d70d530cc49328353274a47ac0e1910d08ee024c312c3c9299203d68fd924d01ea51c42a444d7948e0cc49328353274a47ac0e1847722d2135c1e483ea89af18dc0cb84a523f6135c3738102879311dc96a9315094612649d44331a4ca0d4c31b912521e20cc405e8f110386302c1e492a50c4a1d22198c0bd06621aa41a993a523d6070c24a859708ea17424f1c039295925a603f921727424e1a49acf432cde3e0a46dca21142624d246cd16925b12356b4e939e8583007c11a82c087eb19b41fa48cf89ea3d8a438c5bd138521be5a8852120ed2126ac888a0908b15a4b18482d86022204182478f8f1e0e423fad3a10fe91fc69ad90991e391ec68338f012b7e41623c3d0fb0c991cee5b394f28dcf1e440108c528d931834a1946c7a9564e84a6e46b39cda397c31e8e6e8cbb140427e8c4c8c73494ca4194228c0f0e244f145fd844a2f4cacc41699a0605a2265c745072107563478ced03aa1b9a255c68f040e13cc2558798898f0bf43e744ab8db205646fa41e9808a394a062c0c5244a1acc36341b380ea3d720bfc5970b69042eaf58ab4820b0114934410388e652b2053c35f020a25a405381030c1a0be435081050822011410992510216079c0f680cf06fa05fc24d84ca82ff084c350837d025e0d7c9a48f03152e02046828d7b06820e3c53a817f115218e455e410b808a0712081c105008a029c01c835f0942128c181873b02ce042c9288a131a6e040c92c410b81ee07a498b4105808a029c08581b309420edc2638a130072084c1af83031a6e047c92c886f1b4a04120d9c045014e00e4109835f0d420be430684ab1c9e0edc0d980150ce204140098f068367084c1af83a7019e49fc2c381b31aad12ae3508b3500e9040e022803904260d7c0a0886f12d2040a053c4ab0072084c1af80450bfa219c1be866d02260c0c0538daf0b0e496442a8d8b05e917f601c834d06be084c2c380cf0ce2011411184fd0752044a255c0390956132e1a6807489570114109835f06fa19b40898b4d0956559ca9d8d35293d12ae109835f01ee02cc52940a78282050c109835f10de040c0f480a72291120e90e84772b3511b65f18fc71aad099e2a382668857179c7d5403f8a5600fa1e4d1f122410e5e4248a4c841b08344f28ab9154e10e4265420d841a13442628aab08722aca106c9e113d610e40f840a5a692160c05288e10d3e083446c94450b0215ac57c8411165a22641cb842b069e28f21cbd3490b060294470869f288a16042b58411165a234c1cb878711c50e5e9a488dd05bf160c208882d018f1e843a09448814b160c2089349014a1604843869b11c6234c19d8c8e814b4d2446e858308222264ac287950ec61e643e686d92bda011423688d70d2617d410688d929121fc42b2856f0ae223544668a3b06ba031c9cd8393090602941cb88cf1aaa4ee439d960d11c6383446d808109862edc1e485f705be4652241c3930d26236424b927d28a2054446784830956236a236d34911ba1a4c10688d90b06104444c95830f321b643bf87cd0c0e16dcacb91a9027617f4467922b084e0efc236460788aa17d425144838d2613ac3cc87cd119e04a41dc865c8857238c46b88dd0f62585c46991f51eb508369a4842b11c22374349848311c61a6c3648581260e234c2b788cd041a21c446a4483a692237421586370906421c4698d3911c110ae9a488450d3e16042b788d5260e23342c184110856181a422c69f0b0215aca22858308222cb49a486c90f0f28f41958c8e8c0f4d2447193490d3e16042b788d5260e23342c184110c0e17844674607a692181c46994491131181e17c860689074d24471858311c2177424187378fa2562a241d34911c215bc46a856508221e1c39b84828d934d2444c928f0b06421c0ac9349116615ac2b6841111ba248c46b8eb519e5181e9a488992bda4c7c9a488dd0ae223342b788d511c61a3c43845efa80a1092291d43f284a577227dc4850bdd1396422916b1679131e24684a084534aac81a41c19bbe09441268e22820f284c762404b8096083c26380b72a760702025c0b7020e107c025822900ea19c49588833074e048405b84c70caa36bca3683eb08f2154c1f194832a85131e025822909ca) (ReplayFast.packedGroup 6 0x2f413f800104f600d405583f503de47bc3e987f30906087c04292b1023a072c12a825b0fde32cc21482470a26158c7fd4429a17244f48ad842922b1158e2b18c291c820efc8234563985240ca289c5131fd230a4816451388522d3421283e507de410c3e391b6885314741c1821b077e38a42938e3d1d8e164453a4247a18643441df8e66839719c48f787d309064d9c842864f0f8a091c214906d20c628640e58b40885344848709125203642b46dc8641191d0fd617b92c11b5e544c17441ef84fe09ec2d081ee85d30bdc2d5952083df09fc05581ef05d242bc12d8fff07ea0b1486a83bf1cd10fd676d91d685d3438c12d8b8e83df09fc13d8085015600043f98d090fa602f4958865525160fd40f782e904b64efa0f7c65503dd0fd613f80ab0002342405e80850fe6195413d87d325164ac41fa81ef938a293c22083d503de28dc4a543f5810a02ac13f80010fe6195413d87d3017a04bc945899707ea10a4a408954885309fc0558001017a4ac408e86551a121fcc04284bb08820f5433583e506f2096c6fc80eb08523a621fac8af118e59844a040018002342215ad06f20a60c24806413987ea41ea000c0ab0002095410f808504f600d409c867b2b0e4c6c97682b50fc20a54abb80bd03ce47bc2df92671d361df209cc1390156000413d827f0a260c0405e94751d75144e12a827b04fe02f492593a51d7504e6055800104b609fc723827f20e2025c1df9286800304e405e807508aa09fc13d951320ce40140e5905920c630b428e87b30f761eb43a6826700020e421fac45721250ba613f905683eb09fc32a4139810a19ec05e827b263602ac10f827f006a4ac403a813903ea4e9432a85c1243a1f8421e92f90a9107d609c827b04fe32a209cc0ab00ea4ac408e81211b5e09ec98d8283043e09fc01a87a902721f8414a921d0b82499c74d8ebb21ba455c80a8b8d21bd02ae987808504fe496c28080ab23e607d432a82e905fe0abc9c7949a85d3536c96041f5a4b6140405591f309fa0114987808504f609fc9848671048a19540fa93bf03820ba45418a79055a1acc85e83bf216d0ba602293ef0fde0bfc65441f58caa4c240228ebb0fde0ba49f781f485d34f540fad0c5254e0efc21140aba4b6144c022930f010a09ec13f82d507ea20a40fa87ef0156544c03a930908aa1954174856323a64fbc8c585b30ac1158e86292a71f7e009c1c887450dee51f421142e984fe0fd40fa80ab249619d42eb930f0caa4ac40908671105201140428035025e3e7c5c78c591f3e2e3c528958b0b661f2a055c27b04fe00d405592fd10aa19b433582f52886309a0fac0bd04fe0fd413d882924b613f441181f505d2158c27f8085000600d49588daf0ce204843f3931b19c20df40ef92130cee3342670c27b000609fc1fa882924b613f441181f505d2158c33887e70cd64c6c95881211b5e13fc042803519a33e7c1f1947a90474a7c1bc93672a2619b4b3c43f5a61e09ec13f803510460fd405e95131d910fd602283f5017a32a675d907290474c3c13f83051a1232a432a882299530c142f480bd2495208e022827b04fe02f49588ebb10660c4c0784423a0aa0b148534085817a09fc211930d104609ec00192b10ce2046c08e8ca919a247e466e82150109337620e858299a34ac408d827f261a09ec596948905e23ab4a1e89f31d764382654d2b1023a046c338827f08464c34001869f2436085473280848847208c13f80030b06522405e841d256201d43388dd50236048408e84551952421c2b6856b2a4a32f42fa82fd0af24a0428980f1010238e431e82c524861ee43df85bb0b16108c86083bf219d32f64f98112995309ec10a808523f2399458f4b4b86020c1412a91c48cf719ec411c11f0de702f4958467b8de602f433d81ad00ea4ac423c928508ea43fc411825c8efb4ac4180811b0ef91bce05e867b04fe00d46d781ad04aa04bc03a971925621bcc09083012696489cb948bd100ae5c7c40f92cf195228b2379d719035a44c469b82fb0bae4e94b94971d17a205642d99701299a0824b8f467b817a06b410f827b04fe000c33d83e527f601d423b865517a2015c157825525624c2408d84410efa0c0424d860f042a1bcc078467b835a09fc03a84770caa2f4402b82af04b61b92328c66d0cea19f41984003812e305479280030cf619cc1b2835f04f609fc32880b716962f4465e8dd71a160b1469e4cbd86c20d7c4858d4d0c7635225a5c6730cf619441b08cfd19ba33bc65e8ce10c7e0c245a54c8f86122b5a636cde10c7a376a001c6850ce6160413d827f00063f541b191ef17a60d841b28d1719fe32fc6148cde80074c3c5e9822504ba52dc0014c5386c20d94569461f89921442157cfd921d2438c31d90e682fb187c157817c816344c417a80b12acd313691a81c304f931260158c6c985b09fc13d9057200a31248334bb79eba119484d4b51a09e3d5c1639082966b04747e34b2980960c12576d6b708fd12d625a8f9a832306442284a758a8e49249224a539cea4b1a513d19915d921fe09a961e90b319b41728c2c8f6b0d341088143178202aca8745a18b42544a373c03124091b1e2f495928d7f42d486b86a91cde0efc86546a984b60112051c07d0e0e1afc91d94bd01460cdca6e462584b6012a1dec33f0676276a02dcd870102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162e1df8f8a8acf01640d6455f88c617aa203cf851f16101c001855f008a18947b7455f9f16157c7048fd51edd157e1df8f84831709a490986770315153613493ec895309c413793f684e7126c648418b84d209cc193818b043a007c1b2c23110050d8e4339289060619b405843618006189412e435f84220bfa0f9c01b027a25120f0c38115a22532001c00319be1aa400181e117da0efc5ee400383c22fb40f98097000630541af86a904fe0efc5f48be105862f321afc1f3012e000c60a827f0abe345a0f9c36506c24eec0f980dd06c607845e9824d197e30ac33c8d2e83e70d8c0f981e117da0ec492080471a4107ce5e9822506ca0d7c12e805903e606b21b1c1e117da1aa41b183bf17b10d8e35486850ce607842c08bd3050a149c5f6851907060d841b1836506be07cc629956b055a12a45e48c1117c2537c38544a983c20efc5f641e1895226b425483611a8a0d7c13e8bed095215346698ddb0a3a0d941b0934f1b3609ec622807f1a8a07840cb8969189231b422a8c0111b209da2a6c25f0952153400182808a9b097c2548d4518fa153404b8c150586343a2afcc5d058633fa2a6c4a9050112d628e87f5248912a65f684a9005633d45e9836106be09e46ed8cd30a3a26ec38487ad0d861ecca5594a929b912a613f8c448783165ca38424f8baa011210bcd95210d045673a93431551027604e82171f36045412791430586532c8648389a942003ca99409da322093c10b8f9b22860b2404e8115049e467cb0592a30c1a0c141a285cc870f496c1404217822a4a04b05809d049e450c16290c90502049e05580b32a25027608a824f2286466c13d8f29013a45dc04982171d52049c01c92810a02582c840825101c60b14864865d23e63f047f782d50076149c11586fd2a26065c7714127a3223e6c04e91770aae024c08a827b049e450c16482c32996582c86494a10c1a166436485110016003c64f8471024e50ec42c965d02924c5429b4217822a011204ed19104f63ca403f86a9022a09ec794824f2286466c10b8f9b2502582c04e81a5232d02767548f292102038c12885010046027435d86f7058a432432e91f31fde0b54a7b42179d5209ec794908101c63ca41279143033e04bc75481152336094405282c90586532cb0590c90c1a327c5c89556822b466c124825504b642047f78ea9007a149c2548115050653ba08ac54d206612a412d838904aa3fbc124824f04f604bc8a184b51e523aa4012919b0a4e00f410b8e39078245fc05086bb0dee50bc16a855f22ee0e1c03f86a7022a045c99190c88abf024c2ab83f7262a18e4ab2454d8952096c754919b04aa3fbc293803d210209246c744a9a33609547f7825b1d52420407180eb1e5245fc13d9033050a264c37d87070abd0e267cd821f07122fb42419190894f02dc00044838072183423b84830ca22d2a1c4cf9b04b63aa4840824f22862fb48cf862500023ca40718389232e19543e34389849e19547cd824f233e450c1c482c521910e2612d8ea917da18940008f292102038c1278517233e00e48cd82551fde149c8a1811f0712052c22a84a70c7e465a253c24912860bec8f985890f5e16ea1c4c11f032e093c5f6862500020a0412f825b1d52420479480e30a2e467c01c919b04aa3fbc2938217228635dc6b985f70bf2464408191890712162c8cb8b2f0c7e3b8c49b86fd0de212a42538c690ace15343d3424f84f2093c3548ea8849f093c7f7825500aa281c71c424f84fe3ca4840919b049e149c01e86f92065157e08683e522ed0c4e2af83129a934d244b84d3d814a237a69ad15f23ae18f48ea4d0180523402685ce911dae18f476a4d0987da0fac20e95349a0300940168df288c311847c645138a26144241ed1910c7a464a2ffc5ff11fa20f449c45ffa6e20a742ff4ca395ca2a5414e891c97cf42a45f38dc4987b54247d08465239d1f1e31f95b28e1b3e443868f9107821f1a184c309187906a60e7879724e206a22ffca6b158e56143cc87cd0d26328c2ef85ff025133f6078808105923832677c4710945048e9a482b925723ea40918d7899db04d419c82d299c301147014cd190ae194a4a9c01312a502161c4808499530d849a8443d801e10f25c6c5071719081e266820690b319f442c4c8f85f601121a2c3452521063e0c7949698b308248e34bbb86a62eea0dbc1b700063692616cc9f2429167e195859e9843308423f49b18cfa26c2614c0351e0d224e1078892824f049c8054ba584924e0a5c6c5011f25144e283851285af02f416b4881802235022f8c21d043e09c444382b30be222025a0c5c51a812ba6441953a9103087cb798511074222021e8c69b26721602103c20707a115462a8825c949f012c17f4a37a5c6419250cc48b1755283e85083bb20f90ef61de8a95067227aa4cbd51929f63c4c0cf8f7c90ab1a0444684a09047520c9a793fc8fc30334aa447d3819a21a23e5c353280d1f1e70b83bb1c151df628384fd29891d36920825c8de700a46b6819f000e04fa2f5cf9d0bd6386c1df8fba8d670fdca96467b8a3a36222f5c04504b63e0a2ebc249008916ae12b80448b430e746484563930a0a7c45845138bd648a2214c4772ab10fd62cb8ba4848f1f54a91421b8cee3fcc74d41ef949e2ba20e5c4d1141d021610d94d08003000409086f28003) (ReplayFast.packedGroup 6 0xc02153cc11019a0a4c12480dd04f209ec82b90e721b23c2c952874f0e320a9a5cec21f043a1894a19913096372c6ca498b9c982b0cec57b4bed97da30469a48af297db2fb47668bed0d5249bc13c8b68830306045d04beda6922d725f4c333284d2f8e20f92628a87277c54f8a8b0a862a925f0d3a50a6e3342527c0e30fad000e0018a4e8907000c24141238006048a1fac00307e92f7600195e48123000c0484b2980062ca2437c00310dd0cc600183308c4b000c312446d800611b2025c00300952f660019476862f000c18b4431800610c20c2c00303092f4e00194369157000c4554195800606525e6c00318512f260018ea08afb000c2be4bb98006448a225c00308952ebe0018c209397000c4e5408f8006023a449c0031125154e00185528a53000c2944b998006470a5cac0032b612d66001917a96a7000ca274b4b80064102597c003268926c600189b0959f000c60c4aa980064c5a503c0031f1d26ce00191c0935b000c8bc4969800636a24a6c0031afd24c60018da0921f000c5d7404f8006013a46cc00316b121860018cb88a1f000c28748598006359a40ac0031abd200e0018d5c8feb000c40a47eb800634923f3c00317711f1e0018d1e8f5f000c6bc47a7800630ba092c00302491dde00188608ed3000c3f345878006161a387c00317c51a26001868883ef000c0fb46e18dc210e44d944c1921e1064b8b44218982517c2108b9909a22e522afc4650abd1c2e00196891a751c262db85ea831b00649e485d1031a0f8a383c333080d1bee0f6974e8df3080c9b146f398aa2ad2378d4c125cd195e1ea86568da708149d946cd8102502c07846a790c64cc206dc0032992036c40a46858ce61afc1648f691c0a0efc7b6467385860b142f545f7801a17da328c255043e08742a6463f8b8616f43e9418b819a062a2fbc01927f116367d383b68ac3522c57f454389a22d4a274c49b0bce1b82211c279290d05d609a84d1067e28c464580e902e90d8e17b931e862304d419c963b18f655a40e7805508221facb68424da5d20c42116c00f05625482114cbf104b9070612e860d06c1049e9a783e5050102ae16a9252800b092402280048043332452d400580420d8c051802b0156049c002824d038208a47b282791c39070601083630156028c0e08229254a1d2491d84f50c8238aa002c1270156028c1b18021084638bc0e08e2d012e092495287450e9e1bdc36284e90ac24c3ca508e1725be003c6b680a1000a0a747d282c309ee39ac11682d523d913a695287492476490a211c021024e38b405580a306c608a495287450f5a26ec13c8e3e824f02ac1b180a30056008412880e30496108c128824b01c6049c7a381c1033e400468d92a488474004952874f0d8a52e413c8fbc824f00ac124930f20021584952874f0e921b1491d94b91f7a09e492181c081570d8c0108249015609441258931024e3d1c01c930f0ac211747fc81031fe9049e0978469225a15841458ff881570d8c01080ab1262049c70b846908be1584769828b1d95049e1248039261e158422e8ed302063b2a055c363004209241268931015637fc01c930f0ac2117471481031c4d02ae234845f0ac238a41458e2681470d8c0108249024e028c211824d015637ac234803729421582211c0a306c6049c01082491bf600dca508561094e11a470b40a381460d8e010836304a2092c7f6436380423a9c1268e24824f008412480a309d2070421180ab1bf6385c9878561024e53c2055c02109d20704124824d126237ac6ff80ab024e09ec9a480a901660d8c984970289d30084274824d04fe37aa274c27f1bf5108e05180210492108c6fd8037045252842b0827b0c7a557c71f44238146008428c824d180a37ac3a4923b04f608a49228e1c8147008412492ad04a2092c01b827f1fc24004a50827b0ac23ef431e82c50a8e3f440938c1b1e8d008612480212552150c0518f0904fe09ec01b90a51f86403ca5085470bee108c31e812718363cfa051c543214a16347e1802104924aa405192a50e9e1d2436986c5247613a479f930f248617da274c6f3033e13a22c6c54300424aa405190a5004e09e47b2900e8a8700841df92a88517165c8ff40a388aa008449885431e7e11a422f85f70ed2028c14545438042092401c930f0bee11743b4810305173afc84b4021849224c4724858d1cb64c3c79f802108aa117c7298e510147165c5fb40219cb2395c1248e1f0b1a396ca5080371a9600849878f3f1c92028c7e182791eca38ca051c2491c924a943a786c50da61d1437b87492942008400785190a4e067c05186f31ada0284101800500f20b0c72191ed05aa08b47d2854305161c3c36683bb01e516362d3863f1e7e392472c858d1bda09ec13f8e332af23f0a2c6ce1f1cae396472484690706149c95287450b1a2b3c719827905923f0a2c6ce591c924a943a2874924761a1472884f90b1a1ddc7218fc323b609e4183929b1c6518fe1248e571c9217dc01c86511cb219cc6a592a50e8a1d2491d863f0d0b395c70f85270c0e38cc13c92431f8519ce13f812721891946724845d0c7f394c0818e508bef396c8f28fcc8b1709bc00f44a984aa19741114235910e08d42544407880e3e12132c7ad0dee0992203c58b1c123e2c1d88f870066011c203806c8b77144413b862d2145)) (q (ReplayFast.packedGroup 6 0xf3416e8391005e022c6198d6908ce0004633408b805e0e441e682dd08c60d2c0008c40805f116401780270e32022c16e84c7076648443b8841b07ca1e3c6cf83d304f63362263c459005e009c16e851f0995116604583cd05ba30cc6bb84c71ad100be04583cd05ba00bc6198d771ad21164263cbc707ca356222cc02f17de35a41e68c3307220b7423384591aca319c26a8d60805f0e4416e84c7005e118c22e834b0ee6301c6d684d5a8421b9c0218041036d00be2638391005e13540008c7889ab374c045802d049e1ee2017c4c705ba135401686b118260b7401686b10722377401782dd005a1ac41d893851b191356263839101160b7436a800118ee320c3b784d50f1a31cc90883b1079631ac36d8c6e8dab000463f44c785ba0e441e68c4b18822f2c23184d50ede1c643c6802d0ea21ea461187830a950e461c886d5098e1c8c05b83cd1896311c16e84d50762152a391c08b079a310407e8c068dab0e4404583cd00aa1b546198c6701fe03dc01a95530b0d1b561e682dd0daa1c8c403846308ba0d2c6208dad006a040a403c02701160b7438c824f0d621ee61f28d988d63147c3584723804e022c16e87730e32093c1f28d968dab320c6e3808b079a312c01a80f700aa1b546da955324091b5616e8dd308c6009c28f86d487231c8c02a9349072234740258ce71ade13741288ab48723009416e812f0696147c26f83910e8a1dc41d9920b0f1e0efc6ee478f85ba147c1c8874b0f22022c127876f1b5a36646c286db1b751c8e097808b05ba131c1a5802d0e3203f4609824f07ca2fe238cc2dd0a3e0f346258c410d631e3c3b744c781160f3461980fd17dd111e013802d179d093ea9e83ca81170b74405851b079a20344098447103613543b788070f1a1e44908874b07960e449178809004e03ec045881900020484127444785ba118c40d43cd85ba0f3440588130c76131c40d43cd85ba1ac428d84470e4600ac88b83910e961e443b78dad05ba1ac422387230056146c1c8874b0f221dbc1e68d990e3236ea391c2dd0d62213c3918d59088e1ac404b82dd1ad21dbc3c687910ea21ee46a88cc510be0f54455c4e309ba2e0421c8b7a90bf024c2ab84df09ba54d498a841f1aa624cc3c18c9d13821ea402f8bee909f358426a8d688e470b7439186b08f2710745d947238a36138c666444785ba111c39187731ad11e0e27184e12b911c8e22382dd0d62025c6b4802b222e36b46b483eb0e331b6c6c283b11b9d111e22a82dd08c611642338719088e358238cc4631ac9111e04b84471aa61b6c1f5444798ce048422383b91add1ac66bb8dc705ba147c30c8d8d0d6236d424286db1b3e0f3422a849c8db712141fb8b808d630b7422e841b0d621d2c1318dd28dab53b420d4619876237722c2cd6f07722fba263c4df09ba098c23189aa879b0f3491b94b2888f4a0c5f743d196ce044a1a5c46308d231e216fcceb151e0a7456f42cb85960f2a16ecde305ba305c1df8d7c85bb011412d8d3285b30f3c165d209109d092e980925105fd089e02783a68317262c8548283031506c614981290362399485441b1852604a435081b1260e29020d8c075008a0d9c4cf829302524f040d8931f044e0dfc9078b791b05089e09a81fb044e381c02e80eb14fe2a94adc8a9e844f241447c892b124e1344a0741b186ce267c09a8075008a0be40d8805f11ae241447c824b06660ab416595a305b106c609a8bcf044e06c446b4227844e00120d8c13514fe06c45394227a3ee3832094c8eb025225f416e82df14ce3714022805d000a1a8491c89f500ea04d41138e0685bf0b74149834b15b6317c16f8af107a2160c4fa84112bb10b7e5788af705ba0a4c1a58c5f15b60b7c4be434b85ba0a4c475897d02521a8491c82fd13ea4c7c578817515ed0b7614988eb15e21064578834b15b60a4c475897d0252017c0ea8af715e6131c0398e53052604a457888eb12fa017c0ea8af706962b6c2238af3098e01ccac1865b040653f42c28ac302ae50fc36a86db0e461b2c16e922515ce15bc30c82ad1599161617c8e44888f017c10187990f361b64365940286970a4c4758dbd15e10a9e2d981350bd504a657a897d052623ac02f8203054e2b9c20a8af115e6128c1a5869309e637940948a670f321e846ca8ac30f061d04aed8aef24fa2d9c9cf82f715ee1d0c56d42a795e61074153434b95ea2bc414988eb0eb20e4c1a58ac30a7a0184105869312fa128c911927d15dd0a9e5788793052623ac20c8adb2ad22b6c2b7858518290a4e9a4818b15e507060b0885e83170704066818b008a554c5f69349016e498ca9d841f188626e45cd8b7d2d9a5622117c9b7026a28fa0e0c0cd03160114aa98bed26920d9c9be418b98222fb41b381c1065608bc195818b26925c0a117c0cd041e21f40598ae91155070660881c1045e095c43e422f8382095c03a8c11038208c41178233054e03345f68367043e087412a8869052618fc05b80cd043e21a42cc8595043a559ca9d9439294a287c14042938c2a2ec424e933128f209ec5f1844683830a9c60880cd05261c6413c81c12de91c6637f8719280a17dc2ea80cd093a111c10f88688e3319bc33e825b0c2d0a9e5f6836718220a9c112822f0602095c38c93e92ad11c6658d89b6854f2fb460882a70dfe19f42fb8367173a) (q (ReplayFast.packedGroup 6 0xb941a482bf16ce53e21e5c34919550ed65f88242831b00641f195a909fe06321c8c87907ae4c1213ac82d0a6e09d4288434b801a3722012c02527c9038601280e085bb00943d141d9804a0762165c0250de909ce32586490d11096693683ea849f22244d940fb849e03d49328fd50a4209641a980fb0072000465794af050247ec049855707c61fa498a93a523d647a4a02853700a6215c9d5425981f6093c00083ea849f02f45c841d79f8254820e9c04704b9073634c8786833f4be4778413f894603da08cc3f70e39045e1df8e4281f702d407d40ff968e0ed459f40fb81f646041a991e881f70114033820f0f9503dea848c3d0abe3eb2045c69f0b8621c2018c24100b100be170942a804b009468e802f077e00c201ad32b1d5900c601a8030805f00c40178035902e00d41f28c7f1b3a00b46ee8dcf08ca093a017c031005e20141f28d970596371a017c08b005e03dc5fa881917aa15fc01a8bff18ea111c5e7845f17f2093c60940f7805e16ac0188811196a0f941658ca4805f00c407b827b005d03de018881d19f200d41f28c5719d200b4127846519e100be018802f101e33641f282cb199500be01884df050a00bc40583e51912367a017c51904ca477a012c02f0a4200c413f80370b4e199c0e681d70cbe3f54a508c93049209ec0128c03181a2f7c5f580f717aa2f6c609828b0906149c36887130f561ecc28a854717fe2f3c5f794d30a7e156c22f8117005a570c19e813e804b03ec018802f006e324c290827f09be1384012845501fe35bc6b2828b17ee1b242c48d61022e10dc3bd86b7023232341618c96823300c4017827b006e5284124803d0a4e339ca8b8cc481ff009407d802f08be0efc6e0828b1b61009601280fb81f600d407f83bf18fd03ee0178521100a120c07d40ff806a319a012c0251ade00c4017827b006e324c6b28c9d19ce331414589931ac21bf43bc9112804b009401883bf102e3774127825881ef00c40178037192609ec5ea8bdf17b609946094035806200d400080ff01ee02cc2c3408b8696074c018811901fa09cc0458d5905ba067a045c1d30062046407e8273076236741e5875d0ea61e0c0454119823216121a5c6191aed09ce01883e503a509661f28d9c83a7206c1d88816833f1e0c64e8d6f07721ea45f7411987660ec4606408b8f5232c2018c4df09ba09cc1ec83cd00620fb41a5808b09c6137c27084dd083a28d41e9825902324a947d2874509f21dc42178c73034236b208cc25909c613741e683d907da107451a83d3033e00c41a5802f0b4e198c0e981cd0cbe04645c4961b09a6117c6d64119a90600bc31b84f527e61ecc09e8c5b0ee20464639425986960f6427183ed083a13741e68a35033e2e0401888ab18c20f745c4869b0692476c59c813d18b64c1c63f82ad07220efc58b8c6b179e17cc0b38259020d0f7627184dd079a28d433181d3039a197ca3343d987b20fb427184dd083e2e121ecc3ed084a0f541f5419f8062022c0cf81a518f10f4e018808b190606846e943cd87da0f3420e84df09ba0fac1ea8bb2879b137c26e84e3170606245c08031005e169c33381cd038606f4195821116aa0f3421c847b0936539c5c343cd89ba138c26f8b83031200c40de821116aa26bc0e1832b03ae197c64284dd09c62dec09d89ae806300c41f5427389c62e0c3c983ec806309cc097802f09c6137c26e841b07a62e0c1e68b17006226bc1ec85e7299201d41d48de7031235d40a4869902422052018c4dd07a6138c1e68b1709be2e0c1ee841b005e00c42148d23072234aa018c4e309ba0d2c4d7812f07b2179c6c08601076600c460143d989ba138c5c3802f0b4e073432f967e879b106c1e6802f22160f64214927c87b3106c1e983cd27990f4e20d83ed005e137c26e83f707a60f5496a94f316410f4e01783d307aa4b521e9c3ed07ee106c09783d307da0fdc20d827307b253f424c80390fa90f4e01785a709be073432f84dd09223244249867503ca12ec22c4273825e0fb401785a709be073432f84dd08ea11dc20d922b07a60fdc1398491092619d40f284bb164211665da967f13810f4e1e984e309ba2e121e9c3d30837487c91043d389ba138c1f6841d005e11d426f8b8329062ce4317847724562c5c1e98681165a1b821e9c02f09c613742e385c9170e33245c443cd87a60f341a593cb006237741df8c12879b0f341e9c02f1ae247bc26f84e109ba11d423b948324562e9a1e6c3ed005e35c48f784df09c213741e6948323c20fdca798ba6879b00bc1a5808b1ae20c1c08f802b25aa53fc25983d507ba0f340ef877700ea065c8f48c9b0eb62f6c1df8cd4879b01d401793cb006253fc8f785992596059c0fb83ed09c613740dc9485135e109448f805f287a300c6988be487230ec41a5cd6f265a35646bb8d651036022c673834b17de0ee407182511aa60fdc63a86db193a00f4293867929de33141418ece869700bc2908cd71a39022e0458c328233164408c886c8117311c1d8880d187e0d2c5e58c4b005e022c60e8477059630dc62084e3186a152c02383f708ae50849a48b7c86970efc623408b989630cc016808b08aa00bc3cf87450ee2444c61d8471187d022e623808b186a0ec461942dd8eaa1d7c1e5408b987e310427084dd1866119460287450ee2444c87e8c3a805f) (ReplayFast.packedGroup 6 0x4944ab38105082234149a4859905f2092c2da860d000a029c1c78359224e10442f58e0d074e126c1cb961d0b950d661a08d05069a0e3c19583588b9729ec2dc8a728b6b0dcc1a08d05269216d42f38cbb1b960ea4503870b0c2235d427486348b6b163c2d4d2ff022516662c78303020e166488d960d0225166669b951c8b2334149a482fd0c4a546c9b692990b2a2e541b996d68b1f4d4c0224105a6d204121accd0513ca2a049d18a7703f60d640bc858502ae353c39980bf03b1048e09180cd03090d6e30e86ed06b516160bc94188abf284c4ad840c8813011c2044441888221922aac599031a174a0a6c1210b2e05322a8c52124b5152e39586a920b914c6251806e8a1b01d468a810e8a0701d408744fbab2e2caa271c88301fa1e12270c5cf081501be037911121e101be8928afb1cfa01bc78880fd04fe0f9413d800121e243844979121021e1904016846512d901be89290f10056448403780dd1a2219ec923406f95f639f401987a921fe011c3a6806e88b754bc286845a89bf195c21241b5836a06e40fb44ddabea01d420340178a7a005a26ac3b50009134e62f971d0cfe1c22265c60f1405131e00a858e8927083c650415f82be4dca246c96712be25ac2f08960884735ac922410f9ee23dfc2468ee508463ddc1df8e07021e0112246cf7108463ddc7bf83bf1c0e03f41d890191ee5108e7b883bb1efd043e7b8802b1f023dfc12b803307623dec7b980472ae2108c1fb86b31efa0e9c28284fb090212349eb8f7916a6115c91992a528ae007c3a284f9021e32b2211cf711efe3e04015825707623dccab880471ef614547ba82d929c21edc1f7845501ba1094a9683a7273e524427d85cb1041102e2dc85ea871349dc9e1424587261d62120c60504e616f42e18862836309240d88d8306fe20a41a083888363124c1248005081609040d8834f0d422fc41a092748363124c0028249048215dc350885d17e213f42059239098e0f5481b822325024c04281800f05064a5432a85c50c461df48c1897b0361090612480050926102c3509239008a0914120800b002a19c4141857b2636108c1ea8c93175e200c03581b088470de41958422898f124c350921a896f090400244938d4209242499445000a160498382410ad6360c1bf8521002215e4add44938492124c002804504963e9cac6424b85f2219c13f824a89271a842498249008a16340024493aac21092241d67908cf15e421740c582b2080c02f80c4882b50a49cf40c5882a0312223c2df1e5a2372218d23b10a5053601c8e8d01f605321eec57b169e271c2a841c1816a10c20b2d56702ca070200dc0ad017602f400d84470d3e1604284916d07ba4d242338073288a2cb42b58881090609ec13f84931b06494c34280f089270bfc07883bd04fa59dc002448388564b0a233d34908ce00040408e0d059209fc078446784b645b2223d349288a2cb434f85810ad62204a4480ad017602f41f2801b0af2111c306860102264a14a6b84b70842469a223d4450d3e16042b58579165a2204a4480ad0176006ca85849d085610f62cb8e8c885f16647464147976e41ea051c2551425006e20e8467002a004c00d9051179a19c200dc447085e183420e8467002a002c9a490191f4e10f4242849b00d6028c13f801a81474d24208809705f60be40518be721b5006e32a806b07ca104404b80a3165a12dc00d80bd0caa051c210884280370bf49c9801b14e62a7c1cb887f2c3910f620e869f0b5110be21e808b0d3e10bc746869f085e171c4e144678d3e11666f38580888f10747d393492032016221ec41d178910de33a85e717b110be3f585970ade16d220dc531074610f400f44098082103a0e9d34903a61d321eed349000107ae0c68c9e81cb03940758ee8839707ac0e58937098a24f21ecc49907fe1bea1e9cb71053e24ea1e5c51f11390c6e53682a115c50b8e17189db066629f2171c339081109d6290827485632d4c07c8101110a272a13ac18d0b320b8c0ed81dd04ea18a415f8c1f00321f842aa82b115520a0213ac2750563335c9e24275831a0c6c1e586530b3206349d8869923ce1f8418082b10cde19b434582e303b607745a98aa90822077c0fc80fb07b2162c13a83d304e214441d184a087b306349d88699043a0c121e9c3052a260c0415891e70b32169c2c58275072609c42f8851107461c5c76884f30f321e543e687631472021c2fd8a3313ee19949a643cb86360b8c0ed81dd1552166460f87e127750c6e17181db03ba2aa40c6828085c716640c683cb2ba2272c171862903ee0c6c1e980b72a750f4e71d8044879702dc0658599031a4ec41408cd7079618a4138851107a61a6430688d902250f4e1808305043a221a1e5c18d050216649dd87e1019a26621c8c019056209da0c6c64907222d042e1827f0b32192c1e58d0310f20d240c683ea8723166429085d107220d246b894e4879b12845a0849c872309fc1c893490796192c324859907da107c1f583cd0b8617a4681860d27525a645cc857d14410f3632583cb0b32128425185f31aaa17241398b9913a50e462908390831b192c2cc82bf27e606321c8c27f07da0fac32586490b320f2c1c883cd1a06216c21243cd8b3209fc1f5878b0ba211c40a483cd0fd200641a49532879b166413f83eb0c92192c1e5839104e6)))) (q (q (ReplayFast.packedGroup 6 0x25c409d81c111be2ad43479480826f2af408580fb12e22a844f38137152236cc55a4137957a0d3c09b81db01f6279c0858aa112e2070446f84dd06662a0c62192c914d60d7406181ab105229e4929815706ae052455741ab8356026209bcabd01f6279c0858aa1156a133c34e8971026e07041bd81ab01320be426e8a79066658745418a990c52093c33041ab957a03ec4f3810b15422ad44b881c10d26197c9d3410b956a042c55e82d703561c2216bc97113ce0b5c5488ab502162af40e0833b0de655ea16bc21105ae4b1454142d7835602640858abd0b662ad40e088df0416187419a92bf09860b5c55741ab82162af455a8353152206ac4f382d7017a08441a6834323d647a4557882f1506199c2618a79066a42ea0d5c3531522042c55e8ab50382237c0cb84d103564de43cd86cb0dea56e45418341278229ac4b8912701861fe4203809725a22d7c37c46f582160cfc55e4353956a042c55e868f0382237c105833b0f821cfc3ce946e83570704379410b956a1bec548810b0b8a1a640e0870506560d4c1a489e7150605e43798835155e13140d592730de91c16a3a810a8df7042c1a79474821725c455a80990216070446f865f28de1e6436c97332b4e520404b89e7025e2e420ecc1d90e6507060e08a91156a1c144f386fb157a195c3508709acc20262382c1c115220d340e08a9116d207040538a908df707046828a9083831bec0e08aa08dfb083c0f380c9019602e237dcab51a9236ccb0b89e701f62af20e0cd49156a1a5c02283110382279a0d5c9e703fe449c0d546f583fe1314a7546ed8016004c11d888a8bb74dac51643b7876e1aa42ed46e795a60a7c48445e38a160acc13b413f88aa04fa151c8ad0832272201fc0330b56011412d929f007e048c3f9837900da48cc33686710bc601bc2508a0924a61b6a01fc6e706ce16ac022825b04fe09e4151800500661bb401f90208ddb096c834403f8a8e1bb403680471fb63c64883807d007d1bb61b380dd05521c4c1328fda8547001485390031e7a412414289bb00fa151c382803f0e2a46cc151804701ba4902204c06d08121092373c04504b644ca0c8c1f7024a06420c3d349030e04d4a9c41b5836a19c2263c3a5074e141c26343cd879a1b9c99043cd8cea122c1e646e781f64b6c9d284770dce172422a854908224d2407e88550a820cac3768a552ad228b2376c10f22521bb487981a11e191bb61d8802d28ae4412373c66d0cad12a6254800b28991b8670b80e31ddd1b6e49a946083e721fc0f946d5916627544f089d7108a2772368cd95273d1b2643a827288df0efc23746b78a8e52ec13287b28d5b31d41cc42dd8f9a0b7205ac0b500011a2600d85828d030b247a8467b8ce60c7a333cc0f030919961fb83ea8463007c1188afe8b0b0ccc2c2417b867e05ea1b2c00b06c9198e015867a85271714901422d803208b2102c2052e1d08062388200829b11d40a64129852604a22f6c21914e90fd61958c4c83ab10640ea416982d21a22106c20d072d0e26109933681230234048433d95ba244a19bc5ed24d508060f683f481af0f5406b41a99ba22a5a0b0cbdd019e0584449820f10c2321a062c6bf282217aa04dc97511c62a740628aaa81332adc55d82010cce27a40d48a8501322afc351809b2b71080604c8abf03522a1433389e9066e2a4c35b8aba8353199c04c91fd157e27a410081a915262aec9a488e106361a020d4c3410cce026409188e112e62afc34781a88403026455f866723fa27a49e0826915262aec19e934911c24c6c54d8417264a19944b9409995760264549869712e64d2447086670353198ca4040998d36026c3338831112e0d3c986863713d2080427680990f2e49c40a9897306062fa41c48a8482a75a742e092b281374d244708411082e486454d409992e6199c4f48aa3026e4d244708201107620e427688a903521e640a981550132026c36c86ad02e248ec03a80e3119d199e3338aba8353133c49181a909d91ade55b934911c21ac620c95688d034d24470833d0fc5199e55b934911c2229454980fb157e1a44a3787a10e8251244b9466581ba45542b8883715764d244708abf13d205d455b466392e604d44f4465fa5e625c232bc0a72ac118f600084068c5f068421141398272426a2fec5fd2b25188e20c8b6e8c331094490854a8bf7529c39442e785ce0a3c0fb45f183da4b322f0d3db0225172e39a876c8b6b32540894513843e144a2ccc15701c1164620f95348a53398c735443780ea03ec600437d894201ba1accffd21f10b960538e10854b1a649ed84370bfa3f220e2c5c5039906fe095847c8247029c5b441058faa007c069839f054a103a058c9c51436252c3ee8333067e266a053c213016e336c2c781c52a76494406580c90b22048c1be88670cd60c0c053800504860b84aae40a7816e336c082858f2a7649440e280c90b22048c433830304260df43358127064a0b8405b858f038a336ca9d925101921644109812306fa19b443383030162341405381bf2a364d2489384071f7217ac31e8abc8497384c7ca83bf1f5d049e09383ea8247163ca9d9251038a03242c880cb2ace084c9a4834106e60d341ac824b02460b9429482f9001e088c27e890f19790d6628284ff0486243c9408005224e3832125c34d06e60d042c781c50196) (ReplayFast.packedGroup 6 0x5b4047812501fa0a5c79b818503ca10b20c8c03f003a18548b78699093a43ec022946d00ce01a407e80f9020232840b6819100d611ba0c8c4890b4606420b6c045003a05b436d4201808a040407c8cc30baa007487d8bb1024a2214194829716a60acc17583df02ce341c10f861e807f0404100820506ee0d0420f837d0562517407c8101008a01a494f8587021e049400e83592b8216ac01f922f058e1d1485890b3202209947e7420585de11b41b682ef0402107c02a934906fa0ac42488b230da61b6439e8343040a2ef21a1c12501fa0d0a248c2ef08db049407e84112ad20d0e195828085df080420f841126922dd44d38b6f2b2e0df458882b196ce0114033927d2216059c3fd82b085a304d45154297824a011407e80f9020222146548f36848f09e432a4201808a00743124125808a019c08080f901fa01a420f83eb024a54d431584b31046087c3e9401d8b560072092c41f07d6024ca9a801f024a3e7a00ec01d052e0114033806901fa4a642cb85951f3e1dd407c804500d209e40338297003a4a642cb85951f3e14842c9825b2a364db4177864f01fa04049a4820105a2409c2498343048e01dc0f7804504b6007414b85cf08aa03f42369197235e0ec48ea446d81ba3c4c1d6cdcd21e50d0e35983ea85a3124424a86b3227d0806250846d142d05b61aa88852949007607e83eb008a01a407c8101003a1fd407e842b00ce124c14b8d750c0651b4359816d06aa22145a982012906107ca9a945882db011407e80f902020a040498b590939007602280f9003a03f414b842b07d6107c03480670c12180c5cc93d716a605442bc83c7068651b423b8493051a11c42088055269216ac26486771f3e54d4140832b099a05b452a881f09e61e543b18a2326aa4d241d6416d808a51b4215860d01fa0a5c1f5841f00d2019c304860317324f5c5a9849b0af20d0c26484710cee3e7c3f491ab075e0aaca9a8151078e11dc249828d0b4e104402a84d312aa04d4168941502d9134e2699349026a0eb2269cfb51e9e3d1435b8fb2899b0a5c022842b08ee03f40338069092611c433b8f9f06864d240f7894888df4d2400b446b948e312214bc297008a096c07d85c501f20404498934905c9049e3148649024d0a5e354841f008a019c23585c10b9203e4434810101fa01a423782970c961924503827908aa03ec498810f099a002413983cd21fd1336780906303421ec214bc0fd052d11be0f589cb011e162c140446b894610ae022825b00dd0db69a489c88687107c022806701f204041d48b4b083e011407e804700d21414ac0420788aa01d407d8bd1040e5ca40ac953f2e3d081e103845500ea03ec5e8803913c645a49e5842b1b265c7c69b8b152ad5081e62c845500ea03ec5e8971d0d1a00e49e5813b0b625904ab5972922162c7c69b41e182760d0c5e880fb0bb60784103971d0b6e5c7c970971f2e02133c23793a6840f11541b6820708d601aa1b6c34317a203ec2ed836d2e3d11ae09d846a868704ec2dc85eb08aa0d0cb8f84cd1f5a11ae306810e840f5c7c213867f18be5c641038bd101f607842ed8c5f2e3236cc267846b09da188c48c446b98be03ec2ed84cf13c6109c33f97190f321e5c3bf927108d62fa42d3845b09a6131e31483492295081e26685b92bfe081a22dc6e71665102e09d840a846b0bc4855823523b510368a286730d7e0b247b4435380ea0d4a202c1c302864ef21d6c95913a227243228980872f2e641f5434b82765aea19cc45b021d07264ed829d117506be20f83e2830302dc2124161911209ca00bc181021605845d083ad13724d1c03a85d7002d05861d6818102160584494839713724d1c03a805d19c106060d78b5d069607245d0818117464c7c5cd82f71372565c58e4181839218dc0c041c9835e2d741a583ad14820e2c3f98ba317360d04adc8b3a83030eb40c085cf00ea4d1c2f541af835e2e84202873d0db226e40b08929075a4d1cb6541af875a06bc5d1831113720eb452082fb00ea4d1c58e833906d6101c1a48b3a835f0eb452081c90e7a1b644dc81611252017c20682fb163a055c0d7440d875a0c42202c695075a5a4c52043ad875a26e21d9c49d00dd0eb60b083ad16ba24a407d8ba30d22512439f879d28de2e6a1d6cb9b042203ec5d1834b02c224a4347834d1af626e42518ba100be12acb9994812c262e4c04b812f163a48ac98185cf23b6241a1a5cb9b02c21064494431180ea0b969a3810e82c30584682812317460d3452082e5173659845d0416193722d740b08b9706222e8c5cd869701f62904262955a862305845cb8b5d13720ceca24873f0dd605ec520965716fa56245cd416182c229045ae89b917361a5c1884161816e2d744dc820f18e206245dd9485068e04bc5d18a5906965324a24873d0db22e6c43d83ad2ad22e4c5be841102c10eb6ac489b886d705e40ff833902ae0ab439c836b0cb2196c3988584872f06c40c5437b969e0eda1abc485098d0d4e5b281f30bd50d0e31b84e0847f08fc024855e85af14a41d983bf2199013e02784050759093e66b8c8f09fa30920e0c40d07ca103a0d5c1ab029207ca0d5c10b029201140d5858300360e5c9a48eed156106ae0a4810b0b064d24039860d072e006c77691a0829322940854137801617ea012c1570049042e09b810b1542)) (q (ReplayFast.packedGroup 6 0x1ae09380b7003a54ec05480a70a2201ac2cb87c50b2246f4140406b824e02dc288801d2a7602a4053806b24ce1644140835524ba58d4869406b824e02dc035415f899626b41fc857c80d701d400e953b0152029c0af828106aa01ac92e415f8a220074a9d80a9014e09e40b1827d02bd058e03a862d064a01aeb1a948300d5057e03a80a7080e048cb468d14824f007405b953b0152029c20893490a0a13fc285812707d62e642ab86a50c16183c353804b24aa088c940800b240203dc91e8151800a150a093c0b707d602dc28581270c620074a9d8d2d27a25bec0549349014e2e64352854f083e0f6c054801d02a2300428783d1231d0546035847f033211f2035d3490cd201ac00b41278a1613fc09387d30a0a02dc00e953b2ace02a4053815105020d541079553037a1e9c37e8d471d1a1da41b04151816e558a093c4ff250213fc05b80a9014e00740b68223024e0d541f585570501049e007800b0a1613fc282801d016e54ecab382711a5a1a9c9f082bc81eb0b444d240a98152058c07a860d003a05440899349024e14b4a7441278152058c07a8151136602dc093415182c603d42de85c30152029c31f86a710c6054417f40f5814e02a4182830102c609d400e80f502be5a1a07ac0a70152058c1808275003a17cc2508113083e4f3a054c0f502ca02a41e6806e815305a406680a901ea058c00e81650b82172436488752a920e1c0a891f70a9105a605480a701ea058c0c0827302d2061c102850282d303d40b181850b9205a20c2c0a7082206141a8850c82d302a4053816902c6007420893492502043c05b899700de4b8c238912f1e2a43d488e8e810216018c94b418182d202a407a8163045e0604102c0a7030e043c23b806e8303081400e934903020fac296871c845f4d2420f95e282d303d40b185c502cb4d2418840a982c605a405486990b8a185c24e801d02ca058c054863f0b8a170c34c81692692185c12e821d045e126420f8181046a091eb5f8258846b09cc1988281046a31449c6422f9f4e0ff41cf839d0549084e0b28496815305a400e816304ba148410e81cd02ca02a463a8fa707fa0e746b1822f092a128c1f582131d6908be29085970a220fac109c27b0ab102a60b280a919de12620b2c01d02c902a600e8497015218020e6c4a10bc105a63368163003a107c0e686030bce05a20e6c41f003a058c2c9825d1f4e14842e883cd0225058e20f82130c6e029c00e8411269203740e680b724ca1954195824702c62ca411795691b4d091e053821324ca0074208865506560a245948699106a5a349a484ee839b091c32a83490656007402581cd01ea084c0538411269206041be8bf328ba0994144d5690a19099600e804b039a0df407a863701ba0a2423c810f08fa12146808f0f175a4dfc28d85d9058e4042109c637003a4d2407d8213030a107c05b81630caa0df41a48bf304ca0a24087847d08fe1214787964d22010a2600e80b72ace4b6c1f581630072051457689f318ea0972132c0a7003a4d2406e822f1b4e555c4e48b4306d62c8a117c5171d023c5489780230bb209e480f4213a692272405380fb003a2ca4263946b0096058c0918075080e4d2408585eb016e007431b80dd00c637a470c8e0b0056146c2ec82791c01058e1498699083e02dc2248cf3003236bc5d7415f82c6057a102c01d07fa15220c2c075021e048e1a5822e815302a4ab340a7816e029c091801d0a91048e109801d2ace54ec3d7812326920612100cb671929048e00282490426007405381230cae19b413f95672a7649441c482f117a613f42838341213a088a0eccfa70a91066e65991190e39066624d95108323129456a81f1098a27aa0c2cfa702fb0974085416d841e554c05981e7037905a608992af0fcd0546a9886fe826301f42a3855d084617b43d9819903361eb4974826727a604440be828903b104962f18c4f057d03f630a847317623f245e4408fa632284c2b340698b060fb413d83b7169e152c8bf80fd049245f4047806906ce43b412d825505fa0bdc74f8fe5020240a413d8f2301c622b449f88fd2b2e24e2080d4d304ca1c4a034c0fd0a9645f4080913904fe09e4791902921da096c12a8e9f00d23f92080c0fd0a9645f48bf851521da09547f283ed04f640a41328547050a1ecc570833b0ab503f61db8a1301f30014085409592ca234a047d3c50b1e43b2034c0e317ad019e08791290342418c8958fd70d6e407201fc27d0a9a015a00ec045003a189400e803f0c2a03e4080808f0e1e145c02280690fea126c033894d12622f048d582d501fa049404a8d07078e138c19590fb176205a4345807702063fcc0cb815108aa04bc909946d0bea0924208805501ba0d1c2d583af0556272c2c4841f02da06140988c491e5e064434384310f85064679883b11e7904c609880a10d761b0437b87bf03221a1c87c41919fde20ac8b94185830a0eb46249196830b3ce47978efd0d6e3bda0b6c16d030a20fc5aa8b611e0a0e546249074830b25fc4e089af132a18842e5939a82db0b3c78289cd189226744d0839520e904c677d8ef502623c82047c04500ce01a4653808e81233b9c7a08f9b0cf23d2a047c03f0322071400e8615093643ec022946d01f204040b6808f0baa0614048847d0402476a0c2c10101f20114a36801d21f6) (q (ReplayFast.packedGroup 6 0x19d405480a70096027c05980c9000603f40579341031e00e40a29281023a046c9fa84ff294a5b5a001c0c9013e012c035867d0cea19b405480a7003a17a400180cb000a50ac9a0835504fa521a065c04b2692042a064c06b0cfa19d433680a90b262cbc06e80b78a1e01ba059c04b00d619f433680a901662cbc29085e9206d02ce04f9513009601ac33e866d014e007405785e9000621640879341030e228a057c09f009601ac33e80a708224d2418280fd021e4d040c38a36813f02bc025806b014e007404f87a5165102be00e955301960324059953b041e01ac054859301723a3204fc20f009600740358675016654ec05393492aa6033c06580c9032e027c05b8039015e208413c87b10172062a05bc22309fe3fcca18404b80d619d4336801d016e012c1b082290256083c059955310fa54ec06587c725f6049a095c165003a02dc025812b021e05441ac4165803a01ac33a866d016e012c1148361043e167417689b10fa6531a0a8c01d00d619d433680b7009608a410f867d0152029c0a8832b04fa16bc191827b2a75054605b801d0096054413f906082a301ac33a80a9014e0074a9d94a520c104ae035821d043e02dc00e86750cda012c11480a9014e544c0a2811d294a0adc0b240cd992a152205bc21f00d619f433a866d015200742c98b2f01ba1f4c2f4850f0b6a097204fc0b700d6166c33e80a9014e007404f80cd10fa4d0490986ff06aa09f413685330a22148410f80fd0bd2000c83940fd814e02a413e8355003a4d245948184813f01ac00e809f091e121c089409f81fa029c04f801d16520df2093c5f3039903f604f801d2a76559c035859b0cea19b405480a70bd2179c2f2800324a603f412e821f25f600543d38453294a0f84abf84bc81fb027c053801d00d617a4001866d01fa494c08780a7003a05b40c395c081bb181494c409f803a02a4035859b1d1a11c433a866d0226107c24787e681230d5413e840680d702dc1f58127016e0074a9d95670152029c035820f2aa621f45ee81bd290a1e9c06486fd07c600e47e0801f13c63304746896301222ca4298409181523a34053801d2ade43ec24e800300965072035c127003a02dca9d95670152029c03584fd0a02024410f809f05020d540a8812b176243ec99883292a2605a40d7863901ba0bca0b4c01327c2318a095c01d016e049c03584fd0122087c04f828102a2029c05483550442000c20f812b00260ea40b482e104864cbc0c741699b5e17dc0b4412b814e007400180a905020d5427e953b2ace4d241f19359108e544c095865d003e5bb41d28485196613a40b1c0f70315054600e80a7165202a4140835509fa0df4b88841f12a20f8c00983a90a91027e0358091043e140427e801d016e559c0538591013e2ca41be9711087211f4a41849907b219c49a78c7527ba0fdc663409f84f2164405480a7003a027c33b8633269e09f40b1409f84f21644048801d016e54ecab380a9014e12ec04f91a504fa476c0a881638dfe057e63a80f082a3029c00e829117620bd4001409f8b22007405b953b097609e4049806b0442087c09395670152029c9a482772dae494c44381512dda14b404f4151aa2603765098168813f0bcc00289ad02bd0246290806b824e007405b80a9014e4d2403580910126164404f80dd02a2058c31c818106aa09f40c2d4870215060600e953b0152029c0c24163824e007405b9567276a0bcca89823d0a6a05a20a8c0a90a0e17342c88093003a029c306860b05fe0544002827902bf0ef4b7a41518a5e08f492b827681bb141c05485cd024e007405b953b2ace029c3e980dd02bd027e0488591012601ac2838127003a02dca9d95670152029c0a887d3013e057e13b8639030905460488591012601ac093801d0152029c9a4816300062ca40a882e1047a14d413b8633246a057c0894151803a029c0358091012616440b18b290006141c09380b72ace02a420893490fc2492c17a8277063a520c0a889ad120205a20b1c507024e007405b953b0152029c0b1863903021f8413b81858c66529491a4181814e02a400e852f26024d041aa816584fa41ca0b1c127003a02dcab380a726924ed41799513047a09dc18a91bf132e54e2048c06b0a0e007405b95670152029c14086a706aa0244319948326b218e4b7d841f02c6027c0b28b6702d3029c00e8e0d030e1c720b2c22300165bec093801d0152029c2089349165205444d689010bf6061c7064151825653d492a80f702a1058e20f806b0a0e02dc14080a701520d540489359290618e400e95670ba6173423884e90b52037617d948c813f012ca46409180d602dc09381af001a088c048801d009636bc00c80a701520a041aa8507083e027c06e847d08a612142a440dd8032114424e84a30e7643ec631409f803a012c23c86150a61024605b8127035e003411182491b5e006403b80a701520a041aa8307065601ac28386a7003a03742e985cd08aa058c2388453042631d46598df7013e02446e68fb8813f00746fb80a9014e10449a480dd1a02027c362874f02ca068452a9569233105968e6879f1f6e40ba0b1c455014e02a405b828106aa0074ab3934908f64f8c306816325ee528a0b1c0a701520a041aa8307003a03740b1825d192a3834a1a86ac82c7029c054828106aa0c1c08781872539) (ReplayFast.packedGroup 6 0xe1605395548703029c6e2436d814e553a1b5c0a723a50d86053891086b3029c33f4351814e0e021a5c0a722a90d0e0538dbe8663029c9af41ad814e06b218ec0a72ad50c560538ad08623029c62f42ff814e5d0a179c0a72e510bc6053971885df029cb8f42ed814e5d22175c0a72e390b5e0538920842b029c10a42d1814e22b2167c0a711cd0ade05388cc8567029c45942b1814e234a152c0a712110a5e05389028527029c4864291814e2342144c0a7113d09de05388b484eb029c4724265814e23d2131c0a711d1096605388ee8487029c492423d814e22c211ac0a7125908be05389388457029c48c4229814e2262109c0a711d9083e05388f2840b029c45341d3814e238a0e6c0a71285070605388f6837b029c46341af814e22e20cec0a7116d066605388c8832b029c4624191814e24fa0c7c0a711f9061e0538940830b029c4784181814e22820bbc0a7122d05a6053891a80e7029c460406d814e22f202ac0a71195011e053893c8087029c48e4041814e245201dc191156607c455640338d3e270a000c0010a4201cc02a80a71baa019c019806d008e010c94292330b56169401d84710c32010425081690b7e132425f8408808304141eb95228077029c02a803300da011c2d280432a0e029c00092850b2e4cec000852100e601540538dd500ce00cc30c887907aa1022000c0410066029c036804700aa05dc84485ab1f9614ac853842b1baa019c01d861909420fbc240839b0ea21d1483f90a1245e098c7b080011e11010601980a700da011c02a8177214e375403380410bea2ec44a4907f0a3e118c30c81c11e0a4294a59874b0e921efc91d88510d0d05de02a8033014e01b402381771baa416a0bbc3b100aa029c6ea905882d315cc2bb95a480e7029c019806d008e0eda02ac033014e01b402383b7014e375403385ab0bde029c019806d1baa015402390fe80ab029c039821f014e37540338425006601b4023804300e616ac02a816908120f5c42a85370a2216542cb850f140905a643c80090b2e16fca83405580aa029c03981692bd200220b4c0a71baa019c212803300da011c03985ab08120f5c42a8c390a6e1284251843b0a2101560538dd500ce4a14b8c805501f611342ed8135021d015620880a71baa019c019806d008616acb8f881f00aa28841f884a080ab029cb8c80552bbe55aa0b2c5db18be116c09e870680e31f3c3684065808e029ca1040039d0e05a46f88e9700ca4a943a2921101e205947d380251c46149c0b48df11d2e019495287470d56000c28c80050a7d01967388e9100ca101c2148a4d1eaa3a62032ce7108d2019474c4003adea05a46f88e711d2e4a943a28771004a1b9420881771d26000c09784292542293474c86551cbe3a3c31d85f929622e7c69489bc80073a4c0bb81691be239c474b92a50e961e443a287710bea1b940018411080e070c96e8071117e3a6429085cf0516174431b8e8f0b121364a06843282ef05a46f88e711d2e3a4c0bb8a4d0516101c0e192dd1d321954640863b1c6e32dc2528d0903dd05de74981691be23a5c952874924763a3c0bb88531d3105de74981691be23a5c95280250b4e11dc20392dd252e391c3a4923b0e9e1b143a2877129761f5c27a84f901ce1a3447f843282cb05a46f886e507de0fdc0b2416d88ca515a0b4c6e51d2e000c000827b1c6e101c7498e8708ca427c7b24165879e3a2a0afc00308490526994814900ea06aa0a8cb2d09a904c6596924e824f5d849cf410d85ae431c85f83b91cc1032628b8e0d016638e41f983991a0218ba03dc583083a1a8c25081670be6128c9a4807326ee01ec1b890870ada0d04064810705ea58340ca40c9aa260f248ed845908fa0054a99407b96ce152203cc47f08fa15fc38e40718b4e18ec32a8a4480cb117c747828b1d2100968af90e500e2025c09380c9080e00946c8815f07d500968b28071021a459c31d8655014e3f840129071000a011447180e31d2900968a08071021a459c131874924761d3c36286b90e8a1bdc06490e522ca00ac6a1824904b641c474a8c3101c600f4357807b00f2028403284f7033a0094115410d8192101c87284291faa5bd2064c0c922ce43948b2807122821194952874f0d8a3f540988e9480e3049c78f83e5228209ec053863d22be409483890e522ca00b4232879f0e9248ec3a287ad0a3a453c0938071021a459c1428c991fc104c652790708257029c9fd4127a1ca1aa437240fd81b603e2064d141245e1d2491d916510a6457a038c3e522be453ca6a916480cf4d24a4480672a16160c8b69445292215ac2bc849d24661074a9687cf0d120fac3f489b508863a32033d34900e652245968583006616ac03681d300e2019c10f827b07ca46141be806f2c662822033d34900e6160c20e9489246600cc2d581d300da00ec1be806f1412128cae6847308aa11c41f583e31a12043c28b854105020cac506802900ce03f487590f71fa643d40648d19202e0e1409840fda8ae11ac03e903881d74f9c2c140e1a912185a06ed3c910dd036e12a84a8819f501430c40cba2d2036a064c5250a4e3f8a059c177235a0efca0940af802a20cc1d540a98b561632053c0032641027e98f834f251a0a040ef9213006e324c686406b826a0ccc070404bab2e03acab6401d88c2101a001c06b0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x236c5388a6107590136024801106564ca435188a5068245744f5894513b218744f28011013227ac34685b305662754a0b948f13be07c490d89dd082e15a4255941f13c208341e384412839012600880990092025406893290682013403585b301aa1a344b79465026a533c46d8aa681ab0044384406b802202644ba81d3150e20040358a7b02b2236c55540d1812a01240cb801101320ff41ca9661026a01bc065810f243a04c204ac011012a0c12065ca9514de0a7c0e940b994fa298c14f8290812b00440248099265202544ba81d3026a581c55c40958682004404c80952cc22a0204ac01101321a342d98049009a0d0499481970656025409a82290172191c074838e817313444b740958022026434685b3009201341a08303032e0cac1ad84d112de533c553805b80f62c9a026c1fb03fa08a2024c1ad069e0d041cd8011013216cc5418d3f15690046008804901ae06b2024c0cb04f209fc07380110092025402680fb079a016c28482952426093c0f381df01a203540898313066202e40c589e30815032e008804901ce013407d83cd0196242c08580df049e0012065c095009a016cab7815a812b012400880e7009a03ec1e6805b1faa148408980951216037c13c8b4e812b09a41a38386809b039c02d80490022032c02680f91faa044c5a782691faa025207cc8250482170c431828119ae26cc135826d0226189c9c440cb8aa201360738011009a016c23f8162809b060c022930f00b6044c07380110a1203e40658ce50d32013414a40f980b61424ab7811301ce0044a02931b23ee09a4972809481971844ab785090bce067a02dc01101ae01243068011008a016c24d8165175609a413c80df010233f41628c270219016e0248011008a18340c580cb01f60f342dc805b01022d3c134827901be0cd454140cb8022062c02480450c1a01d408580050fb2016c06d857f08bd013613480948093013402480cb0b7e171c43180b68197032c024801101ce0cc40c5813b021e00e49e580752992052c07d811b1aea31948fb889a81cf004406bc1b10215032e02680450092032c30186090a1e136c2ba8579261e035c94f81b103e6383206bc04d0092032c301860909b6143c2ba8011066215e40c5813b01ad032e0228112809b004407c92af0022032c026911902be0eda026c04d01ce012206bc0451c19032e02680490b2a4c6c13682690c6a035c98d826d04d201242ca804d0c6a4abc00880cb01cf165474640cba232102204ac32f06aa037a026d2af0092004407d85c5243a0b92024c01101f20044024804d0d8e0f345d885e90dda075c30a80450662102c0c5911902ca09e467e404d976243ec8fb804d0072025406592bd242619b444a90950765032e0248095002203ec1e68279055d025687d8bb1009a00e404a80490196004413c914b025609f406fc4430215032e90992b709fa4a0204ac15b04d219c49038e75023e0ca2026cbb121f6013413487df03ce4adc19484fd0a0e527415e404da3ee004402686db04f20edc98d815e809b0ae415d80152a0501265d890fb0d420de46c1827925790046026869f002216042848049014a0b8c2b78e650b06104406588a501f629945fe8a8907be030c101840b1516126c04a81731519032e34f858100221424a4486130ade01240528e650b06104406593290292360c24d848d152e10ac5188a9d15561e0453d40cb8d3e160402480a505c615ac5968e65288a2ff44ed80cb11022a52065c0491cca02942c1841114620b7a026d4890d3e004430985810ade2cb4732804d0d3e160400885090b0601142b78049014a2cb400d841109365bc46a08e390732020405980e301ce037c31d8a9d12ea05cc555404d807201d4950814b0196532408d835f076a0bd2008d30f009a0114732869f0b0215aca228579002210bc0249445072a0dfc0a48030809b399434f85810ad651142bc8011085e522402680452cf200c2026c045288a1a7c2c0856b002215e402480a51cca160c00d81ab0c1a0e0409d8eeb1c25012634f8e6502a2002ca50858300363994596869f02a216042b58005009a0124226802f036a284ca22933f08c106d600a8013001606d40a282812ae65b5a230c08108bf04341638e0c88b7060414e8978889b1a7c2c0856b288a3994224948922da417c2414449a88a399425b42e386ce0b8c19d844885c70a7ca22869f1cca2cb42c0858307fa29bc2b5841101f628f41a482e32ad1112673285832d1a0ff2223c3bf0005110e0018251004910ee311822a83af00e4439801903ad10e61218a3b04c910ce09e840686f759745f042a785e20f3c1ce82a705d500865088a5d004228720b2d31b02be0dea053c0a702c9033e05380ce8197029c0654095814e0252047c0a7011d081e05382068393029c0e4442d814e116a0f0c0a703c100fe053803e8547029c15141a9814e06a2215c0a70da9109605386188137029c04d441f814e57f2204c0a709bd072e05381ca87fb029c22343d3814e0f4a1f8c0a70bdd0f8605384c087bf029c65143db814e34f21ecc0a70bfd0f460539708879f029c2ed43cd814e4e3a1e4c0a70ac50ef605388488763029c62c4209814e082219ec0a706790ebe05388ae875b029c3fb43ab814e23ea1cec0a717a10e6e05393ee80af029c02b4395814e3a8a1c4c0a71ba1) (ReplayFast.packedGroup 6 0xe2c0458001016e16f40a3827302c2218c08f860d048d051e33e85e70c062234302855904ba0fb46d58112824b000400581250bca179c30192ee824b04940b08037011604ae0af83ec824b00e405b800f0b8a16f434c86530c4e11440068037024a183407d86290b86334404583ed07d6190c1fb837b06f203fc0088233014d049600086990ca60fb41f5864307ee044a08fc14703c20bc2084c0fb0b8a01d205bc109023e26cc05b411f8b8a16f42e1885b002d04262e28b2d002d01b620880fb0d3206f4209921900d903a693c8176809f079c02740e7831a547a06fc01506c9035e008834a801300240174019803216ea06ac10905d9034602f81d481970cec02340b98d0a103422380248113022452a40a5a68e101a04cc21503ed02560008112811f0f549fe4089883206f2039c57b2d8501ae000825c80b7393c3f3404d8bce1802024c0010a91010e0b2802f80220124021804d165a0c0c02d88a526524e4484381db0ada15ac039806b2a2602241a9808f0a0202541c8802f04de0afa04ac327273900be024804300220134181805b210e15b42b5806b01122cb4047822100e64ca445283530d460b849c881df03ba0114a2083912376007c02983930fce254401d808900e6013402d8045265222940248011005e5154689922c805f01cc024805b0022013401780a5018602648438565272207e4a209329114a160c208869322e2259c4ee8a311539023e1118387214600340924089809a016c03593290022546a035c04d0086016c024939103ba011435188a500220c0ca448b2d05ea284c03583b480e7013402d8049008a1a8c452800502a2284c035c00b0ce2528467e405b80220c14021404d802200bc0858049035a0a741178045088600141b5804306060b8402681bd2cc20ccc1c293c305490136021810b000a004418182e100920114221802f053a06b407d940107360cd41524043805e010c14e810b009a00049808058809b00bc021829d02165224024801100b64e7c46a856d02a6013202dc02f00860a74085948900924c3400880cb0002016c04786cc80b7193ca8d9678809b1484a2585d080870124008804d008602641b6930d02d1010e021804d00b60294158929f156a5984159405b800a284c413854880870134024805b00d60d0c021869b11aa1a0c0a8406ba61a42141c2405b83a64c7c158404d805e0d9c14d80a5035900be0178259005e016c024804d09ae0992026c011005e083c026853d00b6598436f8277114a098a017c04d000a284c02d804d00922cb42c1806b0d464e449869087008a05440ed802f0ad6110c00580132dae0224a5083e50a2e018408683f30d9a3a741848e3880d7016c2c1822500d60134150801106361a4c20e8ad900c214f4b4787990e02094a035c05b00920ff499488a5008a4bc458289fb067e000a02dc04d00b64dc412c405b80220dac02681851302016c1ec8411082e2bac11f800480b701240228185009a260402e8003035a016c1c280fb174a0ccc1a28ad280b701240228185009a260402e800300220dac0d69661066a2e94569929f2472478c1708004809b004404c8a69009a042c99488a514de59844ea404d809a032c53282b714d251cc3d087410e8501365328a69056e03ec04a84192bb101260088049009a016c45280fb068e01ac14d829d07be0a5c0b48cc9038201cc026805b114a0044182837c80d7016c1a380fb009a2294024806b009a016c4528049068e0ff407d801104c60994167820f1a72332419e827500e7230c46d406b80220c14150831b07be2b2c22d85b30d1a332402e8203158223fc46d833c80b70134024832b0022016c150829d00d64ca41a489f106362b2c0bc83fd25d61054094406b8092016c14e82a10656004403589f1140227fc1a085b30d1a251c4f7805d0406332447f89ed13ee2c9c4fd948f098627e4122960c80d7012402d829d002201ac585898302ea2c0a035c05b03fa012414e832b00d60d04039898515ae04d40bc87db0dae1b649388799034e03a4ac28b0480e701242d9966100e61f449854073853a1b743ed897e80d7012402d82a1065600441ef8305017201ac03987d081730a7415080b9158216cc885807305561c8416640b98bbe1cdc039c6dd053a0a843ed897880d70cf43468eb080b70044039805b041e02e4035826481730124008804d06564ca41a480b9060a0044107826303fe236c10985dd0a7a568205cc20f2652098c34a96930e7a1c9c1a482cf04ea177c15682db044a001202dc04d00920a6c02d80b903024ca411e40b980220134024829b00b602e40398135008a018c29e8e81060a4ca41b9921b048657e402340b982d24ca40e6405b8022016c31b83ae80b701cc2d9868d00b602e4b30813503f6533c11a40b98b66012414d845b0d1a0d0414482050bba02e43e49452817318741ae872d05960a1c9b7405b80e6598402d834107f9016e039804d002218dc1aa966100b60eaa039c04d0092004413b819906ba0a6c0e493290d460d0402a81af199218740ce921b00da15a405c805b00e502e634685dd05ba3ac2026c049035a0d341a7839b009a06f4008836b2cc208ba035d66104b10136008836b174a59849b8404982160124026809501f60d1c035409593aa276c14f82b280d7004404c804d01960c1405c8cc906fa)) (q (ReplayFast.packedGroup 6 0x15aca2285f50002183410f80330b1200343f4863910ee144c21f849c801b160c00680130126549406483f31c7202cc040810309ca212a03bc583083a03a410b81231b2a4e7ca4483b10602028403b804701960f4435a94470b6609542ee873d0e3e0b341698ced055604bc69b82f51d5e2922050c123042e160c20883eb06020ec40748d950b021a2c9cf9489165a55a4195833b07920a0412a821d043e4d3c2ab95352aca0cdc07a85112a36461c29b84bb07460e4c22795cd01422e2c23f40e9842e160c208812307d603a41e38d950b021a2c9cf948904aa0444140832b02620d541d8830109e61e643ca871f0ec610745ad89770b660b3416982ab025e253a098c1110502048c2c182171b2a4e7c1f58255082203a42c0868b29122cb41a3828d09e61e643ca871f0ec60cac1e3841106020854b2c831705560fec1668b5b144616cc4d441118b06000410b8d95273e048c1f5821f043a09540748411078e16043459489165a001c13c934f01ea0c94a8d83b1060213cc19b91870f2a4b5c3b1853707460e842508b5b02625bd207ac1931a1103b625d953481d3085c03b8d95273e2dcc1f583c70b06104456f8cdd16aa4e6c3b387cd2b161db436787110eca1cbc36c89a5076205dc061886b0002001c12480e90a7237d4b6580ed2b4e073c0888155025e340407a824d03860d1c5fd832b04c22cc2023c725008d032e19d8725019504c641e83bf1a15049620e81d882470fac000825d0262160a015c5210055047e13c92b4814313ccab4879506761d8c1e4805f087101de1e98b0280b72cb434f805a800f3374003406783b20972003c00700d6001c7d380670a92001e59680070b06006c1f2841d017a02ec093800104aa129c13d827f23f2009403b8053210e085c0f1908f1cae3d845a28545004e05b2029c27d06460c9ca8d81e503ce39d42cf8d2700a501de8cd907f232a3fb47cc90310c823caa003c00707d500aea48817f0065001e66e80072a6a096c09180a1165a01dc0158dfb1e7237dc0138279004a50f4320812523622cda015c077005609e4012943d023e038c68891cb024a475c69a82c9166e3ecc5268b3c824b10a4306951b042e0fd208fced90c822cdc23284631c2e3b4c2148ede80ef3a9c793919501c6344413c8024800f048c0508249000209540038fed1d4e047c79340078002001c79c90451db2038c33140078002001c77f8dfb1bee0e642a3802728ae115422b83571e65001e000800720863e8c3314007805600040928e3f07e6038c0a38b371f4a4a946e6863b0e8a001c03b90490ee210d4145903c828f115422b8357207904960158547096a198c7b2816d032e115403a86e082470284784907f214200ac12d81250246403a092d0a120fe2cb46598279004a50f43208b3708aa118c69890a682473c2401584b51eca065cabe8b0c81433cec091825b233600ac85291d5165a092476e91d101c609e4012943d034a028435e86c50e2a1d3c15483cb05fe47642148b2482473cec8528249208e000412a807d1dba400461880e3050a333c35e411f9d7240c2084c04500e103e62d2952d196500a60d08029295501c67398e8300e239fc0848def0056047c742814d01f239ec90884570e8a1e7a08fce7f08c6047a07cc1091bde03e4091411f821237bc0158e7f0f3e10c43a44109894e01c60928109023e01c2098cc750a91047e0878e731bde047c95287492476530c73f4125944a043c13f8e7f000611943208b3682470164002817c823f048c73941099ce6047c084812388ca39fa08fce350a8e37bc7398fa51ce637bc71a851d023e4f4c3d691de823f39cc71a851d23be37bc71a8e730cc638d46f7807d0f5a099c087811f1d0a0c1c6b88e5d061652fc9088e7300563a041dd851d0186108c07c85491c4201bc4dd83c10dd2115c73d411f9bde38d473995471cfd042671a8e731ece37ba07cc5490e3631d47d395011ced01c613c800280db03ec084807500e201b40458699106a022c34c8ce30a12112c25680f8821301c467d40f9963226e2038c06d024a02dc19580f9054655a44e4406d80da047c08480fb19f6048c0d9406d823e042402f80fb062a02dc195806d00e226fcad3411f81f2042417780b7023e004402f80fb0262085416b815f026a051c03a8039028a2cd44198227076d051e087825b1c1d04c69f880b6823f042407d806d16322952084c0b706561064ab480fb021202dc195805f01161a64ad386d724e205bc326811f165a2daa038c12500da1a6409880710dc6030c56f8e6516dd01c60368135016e0cac00883491662051c17d815100e20bba0a8c01105f6292c0e2849c828f16645874125824a2692098c3e124362dba092c419024a269c20a899e824b01b407d828d0116133c276879724e24a4c2638990823f022c901410981f228b2036c08b00da2cb46a0406d81f628b4084806d016e0cac358406d816e0cac0369568821303ec14680b7065628ac0ca895700be042414f8a551cca27ea084c957107e0da40ac8a490e7a126c36c812302e103e60458130816f1954045c5c3024a088c1c5808b016e1a640a3810902a2597432992af1926047c07c827b052905460a386990ca61a6430680010b8a19dc3138151177215220a8c60d016e042419c41478b8a03ec03a85c3024a09e413f86490446) (q (ReplayFast.packedGroup 6 0x1ec0018025009a0efc81186b71fb901ee00384a704fe00dc13d800f00b2087c00e80ad017a01e412a825b007e1fcc17b807b000e4d7400382c3005a0cfc4ac8a1114b6148c0de407b800e025c3868e0d07ca057cb5c84a1090a44ec7ac808f020a04540f780b080f3000405e84a7000e104404482a3026a1c32029c3bf0202408a026c3bf013900b600389d109f62f0a00ec00b04f609fc253801d080e401c835906f0a8e00b40b6401d817a02b402c800f08aa09ec01b827f094e00741f2854b000e002c5078641004e068c52e401d801611541f3841100a6013423d80792a364a6400e92a3171a190413e802705d2068c5288a1b2c4a255203cc60d0002066c12e404d88e2165caa587f304fa54340268eb308a60054190404d800e4d94026801f073e1092029c47d08fe014c759849b000e11fc23e800102be0574250801f01a601e44a94077800e109202cc05904f6010e003804280b3001c2a88059094e09fc07e91be80cf00046c340279e92151c7ab896d004e0004701405b8a3a00b491f879e80b3154413f84a700a70c7c33d86810d7d00c61eb8424802f001c1d08424801f02f4003827f094e029400b803704fe003ca5085cf1d121fcc13e400f802e00dca50800704fe09ec00b800f016e00c425380530012029c34e80dc80a7001c13f801704f6003c02a97028063129c00b8521003600c413f80b70ba2165c07f4031802e006c253843d01fd007683e900d056a42347af802d0e061e7a007c0b70a42003a00bc007002e129c4c7800704f600dc13f84a7017a014c00d81f500621fcc9a3801d0122037c3288e7521f60c9a02ac7ef04aa4d9a029c007002e001c05e84a700a6004413d802f04fe1fbc04f8353008a1f649b38303047600dc056801f01ee36dc24f8251088a10849a38e1480a7001c06b818b0b6e17ac09e8047000e28b415081bc808f001c08540318036129c09f4023800e4d1a00ec00700ae10cc1e7401b800e005a007d2a30ba100361fd841e8017429400087bc800f00340038045001600c41829441210e4ddc7d380090e39002e005802300b1002e01880070606002c000827923f200bc659800f0062001c452807a801f0c14510837c8017001c000800b001e4c1c017871c801f014c01c8001000e002c00784d70d461c7400e802e801f006c0e1400b80a600e4007800b09ae011c2c1841d000e000401892ff1f4e0ea40b38a570a0e193c15f805b00aa4dd4017405b80a6002c2c1841d08b1014e0238583083a001c029805b27d62d9a02dc007008e0004018871d022600bca7c8d5a80a7001c0009307005e1c740298007260e088c28084ff09fa011c2c1841d25fe041c1d48013002a0afc4a883e300360faa02acd87277e0b242004053800e4c1c017822309fa160c20e8031094603e2023c031000e0c0c006c583083a00040064031808e4ddc34f921b00620be49948007002222942248581288a05241c4856b15f210ac24681a90ffa026a018c023008e1a7c0039377261a1604a2280e122da0d042b58579093a236c01840478d3e16042b880070022000402385211762014c00280a30e39014e02385210002001c2c184110ad615b467b80110d3e0f6c03681e31b0e1c74826863b074a16e457c836e808f00040038011026e088a01dc7eb01ba02dc74640338562018c0c04023800e011200dc007008a160c003801b26ee00bc6598583024e001c01181db07ca10740239377042200bc59684bd0e3a2d147d380050075008e01185830066011e2c1801b8036001c18280228067006c0039391114a01ec1814029969e00ba011c583083a00360ec8058800f003405e800d04fe001c986806b0b060034011801b024e09ec25380010b9e10747d3859f01e1001e00680bd0b0600341f280230036049c596800104fe09ec01b84a704aa47e400385cf042e014c5c7922d01aa290a011c00d094e000400680bd0052008c003c583001a006c0938b2d000e10741f2871d0f7a10045a28fa704fe09ec01b93bf00a6068c32082f70586015452f895d0a462852011c02304b900a62c1841d00ce160c006801b07ca365410b8127012e522405d80bd015a00a47d38eb7043e0c046168d27226100a608980b3097212844aa8a2714a2072c3ea9733053e27cc24c8231084e2bf402381c713f500769ba9542801b00340198e65005219449bb93952912095410e85710ac247e413c814f03ce077c02d827d03da087c0008301185a17c492591db003a01dc251970d06c101de00680331cca1944a448255029e47e49bb83010be2476c10e85710ac209e40f381df00b6492c9ca821f03da30b423e405b83760c040a091c48067000412e81250b0500a6000800d165a160c20e871d19662d3c5d584851f4e053c0f380ed07d5008e075871c801b00cc0068001165a160c2088007276e0fac1e38077168a261c38e8cb30f7a31d40508029288a154c306888100b6361c3f881290c76008c5898b7e8053128c25084550046563ca04402380fa151c9228fa50f661eec72490791f8a1eb437b86c3004600f4a3e80850a4e4aec01482d5209e181c1838cab0189028696984852922128203bc1190b0500ce000825d0b064f9c000800d0e3900ae233951a801b003403b8001292215bc033400d87d601dca48856f00020034089802b0a11003603b82fb2922) (ReplayFast.packedGroup 6 0x122c3b4828f00ba01d203cc00108524c3c12e807908ee128a03cc477094e022c3048e8d0fd601e41db83e9080602a203cc4a700ae0fe41f5407380e61faa03bc4a700d30004031c0330e39018605180df013d01760db8032806f01840318096806703e41f6402781060404036807b008e00cc03480d50106009c5148b6d134601743ff4027804e01ec0538069051a00cc8cc931100fa1e5c938817b006d01a6019807b016200cc034807b041201ec05380d509d61e6c365819702020044023807701060184077407780f6029c275879b0d961e543c487990eae040400880470106009c030861b244a03cc04380bf03a2030c06084b1095e02341e3857b081e0e4c1e283c30a760b64624845d09e100ce019807900fa040400880d50206062406780770a96033499e857f03d1040e03d80830416029c080801101aa13cc3cd86cb01e6030c04640798106035401383510202004403d80a709e61e6c36580f3018602fc6f2807b2b72021c046937b00f1040602280470106018407f4033808e018401940ff860a01c207ec025077e436207cc66500ad03de02b83b681eb08b46ec80e9043a162a076c255280903ae1a780b681d3005414040e78a7a011a06cc0390af60364a02870f12d221ca010c3d500ad001e003802081c3001c15340cf800e033a06fc007040d0376003842c807f001c01f40d7800e497a06ac0070875034e003898c819b001c20440cb800e0f72064c00707e1031600383ce8177001caab40b5800e0e72058c007111d02b600383588157001c06b40a7800e207a052c0070639028e00383108143001c179409f800e0bc204ec00705dd026e00382ea812f001c1684091800e0a92047c007169102360038ae08113001c4c04087800e2d5a042c007139d020e003822a80fb001c516407b800e2dba03cc007166501a60038b6a80cf001c583405b800e064202cc007031d0156003818680a7001c0c2404f800e2b4a026c007160100f600389fc8077001c5634037800e269a018c00714b5009e0038b76803b001c5df401b800e2c22009c4a7004e006c987814d0072004c21480750ce2051408d8031003a193c17e8215129a0e9c1ff83ec80632b249a59298803b004c03a80390ce2051408d801b085202bc97a92988037007400986710036022c0a685210072004c21483a7245600c442b9747060100c66d7841a803701d4009c0b507d6001c013930f0a42006c0a18c9308ea02d421480310c1618142df82fb173214440098bc1074204aa009c0070026024c0468281159e16840954031800e03ec94c936d145e4c5400985f70f6a14b43528b2e804f1aa42148112803b4c4c1f5401b81f6173c6bd801d037203ec2e7801b0c0a182c6ba842900721aa474680270fea1fac027876a803b007400d80fb0852148421786ef14b241b200ec0fb0b9e1814214801d004f00e40a68da2803b302c00d84290271006e00380fb0b9e1814a648429025e004401c94d905f652bc6d1801d06562b3c1a3801b004e0b5c06c820705e1009e00383b10b9e004417d8027103e55a45b18d29134d009e0038ba9177e2d0c591949516dd007601c814b085252bc07d85cf0c0a368c008860b086e35d4a6480b5043e0a0400c86a90076139c08940179b5e4ac410a83e307f61c3a005c0670002100416488a3277e002c28b827f2a8a005c13c80db003a3924804907f1f8a009c3d98d511689009e29386f70c0e51f40559078803b261c1c1922f0e8a1d3c362801d1cae3f2c807803d295604cc974401da45e1d141c1800b077e502470f82192abe151c29385ac802f019c20082c71082045c5a84015803a09fc01b800f29421952007c01504fe00dc00e804d001e19542e080ad003e4e9410f827b094e005c6ec86f105723d4a00bc007274a597432a85c104aa005c02980311d69005e00b8536802b09fc13d800f003a0134253965d0caa00dc00a8a53004e4c7c946869d05ee076c0ee8859025a11c48254027800e007413f803704f60054529800f08aa18dc026800b094e009c02a80fb2e050156803906b0a8e016a026c04d07ce007413f800f2cba09ec0568655009a015414a84a700d200045a6965d0a0a0a5405b80fb00b244ec2504059800e4e94b2e83e321220162034c6550b82148407d88570a225d1c1eb800700b30f3c003800105ae1b9438681a31d8101562e0852107ce0edc29a851107ae3e9a026c007003a09fc007965d006e1954a5085c10a4203ec13d84a7012e0f94029804d047208dc12a823314a6039c842842d079e0c741998988809b195429085c12cba014c05b8295009a001c17584110b4e03ec02a82f305de0a340434057800e057a02ac0072276057a029c8572759013632a94a10492148405b80fb06ce4c7c34e825b19a201540128003009a0efc0298fdc80ab001c0af913b0942092c71e80550346001c9ae895914b65ccc0de4055a39a46348da8ff70ec10076003800f04f600dc13f84a700b2087c00e80ad017a01ec034805500ae1fcc1bb837903b619ac193806b000e015c12b807901990156003821f00aa037c01f827d003e08cc08a40798fca0ba42e681bf058101a603d807900b209ec13f802500d6095c00193df0a2a0efc034902307ca491489b87b301061eb49089333109a0ee414183ef040244d203dc01d00b209ec13f825504b6)))) (q (q (ReplayFast.packedGroup 5 0x13c0368f4c800700dc001402f850600ba046c28301c1022614180dc810f4f6400140858196000a041c651000501fe064800280330a0c00c407d9432000a03dc283018901e68d1800280ef2d3c0014075850602d2036c283015901ae5bc800280cf5014001405d8506029202dc28301450166141809e80ab0a0c04d40538532000a027c295000501361198002809709ac0014031810a04d4018404986760cb4149403d822603e45a6403b81ce02aa01bd31b169e03da01ac005008d009e9e08002803b10440728fb08037035c00e400d80b6016402a8cc90121000e00d808d006a01340138637007600340018047006e17a417d80f4806f0134013800d0006011c3f9804d004e1a3c00d826312f24ffc5604027809a006c01b8ae5016e009a01bc003008e1fcc01e4035868200d200dc36700a600dc00d806d007b009c0264037809a0224348803700a500ee00d8053006a029c01a808d011200de063946e806b022401a8037160a00d401b803b009e000c0238b0306c60d3c56280fb01d20ab44fd825f2bba0ccca34830c8077000c023838b160900de01a80270006011c1c5801a806b013c001804700a6013400682fd253e00f420c95b8804f019c006801b011203ec34980532cc600f2006c05300ce00340688088801b009c0018047001a4a7c04482f70b66012c01d400d8c6e023420c800d2ad1009e01e966100cd000e1248003004300dc023400380420134001834f069a009c0108045008e01c417c93010009009e033801b2cc200f2001c027005e011401e80350006380a01ac02f00ed000e00181a31ca9009e01080e9005e065c05e8d7b008a37b43f68e49004e312422a84a31ca5009e05e8ded042201fc72692c5269d00860268027008e014c20c952a802f01bc004810e801b006c19d808c8013129c1f680f9009201dc01a84a707d60fb423980790072002407d8141001a005c0108305060648e43379356804309542b094050bee086a00bc05701da0042006c4a707da03e4208812f005e00343078e4f05fa028404e80a71a52027a006c02f04aa129c000800d069a0844202400da85a0c02004c077006a129c1f583ed007211cca8992b11b5e19c408e811b002e00bc0068255043e02644a682fd06e20dd400480e910464d3c2ab9315181243ba00bd2b1023a544c25383eb07da01e4000805701f2008406c83d70102043400b8371058a03c201ac03500ba0186002806b008d017601a92a1094e01dc02e84a305fa018406483ec80bb0044a4c8302806b01dc01c803500ea0954a64889100220c14181802f1186084417380e8806b4a840008549006a01449ed85352b3a) (q (ReplayFast.packedGroup 4 0x34a001c00b04f2005c12a800f00020044001805501f202041f98e0d1c7216cc142955f0719006e1a483470119005e000871b001e000412e854918ea0faa008c023002e0044000871d1966006c30680608047005c0088023001201146594023802e0044005401b8c12022c30693db00a23e9c88c842f1d1a442c03940178036025400d801700ca00b200bc01b012a006c00b82fd05f60004659800f043e087412a8023011600acb7a81c3007d00ae04585a7065609e403b805900ba01d40ab802b00660d1c044861d055a0c3cb54403380ea0164195828d00f6047c09a82d30e421c7c37586dd0e7a05ec0b5944700be0102016c00f007900ae30591ed0aaa0c6446c80ae804732cc23f80228037005c00482fb05fa52d40058001001e095400d8e0d1c7233f41cc827907e6000c02c8285027604d400ecc810719006e0078032802f006c0978016803701bc087801b00c201340008071001e228c2a495af1f4e01f488c8077010a038c04382790bfa217407e80490779006e08780610002228c2a49119223e01b43f9827f0d4203ac1bf8d830bd208dc1cb802a801b0d0401b8007003a0032003c00700361ff4016403781a604d400340238022087410f80150a1200dc13c80b7009e008c01f8406809f4834029805b00b2102c03a40378a12) (ReplayFast.packedGroup 3 0x840384003800600240034003800e003c1f6800301d2005c12a821d043e003c00080110942015c1f58f592276019c2ab80930032007a001c003002e0a2c12a821d043e003c000801104f207ac03c801b07da03e471c800d07e638341cc80b308aa0a140d0801c803700040078062801b004425140038006001e00780010079000e001800f07d9000e00b8255043a087c00780010022104400180e9001a0bdc25080570caa070c89d8f5900ce001c13880190b15001e00380d2801b003c00b82550006002c00881c30caa023403f4003802e004400580030682006c0414003802e003c000800305ee0d341a78011001a))) (q (ReplayFast.packedGroup 2 0x1484003804704a20424009804500220014073803b04f20d347b580311c19001e00a80688003000c00580e90002001c01c8009022632cc017804b001a001450581212a6d00360018046800f000c0038001001602e406d80348017000c00082790016002408980291965002e13c80030086002a003c0010006) (q (ReplayFast.packedGroup 1 0x9413c8042801700440018045004203fa004c0070006039c008802f0076009c047804704a200040228109002600242218333164a02ea004c0030002) (ReplayFast.packedGroup 0 0x240018007005e00040238045004200149878e170016009c0358e6b0586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33884 : (runProg 6 (evenMask 217) (s33884,get4 s33884 0) p33884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h36 h44 h56 h76 h82 h86 h88 h90 h98 h100 h102 h110 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4040 u56 56),(R (R Z7395 u116 116) u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z5101,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2013,(R Z6010 u44 44),Z2013,Z2013⟩,⟨(R (R Z3097 u28 28) u44 44),Z6733,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4680 u112 112),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u1 Z212 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5254 u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2189,(R Z6160 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3259 127),(R (R Z6826 u28 28) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z397,Z4837,(R (R Z7656 u28 28) u110 110),Z397⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5503 u56 56) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),(R Z6410 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3510,(R (R Z6947 u28 28) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z643,(R (R Z4963 u56 56) u76 76),(R Z7753 u98 98),Z643⟩,⟨Z1659,(R Z5824 u112 112),Z1659,Z1659⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6583 u44 44),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3716,(R (R Z7116 u28 28) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R Z4117 u76 76),(R Z7433 u28 28),Z35⟩,⟨(R u86 (R u82 Z909 82) 86),Z5137,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2066,Z6038,Z2066,Z2066⟩,⟨(R u63 Z3140 63),(R Z6767 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4740 u76 76),(R (R (R Z7561 u88 88) u110 110) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1199,(R Z5295 u56 56),Z1199,Z1199⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6260,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3297 127),(R Z6842 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4880 u56 56),(R (R (R Z7678 u28 28) u44 44) u110 110),(R u65 Z441 65)⟩,⟨Z1494,(R Z5643 u112 112),Z1494,Z1494⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6458 u28 28),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3569,(R Z6992 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z689,(R Z5006 u76 76),(R Z7771 u44 44),Z689⟩,⟨Z1810,(R Z5850 u56 56),Z1810,Z1810⟩,⟨(R u113 Z2956 113),Z6631,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3764,(R Z7142 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4325,(R (R Z7479 u44 44) u110 110),(R u65 Z115 65)⟩,⟨(R Z965 u81 81),(R Z5175 u56 56),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2116,(R Z6087 u110 110),Z2116,Z2116⟩,⟨Z3197,(R Z6791 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z302 15),Z4762,(R Z7591 u98 98),(R u15 Z302 15)⟩,⟨(R Z1287 u81 81),Z5432,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2349,Z6308,Z2349,Z2349⟩,⟨Z3376,(R Z6865 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z492,(R Z4902 u56 56),(R (R Z7694 u98 98) u116 116),Z492⟩,⟨(R u86 Z1528 86),Z5701,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2700,(R Z6520 u110 110),Z2700,Z2700⟩,⟨Z3619,(R Z7058 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5047 u76 76) u112 112),(R (R Z7834 u44 44) u116 116),(R Z721 u110 110)⟩,⟨(R u36 Z1837 36),(R Z5871 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2997,(R (R Z6679 u44 44) u116 116),Z2997,Z2997⟩,⟨Z3830,(R (R Z7308 u28 28) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4508,(R (R (R Z7507 u28 28) u44 44) u88 88),(R u36 Z160 36)⟩,⟨Z1038,Z5209,Z1038,Z1038⟩,⟨Z2146,Z6127,Z2146,Z2146⟩,⟨(R u63 Z3237 63),(R Z6808 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z359,Z4782,(R (R Z7638 u28 28) u44 44),Z359⟩,⟨Z1369,(R Z5461 u56 56),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3445,(R Z6883 u118 118),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z551 79),(R Z4924 u76 76),(R (R Z7728 u110 110) u118 118),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5739 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6547 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,(R (R Z7092 u88 88) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z745 79),Z5067,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z5978,Z1911,Z1911⟩,⟨(R u63 Z3037 63),(R Z6706 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3880,(R Z7350 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4056 u76 76),(R (R Z7401 u88 88) u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z5120,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,(R Z6016 u110 110),Z2025,Z2025⟩,⟨Z3109,Z6737,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z226 65),Z4704,(R (R Z7536 u88 88) u116 116),(R u65 Z226 65)⟩,⟨Z1141,Z5260,Z1141,Z1141⟩,⟨Z2219,(R Z6238 u88 88),Z2219,Z2219⟩,⟨(R u127 Z3263 127),Z6830,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4846 u56 56),(R Z7661 u28 28),(R Z403 u88 88)⟩,⟨Z1452,(R Z5507 u56 56),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z6432 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R (R Z6956 u88 88) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R Z4984 u76 76),(R (R Z7757 u98 98) u118 118),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5834 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,(R Z6590 u116 116),Z2912,Z2912⟩,⟨Z3733,(R Z7123 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4140,(R Z7446 u98 98),(R u1 Z40 1)⟩,⟨Z940,Z5143,Z940,Z940⟩,⟨Z2084,(R Z6048 u88 88),Z2084,Z2084⟩,⟨(R u127 Z3154 127),(R Z6774 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4746 u76 76),(R Z7567 u28 28),(R u86 Z276 86)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5300 u56 56),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2301,(R Z6276 u44 44),Z2301,Z2301⟩,⟨Z3318,(R (R Z6846 u98 98) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z450 65),(R Z4886 u56 56),(R (R (R Z7682 u28 28) u110 110) u116 116),(R u65 Z450 65)⟩,⟨Z1499,(R Z5650 u56 56),Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R (R Z6476 u28 28) u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3578,(R (R Z6999 u98 98) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z693,(R Z5010 u76 76),(R (R Z7788 u44 44) u116 116),Z693⟩,⟨(R Z1814 u100 100),(R (R Z5857 u56 56) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2966,(R Z6647 u118 118),Z2966,Z2966⟩,⟨Z3774,(R Z7160 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4360 u56 56),(R Z7487 u116 116),(R u65 Z126 65)⟩,⟨Z970,(R Z5179 u112 112),Z970,Z970⟩,⟨Z2128,(R Z6092 u116 116),Z2128,Z2128⟩,⟨Z3210,(R (R Z6796 u88 88) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z328 79),Z4766,(R (R Z7595 u98 98) u118 118),(R u79 Z328 79)⟩,⟨(R u26 Z1307 26),Z5442,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2355,Z6316,Z2355,Z2355⟩,⟨Z3394,(R Z6870 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4908 u76 76),(R Z7701 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨(R u86 Z1535 86),(R Z5705 u56 56),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2717 49),(R Z6526 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3635,(R Z7068 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5051 u56 56) u76 76) u112 112),(R Z7841 u116 116),(R u15 Z727 15)⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨Z3008,(R (R Z6684 u44 44) u118 118),Z3008,Z3008⟩,⟨Z3858,(R (R Z7315 u44 44) u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z179,Z4536,(R (R Z7511 u28 28) u88 88),Z179⟩,⟨(R u86 Z1051 86),(R Z5218 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2156,(R Z6132 u98 98),Z2156,Z2156⟩,⟨(R u63 Z3247 63),(R Z6814 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z369,Z4802,(R Z7642 u28 28),Z369⟩,⟨Z1376,(R Z5484 u112 112),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6371 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3455,Z6894,Z3455,Z3455⟩⟩,⟨⟨(R Z562 u76 76),(R Z4930 u76 76),(R Z7734 u98 98),(R Z562 u76 76)⟩,⟨(R Z1627 u28 28),(R Z5743 u112 112),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u63 Z2826 63),(R (R Z6555 u98 98) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z7097 u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z749 79),Z5071,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5986,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u127 Z3051 127),Z6713,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3884,(R (R Z7357 u44 44) u98 98),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4080 u76 76),(R Z7411 u28 28),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z5124 u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2030,(R Z6022 u118 118),Z2030,Z2030⟩,⟨(R Z3118 u116 116),Z6742,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4724 u56 56),(R (R Z7549 u88 88) u116 116),(R u65 Z238 65)⟩,⟨Z1168,(R Z5265 u56 56),Z1168,Z1168⟩,⟨Z2236,(R Z6246 u28 28),Z2236,Z2236⟩,⟨(R u63 Z3268 63),(R Z6834 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4852,(R (R Z7668 u28 28) u44 44),(R u1 Z408 1)⟩,⟨Z1470,(R Z5605 u56 56),Z1470,Z1470⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6440 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3543,(R (R Z6977 u28 28) u44 44),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z659 79),(R Z4991 u76 76),(R (R (R Z7761 u44 44) u98 98) u118 118),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R Z5839 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),Z6600,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3746,(R Z7130 u98 98),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4175 u112 112),(R (R Z7450 u98 98) u116 116),(R u65 Z63 65)⟩,⟨Z949,Z5147,Z949,Z949⟩,⟨Z2105,(R Z6062 u98 98),Z2105,Z2105⟩,⟨(R u127 Z3165 127),Z6778,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4750 u76 76),(R (R Z7575 u28 28) u116 116),(R u86 Z285 86)⟩,⟨Z1273,Z5305,Z1273,Z1273⟩,⟨Z2319,(R Z6283 u116 116),Z2319,Z2319⟩,⟨Z3324,(R Z6851 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u26 Z462 26),Z4893,(R (R Z7686 u28 28) u116 116),(R u26 Z462 26)⟩,⟨Z1504,(R Z5659 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R Z6490 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,Z7008,Z3593,Z3593⟩⟩,⟨⟨Z697,(R (R Z5033 u56 56) u76 76),(R (R Z7794 u116 116) u118 118),Z697⟩,⟨(R u36 Z1821 36),Z5862,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2977,(R Z6663 u116 116),Z2977,Z2977⟩,⟨Z3803,(R Z7166 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4440,(R (R Z7496 u44 44) u88 88),(R u65 Z130 65)⟩,⟨Z989,Z5185,Z989,Z989⟩,⟨Z2134,Z6106,Z2134,Z2134⟩,⟨(R Z3226 u110 110),(R Z6800 u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z340 79),Z4772,(R (R Z7624 u44 44) u116 116),(R u79 Z340 79)⟩,⟨(R u26 (R Z1313 u18 18) 26),(R Z5450 u112 112),(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨Z2364,(R Z6336 u110 110),Z2364,Z2364⟩,⟨Z3412,(R (R Z6874 u44 44) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z512,(R Z4914 u76 76),(R Z7715 u116 116),Z512⟩,⟨Z1542,Z5726,Z1542,Z1542⟩,⟨(R u113 Z2739 113),(R Z6534 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7082 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5055 u56 56) u76 76),(R (R (R Z7846 u44 44) u116 116) u118 118),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z5960,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z3015 u90 90),(R (R Z6692 u110 110) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3863,(R Z7329 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4548,(R (R Z7519 u88 88) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),Z5236,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2165,Z6143,Z2165,Z2165⟩,⟨(R u127 Z3251 127),(R Z6818 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z377,(R Z4810 u56 56),(R (R (R Z7647 u28 28) u44 44) u98 98),Z377⟩,⟨Z1390,(R Z5490 u112 112),Z1390,Z1390⟩,⟨Z2478,(R (R Z6387 u88 88) u110 110),Z2478,Z2478⟩,⟨Z3463,(R Z6918 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4934 u56 56) u76 76),(R (R Z7738 u98 98) u116 116),(R (R Z589 u28 28) u44 44)⟩,⟨Z1644,(R Z5748 u112 112),Z1644,Z1644⟩,⟨(R u127 Z2841 127),(R (R Z6560 u98 98) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R (R Z7108 u28 28) u98 98),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z753 79),Z5091,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,(R Z5992 u98 98),Z1978,Z1978⟩,⟨(R u127 Z3062 127),Z6720,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3981,(R Z7361 u98 98),Z3981,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4104 u76 76),(R Z7426 u28 28),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5133,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2048 36),Z6028,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3123 u116 116),(R Z6746 u118 118),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z249,(R Z4734 u76 76),(R Z7556 u88 88),Z249⟩,⟨(R Z1180 u88 88),(R Z5289 u56 56),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6252,Z2241,Z2241⟩,⟨(R u127 Z3291 127),Z6838,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4856 u56 56),(R (R Z7673 u28 28) u44 44),(R u1 Z426 1)⟩,⟨Z1480,(R Z5629 u56 56),Z1480,Z1480⟩,⟨(R u49 Z2544 49),(R (R Z6453 u28 28) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3551,(R Z6981 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z676,(R Z5000 u76 76),(R (R Z7765 u98 98) u110 110),Z676⟩,⟨(R u36 Z1772 36),Z5846,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2947 113),(R Z6615 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3760,(R (R Z7134 u98 98) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4245,(R Z7459 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z953,Z5170,Z953,Z953⟩,⟨Z2110,Z6075,Z2110,Z2110⟩,⟨Z3189,(R Z6783 u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u102 Z291 102),Z4756,(R Z7583 u44 44),(R u102 Z291 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5309 u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2343 u110 110),Z6290,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3359,Z6855,Z3359,Z3359⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4898 u56 56) u112 112),(R Z7690 u98 98),(R u26 Z473 26)⟩,⟨(R u26 Z1512 26),(R Z5683 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u36 Z2661 36),(R Z6514 u44 44),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3614,(R (R Z7031 u110 110) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z709,(R (R Z5039 u56 56) u76 76),(R Z7816 u116 116),Z709⟩,⟨(R u36 Z1828 36),(R Z5867 u56 56),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u26 Z2984 26),(R (R Z6674 u44 44) u110 110),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3814,(R (R Z7170 u116 116) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4464,(R (R (R Z7502 u28 28) u88 88) u98 98),(R u36 Z156 36)⟩,⟨Z1004,(R Z5189 u112 112),Z1004,Z1004⟩,⟨Z2142,(R Z6116 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3232 63),(R (R Z6804 u88 88) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4778,(R (R Z7633 u28 28) u98 98),(R u79 Z346 79)⟩,⟨(R Z1362 u28 28),Z5456,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2374 u38 38),(R Z6343 u118 118),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3434,(R (R Z6878 u110 110) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4918 u56 56) u76 76),(R (R Z7724 u44 44) u116 116),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5730,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2750 u118 118),(R Z6539 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3656,(R Z7088 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z741 15),Z5061,(R (R Z7852 u116 116) u118 118),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),Z5970,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3019 63),(R Z6700 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3873,(R (R Z7340 u28 28) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4644,(R (R Z7525 u88 88) u98 98),(R u1 Z195 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5244 u56 56),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6155 u110 110),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u127 Z3255 127),(R Z6822 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z386,Z4831,(R (R Z7651 u28 28) u98 98),Z386⟩,⟨Z1427,(R Z5495 u112 112),Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z6929 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z621 15),(R Z4955 u76 76),(R (R Z7749 u44 44) u98 98),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),Z5752,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2850 127),(R (R Z6564 u98 98) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,(R Z7112 u28 28),Z3704,Z3704⟩⟩,⟨⟨Z758,Z5097,Z758,Z758⟩,⟨Z2006,Z5999,Z2006,Z2006⟩,⟨Z3082,(R Z6727 u110 110),Z3082,Z3082⟩,⟨Z4020,(R (R Z7389 u44 44) u116 116),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,(R Z7396 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),Z5115,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,(R Z6011 u44 44),Z2015,Z2015⟩,⟨Z3100,(R Z6734 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z213 1),(R Z4684 u56 56),(R (R Z7530 u88 88) u98 98),(R u1 Z213 1)⟩,⟨Z1129,(R Z5255 u56 56),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z6163 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z6827 u28 28) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4838,(R (R Z7657 u28 28) u116 116),(R Z400 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5504 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2528 113),(R Z6412 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R (R Z6949 u88 88) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R Z4964 u76 76),(R (R Z7754 u44 44) u98 98),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5828 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6584 u44 44),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3719,(R Z7117 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4119 u76 76),(R Z7434 u98 98),(R u1 Z36 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5140,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z2072 102),Z6039,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3151 127),Z6768,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4743 u76 76),(R (R Z7563 u88 88) u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),Z5296,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6262,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3299 127),(R (R Z6843 u44 44) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4881,(R (R (R Z7679 u28 28) u44 44) u116 116),(R u65 Z446 65)⟩,⟨Z1495,(R (R Z5647 u56 56) u112 112),Z1495,Z1495⟩,⟨Z2594,(R Z6459 u28 28),Z2594,Z2594⟩,⟨Z3572,(R Z6994 u98 98),Z3572,Z3572⟩⟩,⟨⟨Z690,(R Z5007 u76 76),(R Z7777 u44 44),Z690⟩,⟨Z1811,(R Z5851 u56 56),Z1811,Z1811⟩,⟨(R u113 Z2958 113),(R Z6635 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,(R Z7155 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4328,(R (R Z7480 u44 44) u116 116),(R u65 Z116 65)⟩,⟨(R Z966 u81 81),Z5176,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2121,(R Z6088 u110 110),Z2121,Z2121⟩,⟨Z3198,(R Z6793 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z308 15),Z4763,(R (R Z7592 u44 44) u98 98),(R u15 Z308 15)⟩,⟨(R u26 Z1294 26),Z5436,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2351,(R Z6310 u98 98),Z2351,Z2351⟩,⟨Z3378,(R Z6866 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z503,Z4903,(R (R Z7695 u98 98) u118 118),Z503⟩,⟨Z1529,(R (R Z5702 u56 56) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2701 49),(R Z6521 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3620,(R Z7063 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5048 u56 56) u76 76),(R Z7836 u44 44),(R Z722 u110 110)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5872 u56 56),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z3002,(R (R Z6680 u44 44) u116 116),Z3002,Z3002⟩,⟨Z3845,(R Z7309 u88 88),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4524,(R (R (R Z7508 u28 28) u88 88) u110 110),(R u36 Z161 36)⟩,⟨(R Z1045 u22 22),Z5210,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2153,Z6128,Z2153,Z2153⟩,⟨(R u63 Z3239 63),Z6809,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z365,Z4783,(R (R Z7639 u28 28) u110 110),Z365⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6360 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R Z6887 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z555 79),(R Z4925 u76 76),(R Z7729 u110 110),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5740 u56 56),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6548 u98 98),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3680,(R (R Z7093 u88 88) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z746 79),Z5068,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z5980,Z1923,Z1923⟩,⟨(R u127 Z3045 127),(R Z6707 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3881,(R Z7353 u98 98),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4064 u76 76),(R (R Z7406 u44 44) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z5121,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,(R Z6018 u116 116),Z2027,Z2027⟩,⟨Z3110,(R Z6738 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4712 u56 56) u112 112),(R (R Z7537 u88 88) u118 118),(R u65 Z227 65)⟩,⟨Z1153,Z5261,Z1153,Z1153⟩,⟨Z2223,Z6242,Z2223,Z2223⟩,⟨Z3264,Z6831,Z3264,Z3264⟩⟩,⟨⟨(R Z404 u88 88),Z4847,(R (R Z7662 u28 28) u44 44),(R Z404 u88 88)⟩,⟨Z1464,Z5508,Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6434 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,(R Z6971 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4987 u76 76) u112 112),(R Z7758 u98 98),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5835 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2920 49),(R Z6591 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3735,(R Z7125 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4148,(R Z7447 u98 98),(R u1 Z42 1)⟩,⟨Z941,(R Z5144 u112 112),Z941,Z941⟩,⟨Z2089,(R Z6054 u28 28),Z2089,Z2089⟩,⟨(R u127 Z3162 127),(R Z6775 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4747 u76 76) u112 112),(R (R Z7568 u28 28) u98 98),(R u86 Z281 86)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨Z2303,(R Z6278 u110 110),Z2303,Z2303⟩,⟨Z3320,(R Z6847 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z452 65),Z4888,(R (R (R Z7683 u28 28) u110 110) u118 118),(R u65 Z452 65)⟩,⟨Z1500,(R Z5651 u56 56),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R (R Z6483 u28 28) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7004 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z694,(R Z5011 u76 76),(R (R Z7789 u44 44) u118 118),Z694⟩,⟨(R Z1815 u100 100),(R Z5858 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u26 Z2969 26),(R Z6656 u44 44),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3793,Z7162,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4364,(R (R Z7489 u28 28) u88 88),(R u65 Z127 65)⟩,⟨Z976,Z5181,Z976,Z976⟩,⟨Z2130,(R Z6095 u118 118),Z2130,Z2130⟩,⟨Z3216,(R Z6797 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z331 79),Z4767,(R Z7596 u98 98),(R u79 Z331 79)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),Z5443,(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨Z2358,Z6319,Z2358,Z2358⟩,⟨Z3395,(R Z6871 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4909 u76 76),(R Z7702 u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1536,(R Z5706 u56 56),Z1536,Z1536⟩,⟨(R u49 Z2719 49),(R Z6528 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R Z7072 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5052 u76 76) u112 112),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),Z5955,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3012,(R Z6686 u44 44),Z3012,Z3012⟩,⟨Z3859,(R (R Z7317 u88 88) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4539 u112 112),(R (R Z7512 u88 88) u98 98),(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),(R Z5219 u56 56),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2159 u44 44),Z6135,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6815 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z372,Z4806,(R (R Z7643 u28 28) u98 98),Z372⟩,⟨Z1381,(R Z5485 u56 56),Z1381,Z1381⟩,⟨(R Z2475 u44 44),(R Z6375 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3456,(R Z6896 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R Z586 u28 28),(R Z4931 u76 76),(R Z7735 u98 98),(R Z586 u28 28)⟩,⟨(R Z1629 u28 28),(R Z5744 u56 56),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u127 Z2834 127),(R (R Z6556 u98 98) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R Z7102 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z750 79),Z5072,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),Z5987,(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118)⟩,⟨(R u127 Z3056 127),Z6715,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3885,(R (R Z7358 u98 98) u110 110),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4092 u76 76),(R Z7420 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z5125,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z2035 36),(R Z6023 u118 118),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z3119 u116 116),(R Z6743 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4728 u56 56),(R (R Z7552 u44 44) u88 88),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5266,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,(R Z6248 u28 28),Z2237,Z2237⟩,⟨(R u63 Z3270 63),(R Z6835 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4853,(R (R Z7670 u28 28) u116 116),(R u1 Z411 1)⟩,⟨Z1471,Z5606,Z1471,Z1471⟩,⟨Z2541,(R Z6444 u118 118),Z2541,Z2541⟩,⟨Z3545,(R (R Z6978 u28 28) u110 110),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z660 79),(R Z4995 u76 76),(R (R Z7762 u44 44) u98 98),(R u79 Z660 79)⟩,⟨Z1765,(R Z5840 u56 56),Z1765,Z1765⟩,⟨(R u113 Z2940 113),Z6603,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,(R Z7131 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4176 u112 112),(R (R Z7451 u98 98) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z950,Z5166,Z950,Z950⟩,⟨Z2107,(R Z6063 u98 98),Z2107,Z2107⟩,⟨(R u127 Z3166 127),(R Z6779 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4751,(R (R Z7576 u28 28) u118 118),(R u86 Z287 86)⟩,⟨Z1274,Z5306,Z1274,Z1274⟩,⟨Z2338,(R Z6286 u118 118),Z2338,Z2338⟩,⟨Z3325,(R Z6852 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u26 Z465 26),(R Z4894 u112 112),(R (R Z7687 u28 28) u118 118),(R u26 Z465 26)⟩,⟨(R u26 Z1506 26),(R Z5660 u56 56),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2635 113),(R Z6491 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R Z7024 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z702,(R Z5034 u76 76),(R Z7795 u116 116),Z702⟩,⟨(R u36 Z1822 36),(R (R Z5863 u56 56) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u26 Z2978 26),(R Z6664 u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3810,(R (R Z7167 u110 110) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z139,Z4452,(R (R Z7497 u88 88) u110 110),Z139⟩,⟨(R (R Z994 u18 18) u28 28),Z5186,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z2135,Z6110,Z2135,Z2135⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z6801 u44 44) u88 88),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4773,(R Z7626 u44 44),(R u79 Z341 79)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),(R Z5451 u56 56),(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨Z2367,(R Z6338 u116 116),Z2367,Z2367⟩,⟨Z3420,(R (R Z6875 u44 44) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z513 15),(R Z4915 u76 76),(R Z7719 u110 110),(R u15 Z513 15)⟩,⟨(R u86 Z1546 86),Z5727,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2743 113),(R Z6535 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R (R Z7083 u28 28) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z734 15),(R Z5056 u76 76),(R (R Z7847 u44 44) u116 116),(R u15 Z734 15)⟩,⟨Z1897,Z5966,Z1897,Z1897⟩,⟨(R Z3016 u90 90),(R (R Z6695 u110 110) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z3864,(R (R Z7333 u28 28) u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4552,(R Z7521 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1063,Z5240,Z1063,Z1063⟩,⟨Z2166,Z6147,Z2166,Z2166⟩,⟨(R u127 Z3252 127),(R (R Z6819 u28 28) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z378,Z4811,(R (R (R Z7648 u28 28) u98 98) u110 110),Z378⟩,⟨Z1392,(R Z5491 u56 56),Z1392,Z1392⟩,⟨(R Z2479 u44 44),(R (R Z6388 u88 88) u110 110),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3465,(R Z6920 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4935 u76 76),(R (R Z7739 u98 98) u118 118),(R (R Z590 u28 28) u44 44)⟩,⟨Z1645,(R Z5749 u112 112),Z1645,Z1645⟩,⟨(R u127 Z2846 127),(R (R Z6561 u98 98) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R Z7109 u28 28),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z754 79),Z5094,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,Z5994,Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z6721 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3992,(R Z7367 u116 116),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4108 u76 76) u112 112),(R (R Z7429 u28 28) u44 44),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5134 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6030,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u63 Z3127 63),Z6747,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z258,(R Z4736 u76 76),(R (R (R Z7557 u44 44) u88 88) u110 110),Z258⟩,⟨Z1187,Z5290,Z1187,Z1187⟩,⟨Z2271,(R Z6254 u98 98),Z2271,Z2271⟩,⟨(R u127 Z3292 127),(R Z6839 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4857,(R (R Z7674 u28 28) u110 110),(R u65 Z434 65)⟩,⟨Z1490,(R Z5634 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2546 49),(R (R Z6454 u28 28) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3563,(R Z6987 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z682,(R Z5001 u76 76),(R (R (R Z7766 u98 98) u116 116) u118 118),Z682⟩,⟨Z1791,(R (R Z5847 u56 56) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2952 113),(R Z6618 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,(R (R Z7135 u98 98) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,Z4247,(R Z7475 u110 110),Z88⟩,⟨Z960,Z5171,Z960,Z960⟩,⟨Z2112,Z6079,Z2112,Z2112⟩,⟨Z3194,Z6784,Z3194,Z3194⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4757,(R Z7584 u110 110),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5310 u56 56),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2344 u110 110),Z6292,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,(R Z6860 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z475 26),(R Z4899 u112 112),(R Z7691 u98 98),(R u26 Z475 26)⟩,⟨(R u26 Z1513 26),(R Z5690 u56 56),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u36 Z2663 36),(R Z6516 u44 44),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3615,(R (R Z7034 u116 116) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z718,(R Z5040 u76 76),(R (R Z7824 u44 44) u116 116),Z718⟩,⟨(R u36 Z1830 36),Z5868,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2986,(R (R Z6675 u44 44) u110 110),Z2986,Z2986⟩,⟨Z3816,(R Z7171 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4468,(R (R Z7503 u28 28) u88 88),(R u36 Z157 36)⟩,⟨(R u82 Z1010 82),(R Z5190 u56 56),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2143,Z6119,Z2143,Z2143⟩,⟨(R u63 Z3233 63),(R Z6805 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z349,Z4779,(R Z7634 u28 28),Z349⟩,⟨(R Z1363 u28 28),Z5457,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6344 u118 118),Z2401,Z2401⟩,⟨Z3436,(R Z6880 u110 110),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z524 15),(R Z4919 u76 76),(R (R Z7725 u44 44) u118 118),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5731,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6543 u98 98),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3661,(R Z7089 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z742 79),Z5062,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1905 102),Z5971,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3023 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3874,(R Z7342 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4648,(R (R (R Z7526 u44 44) u88 88) u98 98),(R u1 Z199 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5246,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z6156 u110 110),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u127 Z3256 127),(R Z6823 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z390,(R Z4834 u112 112),(R Z7652 u28 28),Z390⟩,⟨Z1429,(R Z5496 u56 56),Z1429,Z1429⟩,⟨(R u49 Z2524 49),(R (R Z6396 u88 88) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z6936 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z622 15),(R Z4958 u76 76),(R (R Z7750 u98 98) u110 110),(R u15 Z622 15)⟩,⟨Z1655,(R Z5819 u112 112),Z1655,Z1655⟩,⟨(R u127 Z2852 127),(R Z6566 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,(R (R Z7113 u28 28) u44 44),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z759 15),(R Z5098 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2007,Z6003,Z2007,Z2007⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6728 u116 116),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z4024,(R (R Z7390 u44 44) u118 118),Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R (R Z7399 u28 28) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z5116,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2022,(R Z6012 u44 44),Z2022,Z2022⟩,⟨Z3101,Z6735,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z221 65),Z4688,(R (R Z7534 u44 44) u88 88),(R u65 Z221 65)⟩,⟨Z1130,Z5256,Z1130,Z1130⟩,⟨Z2217,(R Z6164 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3261 127),(R Z6828 u28 28),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z401,Z4842,(R (R Z7658 u28 28) u118 118),Z401⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5505 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2530 113),Z6416,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z6950 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z646 79),(R Z4965 u76 76),(R (R Z7755 u98 98) u110 110),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5832 u56 56) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6587 u110 110),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3721,(R Z7118 u98 98),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4120 u76 76),(R Z7441 u116 116),(R u1 Z37 1)⟩,⟨Z917,Z5141,Z917,Z917⟩,⟨(R (R Z2081 u100 100) u112 112),Z6040,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3152 127),(R Z6769 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4744 u76 76),(R (R (R Z7564 u88 88) u116 116) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1204 u22 22) u56 56),Z5297,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2295,Z6263,Z2295,Z2295⟩,⟨(R Z3316 u112 112),(R (R Z6844 u98 98) u110 110),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u65 Z447 65),Z4882,(R (R (R Z7680 u28 28) u44 44) u118 118),(R u65 Z447 65)⟩,⟨Z1496,(R Z5648 u112 112),Z1496,Z1496⟩,⟨(R u49 Z2597 49),(R Z6460 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3574,(R (R Z6996 u44 44) u98 98),Z3574,Z3574⟩⟩,⟨⟨Z691,(R (R Z5008 u76 76) u112 112),(R Z7779 u116 116),Z691⟩,⟨(R Z1812 u100 100),Z5852,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2961,(R Z6639 u110 110),Z2961,Z2961⟩,⟨Z3769,(R Z7158 u44 44),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4355 u112 112),(R (R Z7483 u110 110) u116 116),(R u65 Z117 65)⟩,⟨(R Z967 u81 81),Z5177,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2122,(R Z6090 u116 116),Z2122,Z2122⟩,⟨Z3199,(R (R Z6794 u28 28) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z309 15),(R Z4764 u112 112),(R (R Z7593 u98 98) u110 110),(R u15 Z309 15)⟩,⟨(R u26 Z1295 26),(R Z5439 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2352,(R Z6311 u98 98),Z2352,Z2352⟩,⟨Z3380,Z6868,Z3380,Z3380⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4904 u76 76),(R Z7696 u98 98),(R (R Z506 u76 76) u90 90)⟩,⟨Z1530,(R Z5703 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2706 49),(R Z6522 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,(R Z7064 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R Z723 u110 110),(R Z5049 u76 76),(R (R Z7837 u110 110) u116 116),(R Z723 u110 110)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5915 u98 98),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z3003,(R (R Z6682 u44 44) u118 118),Z3003,Z3003⟩,⟨Z3847,(R (R Z7310 u88 88) u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z162,Z4528,(R (R (R Z7509 u28 28) u88 88) u116 116),Z162⟩,⟨(R Z1046 u22 22),Z5211,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,(R Z6130 u98 98),Z2154,Z2154⟩,⟨(R u63 Z3241 63),Z6812,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z366,Z4800,(R (R Z7640 u28 28) u116 116),Z366⟩,⟨Z1371,Z5463,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6362 u88 88) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,(R Z6889 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z556 79),(R Z4926 u76 76),(R (R Z7730 u116 116) u118 118),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5741,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R (R Z6551 u44 44) u98 98),Z2806,Z2806⟩,⟨Z3682,(R Z7094 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z747 79),(R Z5069 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1954 102),(R Z5983 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3049 127),(R Z6708 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3882,(R Z7355 u98 98),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4072 u76 76),(R (R Z7407 u88 88) u110 110),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z5122,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,(R Z6019 u116 116),Z2028,Z2028⟩,⟨Z3113,Z6739,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z233 65),(R Z4716 u112 112),(R (R Z7542 u88 88) u110 110),(R u65 Z233 65)⟩,⟨Z1155,Z5262,Z1155,Z1155⟩,⟨Z2224,Z6243,Z2224,Z2224⟩,⟨(R u63 Z3265 63),Z6832,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4848,(R (R Z7663 u28 28) u110 110),(R Z405 u88 88)⟩,⟨Z1468,Z5602,Z1468,Z1468⟩,⟨(R u113 Z2535 113),(R Z6436 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,(R (R Z6972 u28 28) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4988 u56 56) u76 76),(R (R (R Z7759 u44 44) u98 98) u110 110),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5836 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2921 49),(R Z6595 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3742,Z7127,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4168,(R (R Z7448 u44 44) u98 98),(R u1 Z44 1)⟩,⟨Z943,(R Z5145 u56 56),Z943,Z943⟩,⟨Z2090,(R Z6056 u28 28),Z2090,Z2090⟩,⟨(R u127 Z3163 127),(R Z6776 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4748 u56 56) u76 76),(R (R Z7573 u28 28) u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1236 26),(R Z5303 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2304,(R Z6280 u110 110),Z2304,Z2304⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩,⟨⟨Z455,(R Z4890 u112 112),(R (R Z7684 u28 28) u110 110),Z455⟩,⟨(R u26 Z1501 26),Z5652,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2632 113),(R (R Z6484 u28 28) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7006 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z695,(R Z5029 u76 76),(R (R Z7791 u110 110) u116 116),Z695⟩,⟨Z1817,(R Z5859 u112 112),Z1817,Z1817⟩,⟨(R u26 Z2972 26),(R Z6659 u110 110),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3794,(R (R Z7163 u44 44) u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4368,(R Z7490 u88 88),(R u65 Z128 65)⟩,⟨Z977,(R Z5183 u112 112),Z977,Z977⟩,⟨Z2131,(R Z6096 u118 118),Z2131,Z2131⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6798 u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4769,(R Z7602 u116 116),(R u79 Z334 79)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z5447,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨Z2360,Z6323,Z2360,Z2360⟩,⟨Z3397,(R Z6872 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R Z510 u90 90),(R Z4910 u76 76),(R Z7708 u110 110),(R Z510 u90 90)⟩,⟨(R u86 Z1540 86),Z5707,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2724,Z6530,Z2724,Z2724⟩,⟨Z3639,(R Z7077 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5053 u76 76) u112 112),(R (R (R Z7844 u44 44) u110 110) u118 118),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),Z5958,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3013 u90 90),(R Z6688 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3860,(R Z7319 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4540 u112 112),(R (R Z7517 u44 44) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),Z5220,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2160 u44 44),Z6136,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6816 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z375,Z4807,(R (R Z7645 u28 28) u98 98),Z375⟩,⟨Z1382,Z5486,Z1382,Z1382⟩,⟨(R Z2476 u44 44),(R (R Z6382 u44 44) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3458,(R Z6897 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R Z587 u44 44),(R Z4932 u76 76),(R (R Z7736 u44 44) u98 98),(R Z587 u44 44)⟩,⟨Z1630,Z5746,Z1630,Z1630⟩,⟨(R u127 Z2837 127),(R (R Z6558 u98 98) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R Z7104 u116 116),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z751 79),Z5089,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R Z5990 u98 98),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118)⟩,⟨(R u127 Z3057 127),(R Z6717 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3886,(R (R Z7359 u98 98) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4096 u76 76),(R Z7423 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z5126,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z2037 36),Z6026,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3121 u116 116),(R Z6744 u110 110),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z244,Z4732,(R (R Z7553 u88 88) u110 110),Z244⟩,⟨(R Z1177 u88 88),Z5267,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,Z6250,Z2238,Z2238⟩,⟨(R u63 Z3271 63),(R Z6836 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4854,(R (R Z7671 u28 28) u118 118),(R u1 Z414 1)⟩,⟨Z1478,Z5607,Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6448,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3546,(R (R Z6979 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z669,(R (R Z4998 u76 76) u112 112),(R (R (R Z7763 u98 98) u110 110) u116 116),Z669⟩,⟨(R u36 Z1770 36),(R Z5843 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2943 113),(R Z6610 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,(R (R Z7132 u44 44) u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4180 u56 56),(R Z7452 u98 98),(R u65 Z66 65)⟩,⟨Z951,(R Z5168 u112 112),Z951,Z951⟩,⟨Z2108,Z6067,Z2108,Z2108⟩,⟨Z3175,(R Z6781 u28 28),Z3175,Z3175⟩⟩,⟨⟨(R u102 Z288 102),Z4753,(R Z7577 u28 28),(R u102 Z288 102)⟩,⟨Z1277,(R (R Z5307 u56 56) u112 112),Z1277,Z1277⟩,⟨Z2340,(R Z6287 u118 118),Z2340,Z2340⟩,⟨Z3326,(R Z6853 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u26 Z471 26),(R Z4895 u56 56),(R Z7688 u98 98),(R u26 Z471 26)⟩,⟨(R u26 Z1507 26),Z5661,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2636 113),(R Z6494 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,(R (R Z7027 u44 44) u110 110),Z3596,Z3596⟩⟩,⟨⟨Z703,(R Z5035 u76 76),(R (R Z7808 u44 44) u110 110),Z703⟩,⟨(R u36 Z1824 36),(R Z5864 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u26 Z2980 26),(R Z6667 u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3811,(R (R Z7168 u110 110) u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z141,(R Z4456 u112 112),(R (R Z7498 u88 88) u116 116),Z141⟩,⟨(R u82 Z998 82),(R (R Z5187 u56 56) u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2136,(R Z6114 u88 88),Z2136,Z2136⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z6802 u88 88) u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4776,(R (R Z7627 u110 110) u116 116),(R u79 Z343 79)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨(R Z2369 u38 38),(R Z6339 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3432,(R (R Z6876 u44 44) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z517 15),(R Z4916 u76 76),Z7722,(R u15 Z517 15)⟩,⟨(R Z1549 u90 90),(R Z5728 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2744 113),(R Z6536 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,(R Z7084 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z735 15),Z5058,(R (R (R Z7849 u110 110) u116 116) u118 118),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),Z5967,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z3017 u90 90),(R (R Z6696 u110 110) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z3866,(R (R Z7338 u28 28) u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4636 u112 112),(R (R Z7522 u88 88) u98 98),(R (R Z193 u76 76) u100 100)⟩,⟨Z1069,Z5241,Z1069,Z1069⟩,⟨Z2172,(R Z6150 u44 44),Z2172,Z2172⟩,⟨(R u127 Z3253 127),(R Z6820 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z379,Z4812,(R (R (R Z7649 u28 28) u98 98) u116 116),Z379⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3467,(R Z6922 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4936 u76 76),(R Z7740 u98 98),(R (R Z591 u28 28) u44 44)⟩,⟨Z1651,(R Z5750 u56 56),Z1651,Z1651⟩,⟨(R u127 Z2847 127),(R (R Z6562 u98 98) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R Z7110 u28 28),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z755 79),Z5095,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,Z5995,Z2002,Z2002⟩,⟨Z3071,Z6722,Z3071,Z3071⟩,⟨Z4000,(R Z7385 u116 116),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4112 u56 56) u76 76),(R (R Z7430 u28 28) u110 110),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z5135 u56 56),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z2059 102),Z6031,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3128 63),Z6764,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4738 u76 76),(R (R (R Z7558 u44 44) u88 88) u116 116),(R Z268 u22 22)⟩,⟨Z1188,Z5291,Z1188,Z1188⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6255 u98 98),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3294 127),(R Z6840 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4858,(R (R Z7675 u28 28) u116 116),(R u65 Z437 65)⟩,⟨Z1491,(R Z5635 u56 56),Z1491,Z1491⟩,⟨(R u49 Z2547 49),(R (R Z6455 u28 28) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3564,(R Z6988 u110 110),Z3564,Z3564⟩⟩,⟨⟨Z686,(R Z5004 u76 76),(R (R Z7767 u98 98) u116 116),Z686⟩,⟨Z1808,(R Z5848 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2953 113),(R Z6619 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3762,(R Z7136 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4248,(R Z7476 u116 116),(R u1 Z91 1)⟩,⟨Z961,Z5173,Z961,Z961⟩,⟨Z2113,(R Z6082 u44 44),Z2113,Z2113⟩,⟨Z3195,(R Z6788 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4760,(R Z7585 u116 116),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5311 u56 56),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2345 u110 110),(R Z6294 u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,Z6862,Z3373,Z3373⟩⟩,⟨⟨(R u26 Z478 26),(R Z4900 u112 112),(R (R Z7692 u44 44) u98 98),(R u26 Z478 26)⟩,⟨Z1516,Z5692,Z1516,Z1516⟩,⟨(R u36 Z2667 36),(R Z6518 u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3616,(R Z7035 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z719 u110 110),(R Z5041 u76 76),(R (R Z7827 u110 110) u116 116),(R Z719 u110 110)⟩,⟨(R u36 Z1831 36),(R (R Z5869 u56 56) u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2992,(R (R Z6676 u44 44) u110 110),Z2992,Z2992⟩,⟨Z3817,(R Z7304 u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z158,Z4472,(R (R Z7505 u28 28) u88 88),Z158⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5191 u56 56),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2144,(R Z6122 u28 28),Z2144,Z2144⟩,⟨(R u63 Z3234 63),(R Z6806 u28 28),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z353,(R Z4780 u112 112),(R Z7635 u28 28),Z353⟩,⟨(R Z1364 u28 28),Z5458,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3437,(R (R Z6881 u116 116) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z531 15),(R Z4920 u76 76),(R Z7726 u44 44),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5735 u56 56),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6544 u98 98),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3663,(R (R Z7090 u44 44) u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z743 79),Z5065,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1906 102),(R Z5974 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3024 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3875,(R Z7343 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4660 u112 112),(R (R (R Z7527 u88 88) u98 98) u110 110),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),Z5247,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6158 u116 116),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z6824 u28 28) u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z392,(R Z4835 u56 56),(R Z7653 u28 28),Z392⟩,⟨Z1438,(R Z5499 u112 112),Z1438,Z1438⟩,⟨(R u113 Z2525 113),(R Z6398 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R Z6942 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z630 15),(R Z4959 u76 76),(R (R Z7751 u98 98) u116 116),(R u15 Z630 15)⟩,⟨(R Z1656 u88 88),(R Z5820 u56 56),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2855,(R Z6567 u98 98),Z2855,Z2855⟩,⟨Z3708,(R (R Z7114 u28 28) u110 110),Z3708,Z3708⟩⟩,⟨⟨(R u15 Z760 15),(R Z5099 u56 56),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2009,Z6004,Z2009,Z2009⟩,⟨(R (R Z3095 u28 28) u44 44),Z6730,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z4028,(R Z7391 u44 44),Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u76 76),(R Z7400 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z5119,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2024,(R Z6015 u110 110),Z2024,Z2024⟩,⟨Z3107,(R Z6736 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z225 65),(R Z4696 u112 112),(R (R Z7535 u88 88) u110 110),(R u65 Z225 65)⟩,⟨Z1133,Z5257,Z1133,Z1133⟩,⟨Z2218,Z6234,Z2218,Z2218⟩,⟨(R u127 Z3262 127),(R Z6829 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4845 u112 112),(R Z7659 u28 28),(R Z402 u88 88)⟩,⟨Z1447,(R Z5506 u56 56),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z6430 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,(R (R Z6954 u44 44) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R Z4980 u76 76),(R (R Z7756 u98 98) u116 116),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5833 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6588 u110 110),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3722,Z7119,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R Z7444 u98 98),(R u1 Z39 1)⟩,⟨Z922,Z5142,Z922,Z922⟩,⟨Z2083,Z6044,Z2083,Z2083⟩,⟨(R u127 Z3153 127),Z6773,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z275,(R Z4745 u76 76),(R (R Z7565 u88 88) u116 116),Z275⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5299 u112 112),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2300,Z6267,Z2300,Z2300⟩,⟨Z3317,(R (R Z6845 u98 98) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),(R Z4885 u112 112),(R (R Z7681 u28 28) u44 44),(R u65 Z449 65)⟩,⟨Z1497,(R Z5649 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2598 49),(R (R Z6474 u28 28) u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3575,(R (R Z6998 u98 98) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z692,(R (R Z5009 u56 56) u76 76),(R (R Z7787 u44 44) u110 110),Z692⟩,⟨(R Z1813 u100 100),(R Z5853 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2965,(R Z6643 u116 116),Z2965,Z2965⟩,⟨Z3773,(R Z7159 u110 110),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4356 u112 112),(R (R Z7486 u116 116) u118 118),(R u65 Z118 65)⟩,⟨(R Z969 u81 81),Z5178,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2125,(R Z6091 u116 116),Z2125,Z2125⟩,⟨Z3200,(R Z6795 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z320 15),(R Z4765 u56 56),(R (R Z7594 u98 98) u116 116),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),(R Z5440 u56 56),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2354,(R Z6312 u98 98),Z2354,Z2354⟩,⟨Z3392,(R Z6869 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R Z507 u76 76),(R Z4906 u76 76),(R Z7700 u44 44),(R Z507 u76 76)⟩,⟨(R u86 Z1534 86),(R Z5704 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2707 49),(R Z6524 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,(R Z7065 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z726 15),(R Z5050 u76 76),(R Z7839 u110 110),(R u15 Z726 15)⟩,⟨Z1871,(R Z5943 u116 116),Z1871,Z1871⟩,⟨Z3005,(R (R Z6683 u44 44) u118 118),Z3005,Z3005⟩,⟨Z3854,(R Z7314 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z173,Z4532,(R (R (R Z7510 u28 28) u88 88) u118 118),Z173⟩,⟨(R Z1048 u22 22),Z5215,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R Z6131 u98 98),Z2155,Z2155⟩,⟨(R u63 Z3242 63),(R Z6813 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z367,Z4801,(R (R Z7641 u28 28) u118 118),Z367⟩,⟨Z1375,Z5481,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6363 u88 88) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,(R Z6891 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z557 79),(R Z4929 u76 76),(R Z7731 u116 116),(R u79 Z557 79)⟩,⟨Z1606,Z5742,Z1606,Z1606⟩,⟨(R u63 Z2821 63),(R (R Z6552 u44 44) u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3683,(R Z7095 u28 28),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z748 79),(R Z5070 u56 56),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),(R Z5984 u28 28),(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118)⟩,⟨(R u127 Z3050 127),(R Z6712 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3883,(R Z7356 u98 98),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4076 u76 76),(R (R Z7408 u88 88) u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z5123 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z6020 u116 116),Z2029,Z2029⟩,⟨Z3116,Z6741,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z237 65),(R Z4720 u112 112),(R (R Z7543 u88 88) u116 116),(R u65 Z237 65)⟩,⟨Z1167,(R Z5264 u112 112),Z1167,Z1167⟩,⟨Z2229,Z6244,Z2229,Z2229⟩,⟨(R u63 Z3267 63),Z6833,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z406,Z4851,(R (R Z7664 u28 28) u116 116),Z406⟩,⟨Z1469,(R Z5604 u112 112),Z1469,Z1469⟩,⟨(R u113 Z2537 113),(R Z6438 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,(R Z6973 u28 28),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z658 79),(R Z4990 u76 76),(R (R (R Z7760 u44 44) u98 98) u116 116),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5837,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2927 49),(R Z6596 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3745,(R Z7128 u98 98),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4173 u112 112),(R (R Z7449 u98 98) u110 110),(R u65 Z62 65)⟩,⟨Z948,Z5146,Z948,Z948⟩,⟨Z2104,Z6060,Z2104,Z2104⟩,⟨(R u127 Z3164 127),(R Z6777 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z284,(R Z4749 u76 76),(R (R Z7574 u28 28) u110 110),Z284⟩,⟨Z1254,(R Z5304 u56 56),Z1254,Z1254⟩,⟨Z2318,(R Z6282 u116 116),Z2318,Z2318⟩,⟨Z3322,Z6849,Z3322,Z3322⟩⟩,⟨⟨Z459,(R Z4891 u56 56),(R (R (R Z7685 u28 28) u116 116) u118 118),Z459⟩,⟨Z1503,Z5656,Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R (R Z6486 u28 28) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R Z7007 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z696,(R (R Z5032 u76 76) u112 112),(R (R Z7792 u110 110) u118 118),Z696⟩,⟨(R u36 Z1819 36),(R Z5861 u56 56),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2976,(R Z6660 u110 110),Z2976,Z2976⟩,⟨Z3797,(R (R Z7164 u44 44) u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4428,(R (R Z7491 u88 88) u98 98),(R u65 Z129 65)⟩,⟨Z980,(R Z5184 u56 56),Z980,Z980⟩,⟨Z2133,Z6100,Z2133,Z2133⟩,⟨(R Z3225 u118 118),(R Z6799 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4771,(R Z7620 u116 116),(R u79 Z335 79)⟩,⟨(R (R u26 Z1311 26) u28 28),Z5449,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2361,(R Z6330 u44 44),Z2361,Z2361⟩,⟨Z3399,Z6873,Z3399,Z3399⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4913 u76 76),(R Z7709 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨(R u86 Z1541 86),Z5725,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2738 113),Z6532,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7078 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5054 u56 56) u76 76),(R (R Z7845 u44 44) u110 110),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z5959,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3014 u90 90),(R (R Z6691 u110 110) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3861,(R Z7320 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4544 u56 56),(R (R Z7518 u88 88) u110 110),(R Z190 u100 100)⟩,⟨(R u86 Z1057 86),Z5221,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2162 u44 44),Z6139,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3250 127),Z6817,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z376,(R Z4809 u112 112),(R (R Z7646 u28 28) u98 98),Z376⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨(R Z2477 u44 44),(R (R Z6386 u88 88) u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3460,(R Z6898 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4933 u76 76) u112 112),(R (R Z7737 u98 98) u110 110),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1631 u28 28),(R (R Z5747 u56 56) u112 112),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u127 Z2840 127),(R (R Z6559 u98 98) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3690,(R Z7107 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z752 79),Z5090,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R Z5991 u98 98),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R Z6719 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3976 u76 76),(R (R Z7360 u98 98) u118 118),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4100 u76 76),(R (R Z7424 u28 28) u98 98),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5127,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z6027,Z2039,Z2039⟩,⟨(R Z3122 u116 116),(R Z6745 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z247,(R Z4733 u76 76),(R (R Z7554 u88 88) u116 116),Z247⟩,⟨(R Z1179 u88 88),(R Z5288 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,Z6251,Z2240,Z2240⟩,⟨(R u63 Z3274 63),(R Z6837 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4855 u112 112),(R Z7672 u28 28),(R u1 Z415 1)⟩,⟨Z1479,(R Z5628 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2543 49),(R Z6450 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3547,(R (R Z6980 u28 28) u118 118),Z3547,Z3547⟩⟩,⟨⟨Z671,(R (R Z4999 u56 56) u76 76),(R (R (R Z7764 u98 98) u110 110) u118 118),Z671⟩,⟨(R u36 Z1771 36),(R Z5844 u56 56),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2946 113),(R Z6611 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,(R (R Z7133 u98 98) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4184,(R Z7458 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z952,(R Z5169 u56 56),Z952,Z952⟩,⟨Z2109,Z6071,Z2109,Z2109⟩,⟨Z3177,Z6782,Z3177,Z3177⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4755,(R Z7578 u98 98),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1280,(R Z5308 u112 112),Z1280,Z1280⟩,⟨(R Z2342 u110 110),(R Z6288 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3328,(R Z6854 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z472,Z4897,(R Z7689 u98 98),Z472⟩,⟨Z1510,Z5662,Z1510,Z1510⟩,⟨(R Z2645 u116 116),(R Z6495 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3613,(R (R Z7028 u44 44) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z708,(R (R Z5038 u76 76) u112 112),(R (R Z7809 u44 44) u116 116),Z708⟩,⟨(R u36 Z1825 36),(R Z5865 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u26 Z2981 26),Z6672,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3813,(R Z7169 u110 110),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z146,(R Z4460 u56 56),(R (R Z7501 u28 28) u88 88),Z146⟩,⟨(R u82 Z999 82),(R Z5188 u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2141,(R Z6115 u88 88),Z2141,Z2141⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6803 u88 88) u116 116),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4777,(R Z7631 u116 116),(R u79 Z344 79)⟩,⟨Z1356,Z5453,Z1356,Z1356⟩,⟨(R Z2373 u38 38),(R Z6340 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3433,(R Z6877 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4917 u76 76) u112 112),(R (R Z7723 u44 44) u110 110),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5729 u56 56),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6538 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3654,(R (R Z7085 u88 88) u98 98),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z737 15),Z5060,(R (R Z7850 u110 110) u116 116),(R u15 Z737 15)⟩,⟨(R u102 Z1900 102),Z5968,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3018,(R Z6698 u110 110),Z3018,Z3018⟩,⟨Z3868,(R (R Z7339 u28 28) u110 110),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z194,(R Z4640 u56 56),(R (R Z7524 u88 88) u98 98),Z194⟩,⟨(R Z1075 u81 81),(R Z5243 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2178,(R Z6151 u44 44),Z2178,Z2178⟩,⟨(R u127 Z3254 127),(R Z6821 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z383,Z4827,(R (R (R Z7650 u28 28) u98 98) u118 118),Z383⟩,⟨Z1425,Z5493,Z1425,Z1425⟩,⟨(R u49 Z2514 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,(R Z6928 u110 110),Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z4954 u76 76),(R (R Z7746 u98 98) u118 118),Z618⟩,⟨(R Z1653 u88 88),(R Z5751 u56 56),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2849 127),(R (R Z6563 u98 98) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R Z7111 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z757 79),Z5096,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2004,Z5996,Z2004,Z2004⟩,⟨Z3073,(R Z6726 u44 44),Z3073,Z3073⟩,⟨Z4008,(R (R Z7388 u44 44) u110 110),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4116 u76 76),(R (R Z7431 u28 28) u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5136,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z2060 102),Z6032,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3137 63),(R Z6765 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4739 u76 76),(R (R Z7560 u44 44) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1190,(R Z5294 u112 112),Z1190,Z1190⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6256 u98 98),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3295 127),(R Z6841 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4879 u112 112),(R Z7677 u28 28),(R u65 Z440 65)⟩,⟨Z1492,(R Z5639 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2549 49),(R (R Z6456 u28 28) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R Z6989 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z688,(R Z5005 u76 76),(R (R Z7768 u98 98) u118 118),Z688⟩,⟨Z1809,(R Z5849 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2955 113),(R Z6623 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,(R Z7141 u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4320,Z7478,(R u1 Z104 1)⟩,⟨(R Z964 u81 81),(R Z5174 u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2115,(R Z6083 u44 44),Z2115,Z2115⟩,⟨Z3196,(R Z6790 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z300,Z4761,(R Z7588 u98 98),Z300⟩,⟨(R (R Z1286 u81 81) u90 90),Z5312,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2347,(R Z6302 u28 28),Z2347,Z2347⟩,⟨Z3375,(R Z6864 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z481,(R Z4901 u56 56),(R (R Z7693 u98 98) u110 110),Z481⟩,⟨(R u26 Z1519 26),(R Z5694 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2669 u56 56),(R Z6519 u110 110),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3618,(R Z7054 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5043 u76 76) u112 112),(R Z7831 u116 116),(R Z720 u110 110)⟩,⟨(R u36 Z1834 36),(R (R Z5870 u56 56) u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2994,(R (R Z6678 u44 44) u116 116),Z2994,Z2994⟩,⟨Z3823,(R Z7307 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4500 u112 112),(R (R Z7506 u28 28) u88 88),(R u36 Z159 36)⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨(R u63 Z3235 63),Z6807,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z356,(R Z4781 u56 56),(R Z7637 u28 28),Z356⟩,⟨(R Z1366 u28 28),(R Z5460 u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6354 u28 28) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3439,(R Z6882 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z550 79),(R Z4922 u76 76),(R (R Z7727 u110 110) u116 116),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5737,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6546 u98 98),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3665,(R (R Z7091 u88 88) u110 110),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z744 79),Z5066,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1907 102),(R Z5975 u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z3025 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3879,(R Z7349 u110 110),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4676,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5251,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6159 u116 116),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z6825 u28 28) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z394,Z4836,(R (R Z7655 u28 28) u44 44),Z394⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5500 u56 56),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6402 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R Z6943 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4962 u76 76) u112 112),(R (R Z7752 u98 98) u118 118),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),Z5822,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6568 u98 98),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3710,(R (R Z7115 u28 28) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z761 15),Z5100,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2010,Z6007,Z2010,Z2010⟩,⟨(R (R Z3096 u28 28) u44 44),Z6732,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨(R Z4036 u112 112),(R (R Z7392 u110 110) u116 116),(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33884 ok33884)
