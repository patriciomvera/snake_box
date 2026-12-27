import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34765 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981891930814890000) (lf 891794094777925652) (lf 90117)) (node (lf 123156108116112) (lf 100063611633688) (lf 8560199086184591867974) (lf 123156108116112)) (node (lf 133605361361107) (lf 1135024762164019286) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056315) (lf 1098986074036666436) (lf 2056315) (lf 2056315))) (node (node (lf 92368171745412) (lf 131952939393136) (lf 107756703416356) (lf 92368171745412)) (node (lf 11611226252) (lf 9298086840443081441308) (lf 11611226252) (lf 11611226252)) (node (lf 1126021967331868874) (lf 1004418175020449804) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249050849) (lf 972858892499451912) (lf 17249050849) (lf 17249050849))) (node (node (lf 9731956873) (lf 819734300642705424) (lf 801734196187250730) (lf 9731956873)) (node (lf 1107989974220161174) (lf 819750801236213806) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443580645) (lf 122608834625572) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 7748524298456525225992) (lf 3162419) (lf 3162419))) (node (node (lf 10537361547) (lf 927820696129224720) (lf 891813885987225656) (lf 10537361547)) (node (lf 127008023109831) (lf 8855446057362144362542) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 122608834625584) (lf 1974385) (lf 1974385)) (node (lf 3342685) (lf 118756651532300) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1597575) (lf 117660831105048) (lf 9002920916466635718676) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 117655797940248) (lf 118761349546066) (lf 88859811084653856798556166)) (node (lf 7852433429) (lf 1004384089891045384) (lf 7852433429) (lf 7852433429)) (node (lf 2072701) (lf 1044946177043005514) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 1008913531129298998) (lf 118760543928356) (lf 13624369291)) (node (lf 26941189333009) (lf 783720904437121064) (lf 26941189333009) (lf 26941189333009)) (node (lf 1567305452923551772) (lf 105013292875796) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 3244301) (lf 828737101985267720) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 8043483056850111528976) (lf 1098976173398310960) (lf 14161207443)) (node (lf 67624059232283) (lf 1080966176693944378) (lf 67624059232283) (lf 67624059232283)) (node (lf 1908841) (lf 134155384815652) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 9003056017858387312648) (lf 3375425) (lf 3375425))) (node (node (lf 4093878285) (lf 1134986279257047056) (lf 972888582535069752) (lf 4093878285)) (node (lf 1663051) (lf 1008906380142968886) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 882803389875388466) (lf 16846332147) (lf 16846332147)) (node (lf 3244397) (lf 1044953870201847820) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630683653) (lf 981891931620196380) (lf 127550328455204) (lf 4630683653)) (node (lf 31338833158153) (lf 8043537106642709839900) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098995421161226388) (lf 118756383383560) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056887) (lf 127558315868264) (lf 1056887) (lf 1056887))) (node (node (lf 10537279629) (lf 1008919577168183374) (lf 101158828245030) (lf 10537279629)) (node (lf 16308953267) (lf 8855220874082240544808) (lf 16308953267) (lf 16308953267)) (node (lf 843877) (lf 891794096455729172) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 909801896485978120) (lf 3424537) (lf 3424537))) (node (node (lf 10537312389) (lf 9297915697060171284496) (lf 134148203708464) (lf 10537312389)) (node (lf 68723570860061) (lf 117659287879766) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255283307) (lf 14497079334) (lf 8255283307) (lf 8255283307)) (node (lf 3260743) (lf 76969840771084) (lf 3260743) (lf 3260743))) (node (node (lf 778263) (lf 927833887449874456) (lf 107759387836476) (lf 778263)) (node (lf 13557596300) (lf 7896161339924160348238) (lf 13557596300) (lf 13557596300)) (node (lf 112434676557187077582389332) (lf 1004418177973239864) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3252619) (lf 81371108507668) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 100067102187574) (lf 127550328537124) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 7600842270470639566876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9076798002144061472918) (lf 76972189679628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023647) (lf 630578717843881992) (lf 2023647) (lf 2023647))) (node (node (lf 13892706443) (lf 1008926176385433690) (lf 118760409694246) (lf 13892706443)) (node (lf 16376070292) (lf 8265096200508301541416) (lf 16376070292) (lf 16376070292)) (node (lf 1925315) (lf 12818104356) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 882780298319200264) (lf 3309861) (lf 3309861))) (node (node (lf 14429905047) (lf 7895990169053459496976) (lf 1098989367538040880) (lf 14429905047)) (node (lf 581699) (lf 8855274920576303972398) (lf 581699) (lf 581699)) (node (lf 1639378441600868452) (lf 122610043404330) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3457359) (lf 882782497342357516) (lf 3457359) (lf 3457359))) (node (node (lf 1826959) (lf 138550008840216) (lf 891820485607211076) (lf 1826959)) (node (lf 16175079631) (lf 9298239990318203011150) (lf 16175079631) (lf 16175079631)) (node (lf 8121147479) (lf 134153237332028) (lf 8121147479) (lf 8121147479)) (node (lf 13086515224) (lf 945837291111579668) (lf 13086515224) (lf 13086515224))))) (node (node (node (node (lf 155655) (lf 1080971122617221136) (lf 1044916484390223892) (lf 155655)) (node (lf 417827) (lf 102262634922008) (lf 118760544239686) (lf 417827)) (node (lf 8929188018558074372242) (lf 9298239996915272777818) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615675) (lf 945864779774967878) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885787659) (lf 13087637624) (lf 14496006180) (lf 2885787659)) (node (lf 1433647) (lf 954848890963263516) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 1044940126306500620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 74770012209160) (lf 3187075) (lf 3187075))) (node (node (lf 720655664502898824) (lf 963849490866044944) (lf 882798990016872490) (lf 720655664502898824)) (node (lf 8120639543) (lf 963865989312331822) (lf 8120639543) (lf 8120639543)) (node (lf 1892455) (lf 115461539381284) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 972888579313844232) (lf 3309875) (lf 3309875))) (node (node (lf 14698111123) (lf 8855391997673941401616) (lf 1098979471933276216) (lf 14698111123)) (node (lf 963883583311200390) (lf 1135002771931463726) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132323242032) (lf 14497079344) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3473761) (lf 972885281047347212) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335443) (lf 131954482479128) (lf 1044953870738718740) (lf 1335443)) (node (lf 31338833174565) (lf 1135026961187029016) (lf 1098993765584830546) (lf 31338833174565)) (node (lf 119311307530389) (lf 105012487569416) (lf 119311307530389) (lf 119311307530389)) (node (lf 8658067573) (lf 122609103372362) (lf 8658067573) (lf 8658067573))) (node (node (lf 15944059559941) (lf 1135014320695902262) (lf 118760812396580) (lf 15944059559941)) (node (lf 3288670225) (lf 963864889532268584) (lf 3288670225) (lf 3288670225)) (node (lf 778331) (lf 1004396185324437524) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 1044909887320277000) (lf 3375377) (lf 3375377))) (node (node (lf 7748434236364146507923) (lf 9297861653864642740240) (lf 909828284765110320) (lf 7748434236364146507923)) (node (lf 11585104750433446281242) (lf 981897980007891022) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7584161833) (lf 122607492284454) (lf 7584161833) (lf 7584161833)) (node (lf 3506497) (lf 6789068428839538032652) (lf 3506497) (lf 3506497))) (node (node (lf 720662262378037388) (lf 819740897712504856) (lf 945857084065988664) (lf 720662262378037388)) (node (lf 12175256455500754599946) (lf 1135007169977974838) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 118760075051058) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 9003056020057410568204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 1135014318951071772) (lf 93462515236900) (lf 13221568645)) (node (lf 57728186064937) (lf 9297915703657241051164) (lf 57728186064937) (lf 57728186064937)) (node (lf 47834326425623) (lf 1098983321566609416) (lf 47834326425623) (lf 47834326425623)) (node (lf 909407) (lf 134154915668084) (lf 909407) (lf 909407))) (node (node (lf 11610988677) (lf 1135020368882270286) (lf 127550328537126) (lf 11610988677)) (node (lf 133602945163411) (lf 819747499211669544) (lf 133602945163411) (lf 133602945163411)) (node (lf 942187) (lf 945860935041040404) (lf 942187) (lf 942187)) (node (lf 3277083) (lf 74774038839304) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 927836090902626320) (lf 118760409694256) (lf 954848892909928580)) (node (lf 1564855) (lf 1135026964408533082) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 12818677798) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 76973061996556) (lf 3424585) (lf 3424585))) (node (node (lf 1319063) (lf 1080956277062172696) (lf 118760812396604) (lf 1319063)) (node (lf 12322920488879339946054) (lf 9298113889528636407886) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936101522781798484) (lf 1044936275599810616) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3473785) (lf 81367887298580) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13745036271623) (lf 113262785298510) (lf 118759201587236) (lf 13745036271623)) (node (lf 96218878664843) (lf 7600878299267658596380) (lf 96218878664843) (lf 96218878664843)) (node (lf 123159866687700) (lf 860288693293219852) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445859000902036996286) (lf 7453115184498247565320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7600842263877932630150) (lf 1135026965952036954) (lf 108858899480614) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 8043744278822639026216) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 122606955348004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 118756383096840) (lf 3227943) (lf 3227943))) (node (node (lf 10330428900450345598996) (lf 783705508053106704) (lf 1098993765584617520) (lf 10330428900450345598996)) (node (lf 1630403) (lf 8265069182209072152622) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 1099000916034355242) (lf 7584210991) (lf 7584210991)) (node (lf 3195219) (lf 1044912086343614476) (lf 3195219) (lf 3195219))) (node (node (lf 2214830097) (lf 954858784151683096) (lf 909834884116725828) (lf 2214830097)) (node (lf 1974417) (lf 8265123246295321624660) (lf 1974417) (lf 1974417)) (node (lf 16577880247) (lf 909834883244310596) (lf 16577880247) (lf 16577880247)) (node (lf 107212047581200) (lf 1098959680723877908) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1106053) (lf 107212852920344) (lf 8560172037099036901396) (lf 1106053)) (node (lf 1315106069458231330) (lf 981897974504865816) (lf 1098987168515063878) (lf 1315106069458231330)) (node (lf 5704933445) (lf 1135030259722158176) (lf 5704933445) (lf 5704933445)) (node (lf 16980599003) (lf 108858899685446) (lf 16980599003) (lf 16980599003))) (node (node (lf 5033517067) (lf 1008913530592428078) (lf 891820483057057828) (lf 5033517067)) (node (lf 11142328842871013457934) (lf 981870488727535644) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8389353557) (lf 76973062479884) (lf 8389353557) (lf 8389353557)) (node (lf 3260675) (lf 891787497707962376) (lf 3260675) (lf 3260675))) (node (node (lf 3422773267) (lf 79172890460176) (lf 9002956957358282653738) (lf 3422773267)) (node (lf 8120639529) (lf 1135002775152721966) (lf 8120639529) (lf 8120639529)) (node (lf 7047274535) (lf 14967046180) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 972892977360420872) (lf 3506487) (lf 3506487))) (node (node (lf 8043618171440365453450) (lf 963849493148254224) (lf 972885284000137272) (lf 8043618171440365453450)) (node (lf 4765294601) (lf 927841586850152502) (lf 4765294601) (lf 4765294601)) (node (lf 140753663541480) (lf 7248535600) (lf 140753663541480) (lf 140753663541480)) (node (lf 3162467) (lf 891789699281633292) (lf 3162467) (lf 3162467)))) (node (node (node (lf 872488965) (lf 94568940011548) (lf 9003056024455457079316) (lf 872488965)) (node (lf 26940786663433) (lf 131949449314328) (lf 1099005860212736104) (lf 26940786663433)) (node (lf 134704738771141) (lf 828737104602660872) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566525) (lf 118761350226002) (lf 8389566525) (lf 8389566525))) (node (node (lf 1206980094170578948) (lf 1008913531397734458) (lf 115455969345572) (lf 1206980094170578948)) (node (lf 11216124826914795094032) (lf 94569275260968) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1827035) (lf 860288693830090772) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 7231889363602151653384) (lf 3522833) (lf 3522833))) (node (node (lf 83418980732527781374738436) (lf 6862945479326081286160) (lf 101162317971504) (lf 83418980732527781374738436)) (node (lf 138001260044443) (lf 963886880033259604) (lf 138001260044443) (lf 138001260044443)) (node (lf 132506789388457) (lf 107758515421222) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 7453151215494289850380) (lf 3195205) (lf 3195205))) (node (node (lf 86321998758028) (lf 1008892084880637976) (lf 1098997068683182136) (lf 86321998758028)) (node (lf 15772278987) (lf 8265096210403906191418) (lf 15772278987) (lf 15772278987)) (node (lf 9224480056519836713138) (lf 1099000916571226162) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3482023) (lf 828743699055018004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 882786900221427845) (lf 837761900606865448) (lf 97859890708516) (lf 882786900221427845)) (node (lf 12349415560) (lf 954857689472204828) (lf 12349415560) (lf 12349415560)) (node (lf 119311441748167) (lf 1004384090159480844) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105583) (lf 1099005860212703327) (lf 2105583) (lf 2105583))) (node (node (lf 3154255887) (lf 1080980471888609364) (lf 909828284765110310) (lf 3154255887)) (node (lf 16443187379) (lf 9297996775047603634216) (lf 16443187379) (lf 16443187379)) (node (lf 1990885) (lf 118757188689940) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 7231952413996934955016) (lf 3440927) (lf 3440927))) (node (node (lf 3691192343) (lf 1008900884195442704) (lf 118760543928368) (lf 3691192343)) (node (lf 8657543217) (lf 131952939040880) (lf 8657543217) (lf 8657543217)) (node (lf 15772246187) (lf 134148203995174) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 945832893064986636) (lf 3162443) (lf 3162443))) (node (node (lf 1269911) (lf 100067101294616) (lf 127557845188668) (lf 1269911)) (node (lf 16040714443) (lf 9298122896727891165262) (lf 16040714443) (lf 16040714443)) (node (lf 16443662549) (lf 107764957872188) (lf 16443662549) (lf 16443662549)) (node (lf 3219847) (lf 6789167512429386874900) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751602697) (lf 117660831809622) (lf 882806686598234148) (lf 2751602697)) (node (lf 102816082649227) (lf 819740902141902876) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 882782499154460684) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 9002641686692668473352) (lf 1056893) (lf 1056893))) (node (node (lf 26939175837705) (lf 131952335061104) (lf 134148204101670) (lf 26939175837705)) (node (lf 11437512781245968597014) (lf 8855419032465845207080) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7047258181) (lf 122607492284452) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 7305793433487435923464) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 8855256889685120040976) (lf 127550597431344) (lf 1269787)) (node (lf 11953940565910645915652) (lf 8265096203806836424750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 122607894986800) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 7305739392490930634764) (lf 3342675) (lf 3342675))) (node (node (lf 270361) (lf 95665565057048) (lf 9002956971651933814852) (lf 270361)) (node (lf 50033618231379) (lf 9298167936022699835476) (lf 50033618231379) (lf 50033618231379)) (node (lf 1112522164304265398) (lf 1004418178778546244) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 107213927612432) (lf 7305739396888977145876) (lf 107213927612432) (lf 107213927612432))))) (node (node (node (node (lf 1597573) (lf 107214866432024) (lf 891794097328144404) (lf 1597573)) (node (lf 30239724216359) (lf 1135020364117164056) (lf 1098997069891141706) (lf 30239724216359)) (node (lf 46734814781461) (lf 630578720997998600) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 945866978798223434) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624254603) (lf 1135014320159031342) (lf 1044942872669356068) (lf 13624254603)) (node (lf 130854635823274) (lf 9298167905236374257692) (lf 130854635823274) (lf 130854635823274)) (node (lf 6510256157) (lf 1099000914021089292) (lf 6510256157) (lf 6510256157)) (node (lf 3211529) (lf 1044909887320260616) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 6420169578360718196752) (lf 945853783786012720) (lf 10403094675)) (node (lf 12416630952) (lf 1080963977670688822) (lf 12416630952) (lf 12416630952)) (node (lf 15638257863) (lf 7248535588) (lf 15638257863) (lf 15638257863)) (node (lf 3178813) (lf 1044953869933412360) (lf 3178813) (lf 3178813))) (node (node (lf 33537319477269) (lf 1008885489422041104) (lf 7453376419664914595896) (lf 33537319477269)) (node (lf 180324605132808) (lf 9298113876334496874550) (lf 180324605132808) (lf 180324605132808)) (node (lf 7986896947) (lf 134155384815664) (lf 7986896947) (lf 7986896947)) (node (lf 3342691) (lf 9002920912068589207564) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1409392645) (lf 878304192388087836) (lf 4026843172) (lf 1409392645)) (node (lf 57727112241161) (lf 6420223628153316507676) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098997070630109380) (lf 891787499385962504) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140754468946164) (lf 122609640243282) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10537246859) (lf 1135014320964337722) (lf 134154915053604) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 7600842277067709333544) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1585337444088922144) (lf 882810540257738772) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293461) (lf 828737101985349640) (lf 3293461) (lf 3293461))) (node (node (lf 10182981046451145187332) (lf 8043537100045640073232) (lf 115454224334896) (lf 10182981046451145187332)) (node (lf 1126004372998013082) (lf 116559776251988) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 128108541542568) (lf 111057050353702) (lf 128108541542568) (lf 128108541542568)) (node (lf 3342661) (lf 9002677717688710758412) (lf 3342661) (lf 3342661))) (node (node (lf 778273) (lf 94569274605592) (lf 909834881834975292) (lf 778273)) (node (lf 1663173) (lf 9298167921729048674362) (lf 1663173) (lf 1663173)) (node (lf 68727329415253) (lf 1004410481391730744) (lf 68727329415253) (lf 68727329415253)) (node (lf 3228021) (lf 909808493555646484) (lf 3228021) (lf 3228021)))) (node (node (node (lf 4765048839) (lf 92369916461096) (lf 108856349163556) (lf 4765048839)) (node (lf 127555698237576) (lf 1080958479038808092) (lf 127555698237576) (lf 127555698237576)) (node (lf 119311441649815) (lf 105012756004876) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056431) (lf 5460866824533992112136) (lf 2056431) (lf 2056431))) (node (node (lf 9731956871) (lf 1008923977362178134) (lf 127550328635430) (lf 9731956871)) (node (lf 16376070322) (lf 8265069178910537269288) (lf 16376070322) (lf 16376070322)) (node (lf 1990887) (lf 81371108990996) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 972878683709046792) (lf 3178789) (lf 3178789))) (node (node (lf 12282159251) (lf 6715398548333900709904) (lf 945866977925742640) (lf 12282159251)) (node (lf 1441222253529661472) (lf 8264961095818015064110) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 13429788193594314408036) (lf 882810541734133802) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293515) (lf 9002776796880513089548) (lf 3293515) (lf 3293515))) (node (node (lf 1237135) (lf 117659287601176) (lf 1099005860212703292) (lf 1237135)) (node (lf 8781650092016033906830) (lf 9298140911126400680014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547861) (lf 127556167467068) (lf 16443547861) (lf 16443547861)) (node (lf 3441023) (lf 81367887380500) (lf 3441023) (lf 3441023)))) (node (node (node (lf 92918464454789) (lf 123156846370912) (lf 118759604289572) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 8855274910680699322396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855819) (lf 909832137485139980) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969249) (lf 666607515668217864) (lf 8657969249) (lf 8657969249))) (node (node (lf 10035244966473436872716) (lf 702640708586242064) (lf 945849385739485226) (lf 10035244966473436872716)) (node (lf 855785096552530070) (lf 9298167911833444024360) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 7315693605) (lf 107764957872164) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 8560172030501967134728) (lf 3506479) (lf 3506479))) (node (node (lf 3959644179) (lf 9297996761853464100880) (lf 882803388063383602) (lf 3959644179)) (node (lf 5839118407) (lf 8855401021365870575662) (lf 5839118407) (lf 5839118407)) (node (lf 16040911055) (lf 107758515421232) (lf 16040911055) (lf 16040911055)) (node (lf 3178845) (lf 8560117989505461846028) (lf 3178845) (lf 3178845))) (node (node (lf 794657) (lf 963870381587218456) (lf 1044942872938086468) (lf 794657)) (node (lf 102158438020455122562727954) (lf 8265123247394833252438) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 1044942872669577284) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 927848735286345744) (lf 8560117993903508357140) (lf 927848735286345744) (lf 927848735286345744)))))) (node (node (node (node (node (lf 155653) (lf 1008895936393117712) (lf 909808493555843092) (lf 155653)) (node (lf 303139) (lf 1135007169977434136) (lf 972892981521170502) (lf 303139)) (node (lf 133605361377491) (lf 8855446081551400173658) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 1098986069003329604) (lf 8389615731) (lf 8389615731))) (node (node (lf 92368641532038) (lf 131952938975299) (lf 108856349261860) (lf 92368641532038)) (node (lf 11611226252) (lf 8043735265026314502172) (lf 11611226252) (lf 11611226252)) (node (lf 999919527894007962) (lf 118760074739724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17248952545) (lf 666607518889443336) (lf 17248952545) (lf 17248952545))) (node (node (lf 9731940489) (lf 837748699420622864) (lf 828755793951522858) (lf 9731940489)) (node (lf 1515577) (lf 837765199745728558) (lf 1515577) (lf 1515577)) (node (lf 15638241477) (lf 111063492804644) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 972886380290555912) (lf 3195187) (lf 3195187))) (node (node (lf 12550643867) (lf 9298086833846011674640) (lf 118759604322360) (lf 12550643867)) (node (lf 118211393151111) (lf 1008901982096457774) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722695729) (lf 111063492804656) (lf 62129722695729) (lf 62129722695729)) (node (lf 3318163) (lf 1044912086343712780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 119859854393368) (lf 972892978165727252) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1135024762163740696) (lf 1098997070428012626) (lf 88859811120682653817520134)) (node (lf 64327135043605) (lf 105012487553032) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615733) (lf 1044946171204460618) (lf 8389615733) (lf 8389615733))) (node (node (lf 13624500363) (lf 1080963977066709046) (lf 1044943972181000228) (lf 13624500363)) (node (lf 3288719377) (lf 819749701456150568) (lf 3288719377) (lf 3288719377)) (node (lf 1567320846489042972) (lf 81370236108820) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 3260685) (lf 74770817531912) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 8264843985735028801552) (lf 101159096746032) (lf 12013756563)) (node (lf 32439015923739) (lf 102266125090874) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121032807) (lf 105014769303590) (lf 8121032807) (lf 8121032807)) (node (lf 3408193) (lf 1098953083654602760) (lf 3408193) (lf 3408193))) (node (node (lf 85835946946058649289785356) (lf 756690501989793816) (lf 909828287046959160) (lf 85835946946058649289785356)) (node (lf 58829979639883) (lf 9298167919530025418806) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 1004410480989077554) (lf 16443662547) (lf 16443662547)) (node (lf 3260781) (lf 118756651925516) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630814725) (lf 1008913529384468508) (lf 7248068644) (lf 4630814725)) (node (lf 57728185999397) (lf 8264898035527627112476) (lf 57728185999397) (lf 57728185999397)) (node (lf 1098997070629994644) (lf 122610043125768) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1056863) (lf 14497079404) (lf 1056863) (lf 1056863))) (node (node (lf 11611021453) (lf 1008919579315667022) (lf 4026925094) (lf 11611021453)) (node (lf 12550824083) (lf 783718702192640040) (lf 12550824083) (lf 12550824083)) (node (lf 876645) (lf 1004411578487455764) (lf 876645) (lf 876645)) (node (lf 3473689) (lf 945830694041813000) (lf 3473689) (lf 3473689))) (node (node (lf 117108525670533) (lf 783720902826508304) (lf 891820483057057840) (lf 117108525670533)) (node (lf 8389107741) (lf 1135024765385277526) (lf 8389107741) (lf 8389107741)) (node (lf 7315742795) (lf 14496292902) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 891789696731217932) (lf 3293511) (lf 3293511))) (node (node (lf 778255) (lf 954855485616750616) (lf 1098986069003108412) (lf 778255)) (node (lf 1695823) (lf 8043735292514105196622) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 118760075100216) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375481) (lf 1098959680723779604) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13355901063) (lf 107214598930486) (lf 7248150564) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 8855220867485170778140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798001593970114710) (lf 122604942131212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023615) (lf 6789032397843495747592) (lf 2023615) (lf 2023615))) (node (node (lf 11745222791) (lf 1080983770423492698) (lf 107759387836454) (lf 11745222791)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 1925283) (lf 6375653412) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 891787497708158984) (lf 3326245) (lf 3326245))) (node (node (lf 963870385950048390) (lf 8043564121643404345360) (lf 118761349333040) (lf 963870385950048390)) (node (lf 614467) (lf 837765196256067630) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1044940128319766570) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 909804095509233676) (lf 3490127) (lf 3490127))) (node (node (lf 8191210140627507527822) (lf 819750793317302296) (lf 9002902928456405270596) (lf 8191210140627507527822)) (node (lf 15101190289) (lf 1135020364117508174) (lf 15101190289) (lf 15101190289)) (node (lf 8121147447) (lf 891820484734795844) (lf 8121147447) (lf 8121147447)) (node (lf 79167186206736) (lf 118757188304916) (lf 79167186206736) (lf 79167186206736))))) (node (node (node (node (lf 155659) (lf 89619862323216) (lf 81371108704276) (lf 155659)) (node (lf 1400995) (lf 1135009369000722456) (lf 1098997069622706246) (lf 1400995)) (node (lf 8929206032956583854226) (lf 1135026961187274842) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255135803) (lf 118760544133190) (lf 8255135803) (lf 8255135803))) (node (node (lf 5033271307) (lf 138550009159804) (lf 127550328635428) (lf 5033271307)) (node (lf 26941189349415) (lf 9298113862040845713436) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510305365) (lf 1044912086343999500) (lf 6510305365) (lf 6510305365)) (node (lf 3219847) (lf 828737101985251336) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 981863889643962384) (lf 118758664798250) (lf 1204243)) (node (lf 66524279136297) (lf 1008901985586118702) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449944167) (lf 122609640030244) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 8560199052099731406856) (lf 3326259) (lf 3326259))) (node (node (lf 12550627467) (lf 9298113855443775946768) (lf 7305793459875714990136) (lf 12550627467)) (node (lf 1035941177349128326) (lf 9297996782744185028662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323209264) (lf 14967046192) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3490145) (lf 8560172032700990390284) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 10939727896) (lf 118757188796436) (lf 1597587)) (node (lf 22542605918217) (lf 1080987063388209176) (lf 127557845221480) (lf 22542605918217)) (node (lf 134704470319301) (lf 74773166342152) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926889492541) (lf 1098989372571549770) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 9887580933094851559428) (lf 927848738104918074) (lf 111057922768932) (lf 9887580933094851559428)) (node (lf 7583703081) (lf 981879288041783336) (lf 7583703081) (lf 7583703081)) (node (lf 778327) (lf 105013292957716) (lf 778327) (lf 778327)) (node (lf 3440913) (lf 74774038757384) (lf 3440913) (lf 3440913))) (node (node (lf 1220629) (lf 774711504548462608) (lf 945857082320945200) (lf 1220629)) (node (lf 11585104750433446215706) (lf 1008919577772163150) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8121032745) (lf 105015708942374) (lf 8121032745) (lf 8121032745)) (node (lf 3522881) (lf 666609714691473420) (lf 3522881) (lf 3522881))) (node (node (lf 720662262378037388) (lf 837755296490422296) (lf 9002956965054864048184) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 8265069188806141919290) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 122610043469874) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 1098955282677858316) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000375941) (lf 94569275613224) (lf 882798990016725028) (lf 10000375941)) (node (lf 57727649128457) (lf 783720903631814684) (lf 57727649128457) (lf 57727649128457)) (node (lf 12617996332616565440534) (lf 1098953083654496264) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14093889000144529899614) (lf 134154915053663) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 11611119757) (lf 963886881576763476) (lf 97860561813542) (lf 11611119757)) (node (lf 133603213598867) (lf 8264979106917989695528) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 945837291984273428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 1098953083654111240) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 954857688666898448) (lf 1044942872669356080) (lf 1237015)) (node (lf 1564847) (lf 1080987067414872160) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 7248535590) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 1098955282677268492) (lf 3457353) (lf 3457353))) (node (node (lf 1319055) (lf 92367030124568) (lf 1044946171204288572) (lf 1319055)) (node (lf 12322920488879339945998) (lf 8043744299713359953998) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250566740) (lf 101162318291000) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3506553) (lf 909808493555662868) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13745036271621) (lf 116559776604244) (lf 1044932977064558628) (lf 13745036271621)) (node (lf 129204361732267) (lf 8043600157037493141532) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564376788) (lf 1004403881369075724) (lf 14564376788) (lf 14564376788)) (node (lf 8658067577) (lf 7748263089678137262088) (lf 8658067577) (lf 8658067577))) (node (node (lf 1187857) (lf 1080987068958376032) (lf 1098993765584617510) (lf 1187857)) (node (lf 65424633258023) (lf 8855401018067335692328) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 12818186276) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 1044909887320457224) (lf 3260711) (lf 3260711))) (node (node (lf 10330428896601853558792) (lf 9297942718657935556624) (lf 127557845188656) (lf 10330428896601853558792)) (node (lf 1663171) (lf 8855364992568851546158) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 105015306240048) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 76973062094860) (lf 3227987) (lf 3227987))) (node (node (lf 270365) (lf 981880382318559256) (lf 9002920942854914785348) (lf 270365)) (node (lf 16175079569) (lf 8855419056655101018196) (lf 16175079569) (lf 16175079569)) (node (lf 16577781975) (lf 1004413780731969604) (lf 16577781975) (lf 16577781975)) (node (lf 878287698908119056) (lf 801722101559345172) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1138821) (lf 11544059928) (lf 882786898073387028) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1008919572671741976) (lf 972892981789605962) (lf 10773348921001831055364)) (node (lf 7852433491) (lf 1135039055815180400) (lf 7852433491) (lf 7852433491)) (node (lf 16980598971) (lf 122608834936902) (lf 16980598971) (lf 16980598971))) (node (node (lf 9597722763) (lf 1080971124630487086) (lf 909834881834975268) (lf 9597722763)) (node (lf 11142328842871013425166) (lf 9298140883638609985564) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6107602973) (lf 122604942622732) (lf 6107602973) (lf 6107602973)) (node (lf 3285391) (lf 909801896485879816) (lf 3285391) (lf 3285391))) (node (node (lf 5570453523) (lf 1134986279256260624) (lf 828760191729549360) (lf 5570453523)) (node (lf 8120639513) (lf 837769597792239670) (lf 8120639513) (lf 8120639513)) (node (lf 6912794663) (lf 127556167467044) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 8560235080896750436360) (lf 3522871) (lf 3522871))) (node (node (lf 1286173) (lf 8265123208911926280208) (lf 8560172056890246201400) (lf 1286173)) (node (lf 7047012361) (lf 9298086854736732602422) (lf 7047012361) (lf 7047012361)) (node (lf 1990771) (lf 14966161456) (lf 1990771) (lf 1990771)) (node (lf 3228003) (lf 9002902897670079692812) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1409359877) (lf 107213927710748) (lf 1098959680724369428) (lf 1409359877)) (node (lf 57727649128487) (lf 1135039055815114776) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311307415701) (lf 74773166522376) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389500989) (lf 122610043732050) (lf 8389500989) (lf 8389500989))) (node (node (lf 1206980094371930116) (lf 1080971125435793466) (lf 1098993765584617508) (lf 1206980094371930116)) (node (lf 1466419) (lf 1135001675372658728) (lf 1466419) (lf 1466419)) (node (lf 1827031) (lf 105013293056020) (lf 1827031) (lf 1827031)) (node (lf 3391763) (lf 7748398197666958622728) (lf 3391763) (lf 3391763))) (node (node (lf 10182981046451145187346) (lf 7600815242275805528080) (lf 1098979471933243440) (lf 10182981046451145187346)) (node (lf 855786745484361882) (lf 981901278542774356) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131957033582820) (lf 122608700391462) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227973) (lf 7748299120674179547148) (lf 3227973) (lf 3227973))) (node (node (lf 87971467526284) (lf 1080949679992307736) (lf 1044936275868319800) (lf 87971467526284)) (node (lf 15772377291) (lf 8855392020763685584954) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 101161445589048) (lf 2007157) (lf 2007157)) (node (lf 3506545) (lf 81367887282196) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1105927) (lf 927833893154439208) (lf 101158828245028) (lf 1105927)) (node (lf 15570763945) (lf 963864888726962204) (lf 15570763945) (lf 15570763945)) (node (lf 135804250415315) (lf 105012755988492) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105567) (lf 134153237332076) (lf 2105567) (lf 2105567))) (node (node (lf 5301739535) (lf 116561319755860) (lf 118759604289574) (lf 5301739535)) (node (lf 16443138197) (lf 7822347321140702724136) (lf 16443138197) (lf 16443138197)) (node (lf 1876163) (lf 122610043224084) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 7305739390291907379208) (lf 3473695) (lf 3473695))) (node (node (lf 5838675991) (lf 1080958478233501712) (lf 1044943972181000240) (lf 5838675991)) (node (lf 1441184869865881632) (lf 1135039059036438640) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1126030764498567338) (lf 134155384815654) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195211) (lf 76973062012940) (lf 3195211) (lf 3195211))) (node (node (lf 1269903) (lf 102266124582936) (lf 14496399420) (lf 1269903)) (node (lf 16040714439) (lf 8265123242996786741326) (lf 16040714439) (lf 16040714439)) (node (lf 139104664461525) (lf 107758515421244) (lf 139104664461525) (lf 139104664461525)) (node (lf 3416479) (lf 765693304540315668) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2751668233) (lf 119858311487578) (lf 891813885987192868) (lf 2751668233)) (node (lf 6862972516324592599178) (lf 7600896313666168111132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586635) (lf 1004410478438940684) (lf 6107586635) (lf 6107586635)) (node (lf 8658034801) (lf 666607514057605128) (lf 8658034801) (lf 8658034801))) (node (node (lf 26940249612301) (lf 131954482544752) (lf 828755793683021866) (lf 26940249612301)) (node (lf 101717107957911) (lf 9298140890235679752232) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258149) (lf 105015708942372) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 1946378259) (lf 819734305072136208) (lf 1099005860212703280) (lf 1946378259)) (node (lf 15369674949) (lf 8855392014166615818286) (lf 15369674949) (lf 15369674949)) (node (lf 16175194287) (lf 12818284592) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 7453313345080875483148) (lf 3359063) (lf 3359063))) (node (node (lf 6509830169) (lf 1135002771930857496) (lf 1044953873959944260) (lf 6509830169)) (node (lf 102158438020456222141603906) (lf 1080980466855444564) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 118760409915460) (lf 66528306077753) (lf 66528306077753)) (node (lf 878297594512916496) (lf 7453313349478921994260) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1138823) (lf 113262784528408) (lf 9002902902068126203924) (lf 1138823)) (node (lf 56628540203047) (lf 1080980466318344216) (lf 9003056054142271029322) (lf 56628540203047)) (node (lf 64327135158293) (lf 1004379691844468744) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 118760813355082) (lf 16846250171) (lf 16846250171))) (node (node (lf 11476787339) (lf 927848737836482614) (lf 107759387836452) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1080949680529866780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389402653) (lf 105013292859412) (lf 8389402653) (lf 8389402653)) (node (lf 3260681) (lf 74774038741000) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 6862891436130552741904) (lf 118759201587248) (lf 12013707411)) (node (lf 1531963) (lf 100067101835318) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 14966161444) (lf 16040911047) (lf 16040911047)) (node (lf 3244349) (lf 118756383490056) (lf 3244349) (lf 3244349))) (node (node (lf 33537050976269) (lf 9298167898639304491024) (lf 972886383511781432) (lf 33537050976269)) (node (lf 1477237857080344584) (lf 8265123229802647207990) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 8255332403) (lf 860288695843356722) (lf 8255332403) (lf 8255332403)) (node (lf 3211625) (lf 972892977628856332) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483134469) (lf 927848736091652124) (lf 107756703236132) (lf 2483134469)) (node (lf 31339370061861) (lf 6862945485923151052828) (lf 31339370061861) (lf 31339370061861)) (node (lf 972894631594852500) (lf 909801897895477256) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17181942010) (lf 1098993770618060882) (lf 17181942010) (lf 17181942010))) (node (node (lf 11610988683) (lf 954876383787122766) (lf 127550597431332) (lf 11610988683)) (node (lf 11289920815357025861650) (lf 7822203205952626606120) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 17248821465) (lf 882786897200971796) (lf 17248821465) (lf 17248821465)) (node (lf 3326229) (lf 74770817613832) (lf 3326229) (lf 3326229))) (node (node (lf 10537312403) (lf 8264898028930557345808) (lf 14496006192) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 1135023665873649748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131957033582760) (lf 115461539381286) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162439) (lf 76968364376076) (lf 3162439) (lf 3162439))) (node (node (lf 221207) (lf 783718697226534936) (lf 945863679390810172) (lf 221207)) (node (lf 1663117) (lf 1080966173204283450) (lf 1663117) (lf 1663117)) (node (lf 68727597867109) (lf 891817741928415288) (lf 68727597867109) (lf 68727597867109)) (node (lf 3277173) (lf 945837291111481364) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9597689991) (lf 1134999476013858856) (lf 111055640854564) (lf 9597689991)) (node (lf 127555698237576) (lf 94568469954588) (lf 127555698237576) (lf 127555698237576)) (node (lf 9076798002144061571270) (lf 76972189597708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056415) (lf 630578717038575624) (lf 2056415) (lf 2056415))) (node (node (lf 11745239183) (lf 1080981571400237142) (lf 7248248870) (lf 11745239183)) (node (lf 134152768077972) (lf 8855364989270316662824) (lf 134152768077972) (lf 134152768077972)) (node (lf 1892547) (lf 122605479493652) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 8560117987306438590472) (lf 3195173) (lf 3195173))) (node (node (lf 14429642899) (lf 6862972500923845558288) (lf 118760812396592) (lf 14429642899)) (node (lf 1441222253261226016) (lf 8855256906177794457646) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1639371844329750628) (lf 882798991828877354) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342667) (lf 801717702841729036) (lf 3342667) (lf 3342667))) (node (node (lf 1564823) (lf 123156845821976) (lf 7453376426261984362564) (lf 1564823)) (node (lf 1843407) (lf 8855446074954330406990) (lf 1843407) (lf 1843407)) (node (lf 1135041812513980628) (lf 12818677820) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3473791) (lf 882786895388868628) (lf 3473791) (lf 3473791)))) (node (node (node (lf 756683911430455428) (lf 123156845822019) (lf 1044936275599491108) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 837755300651417628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410684874907) (lf 909804096918732812) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056881) (lf 7231790284410349322248) (lf 1056881) (lf 1056881))) (node (node (lf 10035244966473436872712) (lf 756683904919994384) (lf 118758664699946) (lf 10035244966473436872712)) (node (lf 1107989974287311026) (lf 1080956277599633448) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 7852564549) (lf 107758515421220) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 882780301003620360) (lf 3178801) (lf 3178801))) (node (node (lf 6107389979) (lf 7896134284241535614992) (lf 972885283597484082) (lf 6107389979)) (node (lf 6912860231) (lf 963865985822670894) (lf 6912860231) (lf 6912860231)) (node (lf 16040911023) (lf 122608700391472) (lf 16040911023) (lf 16040911023)) (node (lf 3244381) (lf 828739304498331660) (lf 3244381) (lf 3244381))) (node (node (lf 10805813393) (lf 981884780365135896) (lf 9003056050843736145988) (lf 10805813393)) (node (lf 102158438020456222074355730) (lf 9298140915524447191126) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543863466164280) (lf 107764958199876) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 954870333050617872) (lf 828743702544842772) (lf 954870333050617872) (lf 954870333050617872)))))) (node (node (node (node (node (lf 286725) (lf 1008913528579162128) (lf 945837291111677972) (lf 286725)) (node (lf 319523) (lf 1008908577555300376) (lf 8560235114981610897478) (lf 319523)) (node (lf 8929206034056162730178) (lf 1008926171352268890) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615723) (lf 1099000917779185732) (lf 8389615723) (lf 8389615723))) (node (node (lf 92368641532036) (lf 131954482970736) (lf 111055640952868) (lf 92368641532036)) (node (lf 11611226252) (lf 8265096193911231774748) (lf 11611226252) (lf 11611226252)) (node (lf 1126021967331868826) (lf 118756651819020) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304157569248) (lf 9002677715489687502856) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10805715085) (lf 927820693310210064) (lf 7231952432688632627242) (lf 10805715085)) (node (lf 3825655849) (lf 927837192293302318) (lf 3825655849) (lf 3825655849)) (node (lf 16443547845) (lf 111057050353700) (lf 16443547845) (lf 16443547845)) (node (lf 3227955) (lf 891787500258377736) (lf 3227955) (lf 3227955))) (node (node (lf 14698127515) (lf 8043735258429244735504) (lf 1044936275599523896) (lf 14698127515)) (node (lf 127008023044231) (lf 1080959576134516782) (lf 127008023044231) (lf 127008023044231)) (node (lf 70926084186161) (lf 115461539381296) (lf 70926084186161) (lf 70926084186161)) (node (lf 3375457) (lf 76973062193164) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 123158389325848) (lf 945837292856688660) (lf 1335435)) (node (lf 1384489) (lf 1008926169741606936) (lf 1044950569519480914) (lf 1384489)) (node (lf 119311307530437) (lf 74773166325768) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389615725) (lf 111063493083210) (lf 8389615725) (lf 8389615725))) (node (node (lf 7453250302387237781643) (lf 1080971125167358006) (lf 108858899480612) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 927836092513239080) (lf 7583703087) (lf 7583703087)) (node (lf 1826911) (lf 122605478920212) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 882780298319020040) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 8855139796094808195088) (lf 882806686598234160) (lf 14161240211)) (node (lf 67623924949035) (lf 1135009372222488634) (lf 67623924949035) (lf 67623924949035)) (node (lf 8121098345) (lf 12818186278) (lf 8121098345) (lf 8121098345)) (node (lf 3440961) (lf 666609713080860684) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 94568469200920) (lf 9002920936257845018680) (lf 86322065875085)) (node (lf 50033081278475) (lf 1080963974181027894) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662515) (lf 891810589130145842) (lf 16443662515) (lf 16443662515)) (node (lf 3309933) (lf 1098997065730392076) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9463472261) (lf 107212853674012) (lf 134148203528228) (lf 9463472261)) (node (lf 57727112224777) (lf 8855193845887406506012) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 1044909887320743944) (lf 1761367) (lf 1761367)) (node (lf 1007711) (lf 14496399455) (lf 1007711) (lf 1007711))) (node (node (lf 95118293049477) (lf 1080977173353726030) (lf 107756703318054) (lf 95118293049477)) (node (lf 16308986035) (lf 9297942731852075089960) (lf 16308986035) (lf 16308986035)) (node (lf 942181) (lf 909808494965243924) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 118756382998536) (lf 3490073) (lf 3490073))) (node (node (lf 14295474325) (lf 819749699845537808) (lf 909834881834975280) (lf 14295474325)) (node (lf 1423205656064114716) (lf 1008926174841929818) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315742763) (lf 14967046182) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 945832893064970252) (lf 3342663) (lf 3342663))) (node (node (lf 10551960966120767406094) (lf 981877083783626776) (lf 118760543928380) (lf 10551960966120767406094)) (node (lf 61028197556295) (lf 8265096221399022469198) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681428) (lf 122610043519032) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3424633) (lf 81367081992212) (lf 3424633) (lf 3424633)))) (node (node (node (lf 891795199122014343) (lf 102266125443130) (lf 134148203610148) (lf 891795199122014343)) (node (lf 10994736881380117200906) (lf 783712105122873372) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709622509781) (lf 860285394758287372) (lf 123709622509781) (lf 123709622509781)) (node (lf 1958111) (lf 630578718649188360) (lf 1958111) (lf 1958111))) (node (node (lf 13892706439) (lf 119854821228579) (lf 1098986069003108390) (lf 13892706439)) (node (lf 31339772796967) (lf 954855488033030184) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990851) (lf 14965588004) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 909801896486076424) (lf 3162407) (lf 3162407))) (node (node (lf 31337759285257) (lf 8264925050528321617936) (lf 1044950569250865200) (lf 31337759285257)) (node (lf 680003) (lf 9297996778346138517550) (lf 680003) (lf 680003)) (node (lf 7584211051) (lf 105014769844266) (lf 7584211051) (lf 7584211051)) (node (lf 3539279) (lf 945832893065068556) (lf 3539279) (lf 3539279))) (node (node (lf 1318945) (lf 837765192095219736) (lf 972888583340376132) (lf 1318945)) (node (lf 1974497) (lf 8265105231896812109908) (lf 1974497) (lf 1974497)) (node (lf 7986667575) (lf 1004411581708681284) (lf 7986667575) (lf 7986667575)) (node (lf 89619861536784) (lf 1044916484390125588) (lf 89619861536784) (lf 89619861536784))))) (node (node (node (node (lf 286739) (lf 107212048367632) (lf 7748515297854340235284) (lf 286739)) (node (lf 1466531) (lf 954876376337989656) (lf 1044943972449714246) (lf 1466531)) (node (lf 8929206034056095482002) (lf 1080987063925211232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 122610043633734) (lf 16980599027) (lf 16980599027))) (node (node (lf 2885902347) (lf 954870335063883822) (lf 7248248868) (lf 2885902347)) (node (lf 25841409253391) (lf 8265123215508996046876) (lf 25841409253391) (lf 25841409253391)) (node (lf 8389402715) (lf 1044957718492545036) (lf 8389402715) (lf 8389402715)) (node (lf 3227907) (lf 74770817515528) (lf 3227907) (lf 3227907))) (node (node (lf 3422724115) (lf 1008885487810838544) (lf 882798992701292586) (lf 3422724115)) (node (lf 66524279136281) (lf 1080959579624177710) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986815079) (lf 14497079332) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 909801898767892488) (lf 3359031) (lf 3359031))) (node (node (lf 14698111115) (lf 8265105194513416765456) (lf 7453367412465659838520) (lf 14698111115)) (node (lf 1035945575395639430) (lf 7822347328837284118582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194345) (lf 127556167467056) (lf 16175194345) (lf 16175194345)) (node (lf 3514795) (lf 882782500026875916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 13087211544) (lf 1098997066267262996) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 123153356161048) (lf 1099005866923688040) (lf 57727112241189)) (node (lf 117112149942421) (lf 105012487651336) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566573) (lf 1098989367538212938) (lf 8389566573) (lf 8389566573))) (node (node (lf 1206973497100812292) (lf 954870335869190202) (lf 1098989367538040868) (lf 1206973497100812292)) (node (lf 62125695639569) (lf 1008900885806055464) (lf 62125695639569) (lf 62125695639569)) (node (lf 778319) (lf 122605479002132) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 1098953083654029320) (lf 3457297) (lf 3457297))) (node (node (lf 46731190542357) (lf 6420223621556246741008) (lf 118759604289584) (lf 46731190542357)) (node (lf 102816351084699) (lf 1080977171810222158) (lf 102816351084699) (lf 102816351084699)) (node (lf 108807751488355205487820840) (lf 12818284582) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 87971467575444) (lf 927827290380009496) (lf 1044953873154637880) (lf 87971467575444)) (node (lf 12175328519691862294538) (lf 9298086856935755857978) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 1044932977064927282) (lf 16846315699) (lf 16846315699)) (node (lf 3441009) (lf 81366410887188) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221601413) (lf 783718705078321192) (lf 118758664650788) (lf 13221601413)) (node (lf 57728185999369) (lf 819749700650844188) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672278) (lf 860268902083624972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105595) (lf 134155385634932) (lf 2105595) (lf 2105595))) (node (node (lf 6346382602072256233604) (lf 981901280086278228) (lf 101159096746022) (lf 6346382602072256233604)) (node (lf 8929061901273685835922) (lf 8855274917277769089064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 972875385174114312) (lf 3359007) (lf 3359007))) (node (node (lf 1677910035) (lf 963864887921655824) (lf 107759387836464) (lf 1677910035)) (node (lf 4094107697) (lf 123156846018656) (lf 4094107697) (lf 4094107697)) (node (lf 16846250187) (lf 14966161446) (lf 16846250187) (lf 16846250187)) (node (lf 3490121) (lf 828739301008523276) (lf 3490121) (lf 3490121))) (node (node (lf 1564833) (lf 1134999473395925016) (lf 111057922768956) (lf 1564833)) (node (lf 12322920488879339913230) (lf 8265105228598277226574) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664576213) (lf 1098983324787834936) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539321) (lf 81371108524052) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1677795333) (lf 116561320181844) (lf 97863783039012) (lf 1677795333)) (node (lf 102815948431499) (lf 8264961085922410414108) (lf 102815948431499) (lf 102815948431499)) (node (lf 15034163414) (lf 105012756185100) (lf 15034163414) (lf 15034163414)) (node (lf 8658067569) (lf 972854494452875272) (lf 8658067569) (lf 8658067569))) (node (node (lf 26939175854093) (lf 123158389522528) (lf 127557845188646) (lf 26939175854093)) (node (lf 65424633258007) (lf 9298122875837170237480) (lf 65424633258007) (lf 65424633258007)) (node (lf 7315726437) (lf 14965669924) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 74774038937608) (lf 3309863) (lf 3309863))) (node (node (lf 10330428900450345598984) (lf 7822239221555506102288) (lf 14496399408) (lf 10330428900450345598984)) (node (lf 1728707) (lf 927837188803641390) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 122607492284464) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 1098955282677366796) (lf 3277139) (lf 3277139))) (node (node (lf 6509830173) (lf 1008901980485435416) (lf 972892981386952772) (lf 6509830173)) (node (lf 131956429406352) (lf 9298140914424935563348) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781943) (lf 945863686705791044) (lf 16577781943) (lf 16577781943)) (node (lf 756694357259911184) (lf 828743699323617300) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1204357) (lf 13087637528) (lf 9002893894868871446548) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1080977167783411736) (lf 1044953874362597450) (lf 10773348921001831055364)) (node (lf 5704933397) (lf 107764958093380) (lf 5704933397) (lf 5704933397)) (node (lf 16846315739) (lf 1098987168514957382) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403029131) (lf 95668451344430) (lf 945863679390810148) (lf 10403029131)) (node (lf 131403384971407) (lf 8855446047466539712540) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389353501) (lf 1098983321835044876) (lf 8389353501) (lf 8389353501)) (node (lf 3293443) (lf 945830694041714696) (lf 3293443) (lf 3293443))) (node (node (lf 82814444134824463330082835) (lf 6198808649475800924176) (lf 97860561813552) (lf 82814444134824463330082835)) (node (lf 66524279021593) (lf 954863188104085558) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040927463) (lf 127550328922148) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 945830695786921992) (lf 3359035) (lf 3359035))) (node (node (lf 33537051025429) (lf 9298140877041540218896) (lf 882806689282687032) (lf 33537051025429)) (node (lf 7046995977) (lf 8855392018564662329398) (lf 7046995977) (lf 7046995977)) (node (lf 7852679251) (lf 134153237332016) (lf 7852679251) (lf 7852679251)) (node (lf 3260771) (lf 7748542315054057996300) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 3221536804) (lf 2483101701)) (node (lf 31338833174537) (lf 138546787581976) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704738771093) (lf 882810539452432392) (lf 134704738771093) (lf 134704738771093)) (node (lf 140754468946164) (lf 1044950569250971730) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 86321394720907) (lf 107214866939962) (lf 127557845188644) (lf 86321394720907)) (node (lf 11289668611578869858322) (lf 6715398561528040243240) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827023) (lf 81370236289044) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 972870987127537672) (lf 3178773) (lf 3178773))) (node (node (lf 10182981044251920580612) (lf 7822176171160722800656) (lf 107756703416368) (lf 10182981044251920580612)) (node (lf 1126004372998078634) (lf 1008922876307046484) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1080992019110461608) (lf 108858027065382) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 972858892767887372) (lf 3260741) (lf 3260741))) (node (node (lf 270359) (lf 85769960259608) (lf 1098979471933669432) (lf 270359)) (node (lf 14698504331) (lf 954865383637680186) (lf 14698504331) (lf 14698504331)) (node (lf 68727597867123) (lf 882810542673657912) (lf 68727597867123) (lf 68727597867123)) (node (lf 3539313) (lf 882786895388770324) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2617319431) (lf 963862690173468712) (lf 4026925092) (lf 2617319431)) (node (lf 15570641032) (lf 981879287236476956) (lf 15570641032) (lf 15570641032)) (node (lf 119311441748119) (lf 76972189581324) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105535) (lf 134148204101727) (lf 2105535) (lf 2105535))) (node (node (lf 5301985295) (lf 1135023667417153620) (lf 1044936275599491110) (lf 5301985295)) (node (lf 16443187349) (lf 7896134297435675148328) (lf 16443187349) (lf 16443187349)) (node (lf 1876131) (lf 1044916484390510612) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 7453313342881852227592) (lf 3490079) (lf 3490079))) (node (node (lf 5838659603) (lf 94567664648208) (lf 108858899480624) (lf 5838659603)) (node (lf 1441222253529727024) (lf 138550008840312) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 68727060930667) (lf 105014769352746) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244363) (lf 1098955282677284876) (lf 3244363) (lf 3244363))) (node (node (lf 1564827) (lf 113261241024536) (lf 134154915053628) (lf 1564827)) (node (lf 13893165199) (lf 8855419053356566134862) (lf 13893165199) (lf 13893165199)) (node (lf 16980549861) (lf 122609640030268) (lf 16980549861) (lf 16980549861)) (node (lf 3359103) (lf 9002776801278559600660) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79790579942186610048679940) (lf 119859855065178) (lf 909828284765110308) (lf 79790579942186610048679940)) (node (lf 8633913991695816810658) (lf 7822257242551085383708) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8255135819) (lf 891789698409218060) (lf 8255135819) (lf 8255135819)) (node (lf 8658034785) (lf 666607514862911496) (lf 8658034785) (lf 8658034785))) (node (node (lf 10035172900632860393480) (lf 1135039060579942512) (lf 93462515286058) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 8855446054063609479208) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 122607894986788) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 7748515291257270468616) (lf 3309867) (lf 3309867))) (node (node (lf 3959660571) (lf 9297978747454954586128) (lf 134148204101680) (lf 3959660571)) (node (lf 1026937276495052932) (lf 954858786567913518) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943823) (lf 6375833648) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 7748461250260765179916) (lf 3424599) (lf 3424599))) (node (node (lf 270353) (lf 927841584031383576) (lf 118760410021956) (lf 270353)) (node (lf 102157552558725185994768402) (lf 9298239993616737894484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515496) (lf 122610043617348) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 819744752043212816) (lf 7748461254658811691028) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1204359) (lf 116561319460888) (lf 972888580119150612) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 116556286296088) (lf 1098989367538319434) (lf 88858040197222780681601030)) (node (lf 7852433477) (lf 860268901815189512) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 118760812568650) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624270987) (lf 954870335600754742) (lf 1098986069003108388) (lf 13624270987)) (node (lf 130854635823246) (lf 9298239962830412316700) (lf 130854635823246) (lf 130854635823246)) (node (lf 8389304349) (lf 81370236092436) (lf 8389304349) (lf 8389304349)) (node (lf 3293449) (lf 1098953083654012936) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 7600761199080276983824) (lf 1044932977064558640) (lf 14161191059)) (node (lf 33539064487979) (lf 1135007173199233078) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781959) (lf 134153237332004) (lf 16577781959) (lf 16577781959)) (node (lf 3277117) (lf 1098997065461956616) (lf 3277117) (lf 3277117))) (node (node (lf 1946329101) (lf 1080943083460100112) (lf 8560181064089500958776) (lf 1946329101)) (node (lf 180326886850568) (lf 981884782378696758) (lf 180326886850568) (lf 180326886850568)) (node (lf 7718199347) (lf 1004403883919212594) (lf 7718199347) (lf 7718199347)) (node (lf 3260777) (lf 945832894810177548) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4630618117) (lf 954870333855924252) (lf 108856349081636) (lf 4630618117)) (node (lf 26940786647049) (lf 7600815248872875294748) (lf 26940786647049) (lf 26940786647049)) (node (lf 1098997070630109332) (lf 945860934235734024) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980590836) (lf 1098993765584724050) (lf 16980590836) (lf 16980590836))) (node (node (lf 86321394720901) (lf 963883583041880142) (lf 1099005860212703268) (lf 86321394720901)) (node (lf 12550856883) (lf 7895990182247599030312) (lf 12550856883) (lf 12550856883)) (node (lf 15101272225) (lf 1004410478975811604) (lf 15101272225) (lf 15101272225)) (node (lf 3375385) (lf 882780298319101960) (lf 3375385) (lf 3375385))) (node (node (lf 117108525670547) (lf 8855193839290336739344) (lf 127550328635440) (lf 117108525670547)) (node (lf 4094124061) (lf 1008923975818674262) (lf 4094124061) (lf 4094124061)) (node (lf 131957033566376) (lf 115455096930342) (lf 131957033566376) (lf 131957033566376)) (node (lf 3211591) (lf 76969035464716) (lf 3211591) (lf 3211591))) (node (node (lf 221199) (lf 819747494782369816) (lf 118760409694268) (lf 221199)) (node (lf 13624713357) (lf 9298239979323086733370) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867093) (lf 891813887665029176) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309941) (lf 118757188206612) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10134560903) (lf 95669055676462) (lf 115454224236580) (lf 10134560903)) (node (lf 1400875) (lf 1135001674567352348) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 860280996711710732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056383) (lf 630578717172793352) (lf 2056383) (lf 2056383))) (node (node (lf 13892722831) (lf 117660831383638) (lf 891820483057057830) (lf 13892722831)) (node (lf 134152768077972) (lf 927833890268758056) (lf 134152768077972) (lf 134152768077972)) (node (lf 1892515) (lf 1098983322371915796) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 828737105475076104) (lf 3227941) (lf 3227941))) (node (node (lf 12282159239) (lf 7600842263873569800208) (lf 1044946171204288560) (lf 12282159239)) (node (lf 1597507) (lf 819750797746552878) (lf 1597507) (lf 1597507)) (node (lf 1639378441600868458) (lf 1004410480452206634) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359055) (lf 828739301008605196) (lf 3359055) (lf 3359055))) (node (node (lf 1826967) (lf 131952938975256) (lf 972886384317087812) (lf 1826967)) (node (lf 1974479) (lf 1008919574282502222) (lf 1974479) (lf 1974479)) (node (lf 2023543) (lf 7248535612) (lf 2023543) (lf 2023543)) (node (lf 3506559) (lf 891794094777827348) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79174032212100) (lf 123158389948512) (lf 101162317971492) (lf 79174032212100)) (node (lf 11611226252) (lf 7896134290838605381660) (lf 11611226252) (lf 11611226252)) (node (lf 138003407855771) (lf 945860934504169484) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056865) (lf 7453151213295266594824) (lf 1056865) (lf 1056865))) (node (node (lf 10035244966473436856328) (lf 94567663861776) (lf 1044928579018031146) (lf 10035244966473436856328)) (node (lf 9076653869361651925142) (lf 9298239969427482083368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 122608700391460) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 9002893888271801679880) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957988797898440714) (lf 8043708236831480463376) (lf 882803390747803698) (lf 85232590957988797898440714)) (node (lf 5302181895) (lf 8855419035764380090414) (lf 5302181895) (lf 5302181895)) (node (lf 16040714415) (lf 108864469516336) (lf 16040714415) (lf 16040714415)) (node (lf 3277149) (lf 9002839847275296391180) (lf 3277149) (lf 3277149))) (node (node (lf 15100813469) (lf 1008906378532012056) (lf 1098986069003436100) (lf 15100813469)) (node (lf 120410953392339) (lf 1080981566367072342) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259417144) (lf 107759388057668) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 963859940119330832) (lf 9002839851673342902292) (lf 963859940119330832) (lf 963859940119330832)))))) (node (node (node (node (node (lf 90119) (lf 1080953530431176720) (lf 118757188403220) (lf 90119)) (node (lf 352291) (lf 1080966172666970136) (lf 1044953874094161990) (lf 352291)) (node (lf 8043744303020015894674) (lf 9298167939321234718810) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 909835982755938374) (lf 8389615707) (lf 8389615707))) (node (node (lf 1138699) (lf 11544060024) (lf 115454224334884) (lf 1138699)) (node (lf 1417356) (lf 8855392004271011168284) (lf 1417356) (lf 1417356)) (node (lf 1126021967331803290) (lf 122610043158540) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162371) (lf 74769341120520) (lf 3162371) (lf 3162371))) (node (node (lf 10805715081) (lf 954842291477086224) (lf 972878685990748202) (lf 10805715081)) (node (lf 3825655833) (lf 954858790057574446) (lf 3825655833) (lf 3825655833)) (node (lf 134155989721284) (lf 122609103093796) (lf 134155989721284) (lf 134155989721284)) (node (lf 3277107) (lf 7748542312855034740744) (lf 3277107) (lf 3277107))) (node (node (lf 12550627475) (lf 8265096187314162008080) (lf 101162318004280) (lf 12550627475)) (node (lf 1035945575865442498) (lf 9298239972726016966702) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323242088) (lf 122609640030256) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440993) (lf 7305793435686459179020) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 131952334995480) (lf 9002956945263654748180) (lf 1597579)) (node (lf 26940786663461) (lf 119854821228568) (lf 9003056058540317540434) (lf 26940786663461)) (node (lf 134704738771155) (lf 122604673597448) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732019261) (lf 111057922941002) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1155085) (lf 107214598504502) (lf 1098987168514752548) (lf 1155085)) (node (lf 62125695688721) (lf 954857690277511208) (lf 62125695688721) (lf 62125695688721)) (node (lf 794719) (lf 860280997248581652) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 118756382916616) (lf 3326221) (lf 3326221))) (node (node (lf 14161436819) (lf 702640714760290320) (lf 891813885987192880) (lf 14161436819)) (node (lf 11584825526706189451290) (lf 954876382243618894) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66528037642281) (lf 105015306240038) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 666609713886167052) (lf 3473729) (lf 3473729))) (node (node (lf 88521223348365) (lf 783712100156669976) (lf 972892980581646392) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 9298239977124063477814) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275)) (node (lf 3342701) (lf 1044912086612508684) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10000343173) (lf 1134996726765027356) (lf 93461709930532) (lf 10000343173)) (node (lf 31339370061833) (lf 756690507358601244) (lf 31339370061833) (lf 31339370061833)) (node (lf 65426781003847) (lf 74774039224328) (lf 65426781003847) (lf 65426781003847)) (node (lf 974959) (lf 14967046252) (lf 974959) (lf 974959))) (node (node (lf 10537246853) (lf 113262784872526) (lf 14495907878) (lf 10537246853)) (node (lf 133603213631667) (lf 7896026211044618059816) (lf 133603213631667) (lf 133603213631667)) (node (lf 876647) (lf 1004413777510744084) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 1044909887320358920) (lf 3522841) (lf 3522841))) (node (node (lf 14295408773) (lf 837764098355052560) (lf 945863679390810160) (lf 14295408773)) (node (lf 1564859) (lf 1080983768879988826) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 127550328922150) (lf 7181262891) (lf 7181262891)) (node (lf 3375433) (lf 118756651335692) (lf 3375433) (lf 3375433))) (node (node (lf 1319067) (lf 1008898681950502936) (lf 1044943972181000252) (lf 1319067)) (node (lf 43435743043599) (lf 8855392031758801862734) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316500) (lf 1044940129259290680) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3449251) (lf 828743699055034388) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 113261241720910) (lf 97860561813540) (lf 1122313)) (node (lf 102816082665643) (lf 6863008536317934354460) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159866687700) (lf 1004400582834143244) (lf 123159866687700) (lf 123159866687700)) (node (lf 1958079) (lf 7231754255613330292744) (lf 1958079) (lf 1958079))) (node (node (lf 13892968591) (lf 119859854639194) (lf 118760543928358) (lf 13892968591)) (node (lf 31339772698647) (lf 9298113868637915480104) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990819) (lf 105014769303588) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 945830694041911304) (lf 3211559) (lf 3211559))) (node (node (lf 10330320810210796666888) (lf 8855220860888101011472) (lf 115455969345584) (lf 10330320810210796666888)) (node (lf 1614019) (lf 7822347324439237607470) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 1098971775352168490) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 118756651433996) (lf 3162451) (lf 3162451))) (node (node (lf 2214830105) (lf 927837185984806936) (lf 8560199085085080240196) (lf 2214830105)) (node (lf 1843345) (lf 8855401042256591503444) (lf 1843345) (lf 1843345)) (node (lf 16577880279) (lf 909834889686761540) (lf 16577880279) (lf 16577880279)) (node (lf 79169333690384) (lf 81371108605972) (lf 79169333690384) (lf 79169333690384))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318145765392) (lf 972885281584218132) (lf 77978150488493595035746308)) (node (lf 1315073083908046852) (lf 963883575726948376) (lf 9003056051943247773766) (lf 1315073083908046852)) (node (lf 1744981) (lf 9298240000213807661152) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 1044943972181205062) (lf 16980599019) (lf 16980599019))) (node (node (lf 5033385995) (lf 1008901984982138926) (lf 134148203708452) (lf 5033385995)) (node (lf 61026049810471) (lf 8855419025868775440412) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510305309) (lf 105012756578316) (lf 6510305309) (lf 6510305309)) (node (lf 3252619) (lf 882780298319003656) (lf 3252619) (lf 3252619))) (node (node (lf 5570207763) (lf 1080943082922508304) (lf 9002920928561263624234) (lf 5570207763)) (node (lf 3825541145) (lf 95669055324206) (lf 3825541145) (lf 3825541145)) (node (lf 7047274567) (lf 14496292900) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 9002920909869565952008) (lf 3424567) (lf 3424567))) (node (node (lf 14698373275) (lf 8855401004873196158992) (lf 7748515317645549535288) (lf 14698373275)) (node (lf 7047012421) (lf 8265069186607118663734) (lf 7047012421) (lf 7047012421)) (node (lf 17248952553) (lf 12818677808) (lf 17248952553) (lf 17248952553)) (node (lf 3539297) (lf 972886380558991372) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 138551552344088) (lf 1044916484659019796) (lf 1089541)) (node (lf 31339370061863) (lf 1135030259721961496) (lf 134154915053676) (lf 31339370061863)) (node (lf 134704470319253) (lf 860288693024784392) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329366077) (lf 1099000918181838922) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1206980094371930122) (lf 981891933633462330) (lf 118761349333028) (lf 1206980094371930122)) (node (lf 7583703057) (lf 1080958479844114472) (lf 7583703057) (lf 7583703057)) (node (lf 1843423) (lf 860285395295158292) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 765686706665242632) (lf 3490065) (lf 3490065))) (node (node (lf 10182728842672787832836) (lf 6715371526736136437776) (lf 1044936275599491120) (lf 10182728842672787832836)) (node (lf 138001260109995) (lf 113261241368654) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789404841) (lf 107764957872166) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 7305577262904345001996) (lf 3178821) (lf 3178821))) (node (node (lf 87971467575436) (lf 981870486713761816) (lf 118759604715576) (lf 87971467575436)) (node (lf 14698537163) (lf 8043735281518988918842) (lf 14698537163) (lf 14698537163)) (node (lf 16309182643) (lf 122607492759602) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 81367081975828) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221666949) (lf 819747502097350696) (lf 93465736462372) (lf 13221666949)) (node (lf 128105521160329) (lf 927836091707932700) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248573974) (lf 666609717040283660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105591) (lf 127550597431391) (lf 2105591) (lf 2105591))) (node (node (lf 1171471) (lf 1008922877850550356) (lf 882806686598234150) (lf 1171471)) (node (lf 12416606357) (lf 837761897721184296) (lf 12416606357) (lf 12416606357)) (node (lf 1925349) (lf 118760074805268) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 828737102253850632) (lf 3408159) (lf 3408159))) (node (node (lf 1677910023) (lf 981879286431170576) (lf 1098986069003108400) (lf 1677910023)) (node (lf 4094042145) (lf 1135030262943416416) (lf 4094042145) (lf 4094042145)) (node (lf 16846250155) (lf 134153237332006) (lf 16846250155) (lf 16846250155)) (node (lf 3539273) (lf 882782497342275596) (lf 3539273) (lf 3539273))) (node (node (lf 1826977) (lf 95669054717976) (lf 1044950569250865212) (lf 1826977)) (node (lf 13893198023) (lf 8855401038958056620110) (lf 13893198023) (lf 13893198023)) (node (lf 16980549875) (lf 1099000916973879352) (lf 16980549875) (lf 16980549875)) (node (lf 3187075) (lf 1098959680723795988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677860873) (lf 117659288232022) (lf 101159096746020) (lf 1677860873)) (node (lf 129205167038635) (lf 8855256896282189807644) (lf 129205167038635) (lf 129205167038635)) (node (lf 15034163412) (lf 882810539720867852) (lf 15034163412) (lf 15034163412)) (node (lf 8658067553) (lf 630578721870413832) (lf 8658067553) (lf 8658067553))) (node (node (lf 26939175854089) (lf 1135030264486920288) (lf 127550597431334) (lf 26939175854089)) (node (lf 11437512781245968695318) (lf 8265123222106065813544) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7852597349) (lf 105015306240036) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 1098953083654209544) (lf 3162411) (lf 3162411))) (node (node (lf 10330428900450345582600) (lf 7896026197850478526480) (lf 134154915053616) (lf 10330428900450345582600)) (node (lf 1613893) (lf 7896161322331974303790) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 105015708942384) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 7231952416195958210572) (lf 3293523) (lf 3293523))) (node (node (lf 2214797329) (lf 1080959575597105176) (lf 945863681135755332) (lf 2214797329)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 945863680263340100) (lf 16577650871) (lf 16577650871)) (node (lf 94568939913232) (lf 7231952420594004721684) (lf 94568939913232) (lf 94568939913232))))) (node (node (node (node (lf 1335429) (lf 107214597963800) (lf 972886381095862292) (lf 1335429)) (node (lf 1315106069256880132) (lf 113257751363608) (lf 118760812675146) (lf 1315106069256880132)) (node (lf 64327135158341) (lf 860264503768612872) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 11476770955) (lf 107214061633582) (lf 118760409694244) (lf 11476770955)) (node (lf 104465350082702) (lf 1008892086491807772) (lf 104465350082702) (lf 104465350082702)) (node (lf 8389402709) (lf 1098955282677751820) (lf 8389402709) (lf 8389402709)) (node (lf 3318163) (lf 118756382900232) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 774704907478597648) (lf 882803388063301680) (lf 10134659219)) (node (lf 12416639145) (lf 1008906383632629814) (lf 12416639145) (lf 12416639145)) (node (lf 16577798375) (lf 12818677796) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 9002956938666584981512) (lf 3391803) (lf 3391803))) (node (node (lf 1946378253) (lf 8855446040869469945872) (lf 9002893914660080746552) (lf 1946378253)) (node (lf 180326886850628) (lf 954863184614424630) (lf 180326886850628) (lf 180326886850628)) (node (lf 7852679219) (lf 134148203995184) (lf 7852679219) (lf 7852679219)) (node (lf 3309923) (lf 909804097791148044) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630585349) (lf 837759151358033948) (lf 101158828163108) (lf 4630585349)) (node (lf 57728185999399) (lf 774711505353768988) (lf 57728185999399) (lf 57728185999399)) (node (lf 134704470204565) (lf 882780300131205128) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754468946164) (lf 115455969452114) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 95118293049483) (lf 1135009371618508858) (lf 14496399396) (lf 95118293049483)) (node (lf 11289920815357227327522) (lf 6862972514117985091624) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1843297) (lf 122605479100436) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 801715503818473480) (lf 3277077) (lf 3277077))) (node (node (lf 10182981046450943836164) (lf 7895963147455695224848) (lf 111055640952880) (lf 10182981046450943836164)) (node (lf 1126004372998078618) (lf 1080980470345105492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1080992019110461608) (lf 111063492804646) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293509) (lf 666609717912698892) (lf 3293509) (lf 3293509))) (node (node (lf 270351) (lf 1134992876326060056) (lf 891820483057057852) (lf 270351)) (node (lf 8634058124478159274122) (lf 9298113878533520130106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528306159701) (lf 882806688410271800) (lf 66528306159701) (lf 66528306159701)) (node (lf 3178869) (lf 891794094777729044) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4764803079) (lf 1080956280485314600) (lf 107756703318052) (lf 4764803079)) (node (lf 127555698237576) (lf 1008900885000749084) (lf 127555698237576) (lf 127555698237576)) (node (lf 135804250415303) (lf 122604942032908) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 134155384815724) (lf 2056439) (lf 2056439))) (node (node (lf 9731956875) (lf 981902379597906006) (lf 14496006182) (lf 9731956875)) (node (lf 12349489300) (lf 8043708250025619996712) (lf 12349489300) (lf 12349489300)) (node (lf 1925351) (lf 105013293449236) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 7748461248061741924360) (lf 3522847) (lf 3522847))) (node (node (lf 5838921751) (lf 1135001673762045968) (lf 1098987168514752560) (lf 5838921751)) (node (lf 1441222253529727008) (lf 7822239238048180518958) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 68727060930661) (lf 105014769451050) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260747) (lf 7748398199865981878284) (lf 3260747) (lf 3260747))) (node (node (lf 1826971) (lf 116559775957016) (lf 127550597431356) (lf 1826971)) (node (lf 131405532717255) (lf 981897976518230094) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549845) (lf 14497079356) (lf 16980549845) (lf 16980549845)) (node (lf 3383707) (lf 828743699055116308) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454791) (lf 123156845821987) (lf 945857082320945188) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 8264979100320919928860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107521051) (lf 1004411577950584844) (lf 6107521051) (lf 6107521051)) (node (lf 1056889) (lf 6789068426640514777096) (lf 1056889) (lf 1056889))) (node (node (lf 10035244958226898321416) (lf 138551552344184) (lf 882798990016774186) (lf 10035244958226898321416)) (node (lf 135801968418967) (lf 1008898683561574440) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693637) (lf 12818284580) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 972885280778911752) (lf 3359023) (lf 3359023))) (node (node (lf 6107144219) (lf 8855274904083629555728) (lf 972878686527619122) (lf 6107144219)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 107764957872176) (lf 16040943791) (lf 16040943791)) (node (lf 3490135) (lf 972878683977482252) (lf 3490135) (lf 3490135))) (node (node (lf 6509830161) (lf 954863182198259736) (lf 1098997069488488516) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 1135023662652391508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950943288) (lf 1044942878508122180) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 878304191582781456) (lf 972878684514353172) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1335431) (lf 117658683621400) (lf 909808495837659156) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 1080981565829988376) (lf 1044953874899468370) (lf 88859811120685952419553314)) (node (lf 5704818709) (lf 666607518017028104) (lf 5704818709) (lf 5704818709)) (node (lf 9298289549712696230074) (lf 122610043666506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476885643) (lf 981891933365026870) (lf 909835981346619428) (lf 11476885643)) (node (lf 3288719401) (lf 1134992876326813724) (lf 3288719401) (lf 3288719401)) (node (lf 1567320846489043028) (lf 122605478903828) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 3178765) (lf 74770012225544) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 7822122127965194256400) (lf 97863783039024) (lf 12013723795)) (node (lf 67624059232307) (lf 1008908582655885370) (lf 67624059232307) (lf 67624059232307)) (node (lf 1108016365787996358) (lf 134148203995172) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3350935) (lf 1044909887589253128) (lf 3350935) (lf 3350935))) (node (node (lf 4093878293) (lf 9298239956233342550032) (lf 891813888537444408) (lf 4093878293)) (node (lf 180326886834184) (lf 8855446061760190873654) (lf 180326886834184) (lf 180326886834184)) (node (lf 16577896691) (lf 882810542271004722) (lf 16577896691) (lf 16577896691)) (node (lf 3178861) (lf 9002956940865608237068) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483200005) (lf 963877533110681628) (lf 14495825956) (lf 2483200005)) (node (lf 57727649128485) (lf 7895963154052764991516) (lf 57727649128485) (lf 57727649128485)) (node (lf 9002984002601856041108) (lf 945830694914506760) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17181942004) (lf 127557845188703) (lf 17181942004) (lf 17181942004))) (node (node (lf 95118293082253) (lf 981897981551394894) (lf 134148204101668) (lf 95118293082253)) (node (lf 12282388627) (lf 8264925063722461151272) (lf 12282388627) (lf 12282388627)) (node (lf 1153045214564909216) (lf 891817739512496148) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408153) (lf 891787497708060680) (lf 3408153) (lf 3408153))) (node (node (lf 14295408787) (lf 756683910288834576) (lf 7248248880) (lf 14295408787)) (node (lf 8389107771) (lf 1080981569856733270) (lf 8389107771) (lf 8389107771)) (node (lf 1925227) (lf 122609640030246) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 828739301008506892) (lf 3227975) (lf 3227975))) (node (node (lf 188431) (lf 837761893560287256) (lf 1044942872669356092) (lf 188431)) (node (lf 1613965) (lf 1135009369001230394) (lf 1613965) (lf 1613965)) (node (lf 66528306045013) (lf 945860937456959544) (lf 66528306045013) (lf 66528306045013)) (node (lf 3342709) (lf 1044916484390027284) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13355786375) (lf 107214062059566) (lf 14495907876) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 6862972507520915324956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 9076798002144061571222) (lf 105012756086796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023663) (lf 6272523563778688778248) (lf 2023663) (lf 2023663))) (node (node (lf 11745222795) (lf 1135024766928781398) (lf 909834881834975270) (lf 11745222795)) (node (lf 16376021140) (lf 9298086847040151207976) (lf 16376021140) (lf 16376021140)) (node (lf 1990891) (lf 1099000914557960212) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 9002839845076273135624) (lf 3260709) (lf 3260709))) (node (node (lf 14429642887) (lf 7822203192758487072784) (lf 111057922768944) (lf 14429642887)) (node (lf 565315) (lf 7600896323561772761134) (lf 565315) (lf 565315)) (node (lf 1639378441399517284) (lf 118760074985514) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440975) (lf 76969840869388) (lf 3440975) (lf 3440975))) (node (node (lf 1564815) (lf 11543707672) (lf 8560181070686570725444) (lf 1564815)) (node (lf 1695889) (lf 9298167932724164952142) (lf 1695889) (lf 1695889)) (node (lf 8121147507) (lf 14966161468) (lf 8121147507) (lf 8121147507)) (node (lf 3539327) (lf 909808493555744788) (lf 3539327) (lf 3539327)))) (node (node (node (lf 756683911430455428) (lf 131952938975267) (lf 1098979471933243428) (lf 756683911430455428)) (node (lf 1417386) (lf 8265069172313467502620) (lf 1417386) (lf 1417386)) (node (lf 138003407790235) (lf 945832893937762316) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050865) (lf 7748299118475156291592) (lf 17249050865) (lf 17249050865))) (node (node (lf 9731956877) (lf 783705503086870544) (lf 1098971775351783466) (lf 9731956877)) (node (lf 1107989974287310998) (lf 1134999473396580392) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6778560549) (lf 108858027065380) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 7453376393276635529224) (lf 3244337) (lf 3244337))) (node (node (lf 10537361555) (lf 8265069165716397735952) (lf 882806686598266936) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 981880384332185646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 108858027065392) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293533) (lf 909804095509331980) (lf 3293533) (lf 3293533))) (node (node (lf 15100813457) (lf 1080963973643681816) (lf 972888583474593862) (lf 15100813457)) (node (lf 133605092925651) (lf 9298239994716249522262) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710125199416) (lf 122608700719172) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 963877532305375248) (lf 882786895388966932) (lf 963877532305375248) (lf 963877532305375248)))))))
set_option maxRecDepth 524288 in
private def p34765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c38052cba59613f427c91fca597426c27a909ca59308f4118903aa58f415c11590c48e63049c2064217842e1cc2164c02d24920b2417e52c58966056c016817f03c51bde3eb86f68d971f4c36552658b1649943ae52c38c1e183427452c18c2218ea95fc6150802121295ec7290f171e343c552a983f20d6a94ec04b24d200b294bc60b02f60ca23d0c3470c3615b433444bf895e12fa0d9c4b1068e187433441b18362071c0d9471b89961c6c2af46998846043409b421589e6085234bc09f09ba136c26b827b030e00b2347c6db042f1f4434c4213820601fa002c4eb000a46b428190792322080c02182170dc21a5c39b8005235a140c8c8835f20f2010c28092a9236100160028ed920f2091495e929d234213ac8d7854324761b7434787a104264a5c2ac4213a35e084c31691b0a52b4a5476c52bd806a41e2956c67f0c694a7694e83b923214a9e2ae92a5a5661b7294ec005072a3b6294cc7730fae1af294ac3952321469e316855e800b00148d75177847e48ea002c00520f11b9626984cd0715001600282130a42141c94a86e48e371e7c3e787908dcb00148d080991eee028c8838545040613ac94e92990db91a4e2c1855a800b084c8d8800509aa134c83c86e523220124016871b254e1a4a38dc5950b2e469c09391768d2741e438d8ff7007e084c8d8820309d6085436f86930f7646bc94dc62d0842172238dd079042646c400284d509a61b948c88049005a046c8bb859709d646bc94d8211023a469c209871a8423080c108529ba54e41e292dc20325351c6e36f86930f7618b42e446ef8a86156a372d07900860d7c1018213236213ac37280471fee1bbc94346e5a0f2010c1018005042646c427584d509a600b437286ef8e6e1a5c37092ac8dcb0d7c94383711fee105c08e91a68d1315142ad4005a35e460c8698005046644b2002c4eb042646c402990d300be466c287801d254a1c6c88385450c5e0014344925a800b1514000820509aa134437286ef0e02088c132800505c60c6c16691768e37434c10284eb20f208b48d7871b04214ac606681a5034e078a952d0d3254a4ac295dc38f23214ae6927879ea56f157c95ac73325671f043d052b1840a13ac83c822d04294a9683c805300be466c36c86890dca434c102850f045a08849529107051644b2952d1af0e37133c26a805f2336143c86986d90d121b940298205045a0884144827b0dba1a3c38d879106c2084c29084eb0a0e4a94265854307724682957c62f0b914a9618d801d002246c42ca91a723060b843178345085a064c0a44213842641e428291910086080c27592a5255b4a9c10a52ab8f3e156a109c50504264642953c23f22594a969528ff70a0a464428091ad09aa134c2668dc31b8a0e3c1ca919b1db2017c1c5804707aa00b4934810700f94a9637086970e6e14148c8841f20f214148c8804306be13ac1b852a18d261eec2e447518bde058417e42138ea2468495087370d2e1b84399868f0d4202647bb92a709d6021c10980ac8ea34a9c27587510e6e1a5c37092a4a54f00f401b92a68ea30d7c27584cd010e009c00d92ab236214048d791ad20f2150c1c7919b07160f0c1d587510d121b643cf923b0a52156a955c35f255313ac20e8370a54f3b649458f76a54b41e4951c203042d4a861af84eb01323ddc01e83712542466c1c791ad0a0210748d852a1899a009c00d92a0a53f1d443e7872ea5331a3c3d09298842702647bb803d0146441c103929f042641e2950c3cf07154a7e075801b00260894038807f1db14a7683c929b8076085a94ad1af0a860d8c83c8505236213ac2688087004e008c94a8ff7253618b4935879f0d121d441d6847108e6102c8d3529ba35e150c1b18505236213ac21691a70c5a11cc935925507594a5694a83bf1eed4a662ad92978b0644b294ac03f0a0a46c4043820325064a4e36e868f0d424a460ce80b0a51f006c009807ca51b1d443e786d8a517006c0099289820601f2943c4fb0082108c1b852858836043c09b528389fa085a940c5ef02c2117a93fc13724fb1b7c35bc7a90d6d49ee3a887cf0d3d49e60ce80b2a4ef054c2f0927582da49ce2fe92718d8a1e343e5526f8ae60a72936c1510bc60bc42fe85618e1a1f5c3e140858c221212041c0850022020a2aec56109861572935c5430abd49a608c811703c50a6e1a5829a8c7f12d42be83d88c7b18f4326863e8e871e0c3a152678c96162c3ea92658fae1eaa930c7cf0ea11cee344873a800b00140019260a4c71f3c377479b8c5e157a3b6c6930ed91a2e345879aa4c30c742cb82ba8e0f1a4c383473d8d161cf292fc3db08dd49763aa87c10ed51b9e37387d10e05496e3cf855ea4b31d6437a52578abe49563a887cf0f3d494e3e886e6852f0d2c14b47598d2e1d62378c6e70fa21bc2928c4332499493e3e786e4a49b0d9c1ba47058e0a1bce3e086f2a4971e24356c7b10d59056e0ad815f005949260ae81590059491e06882a301f5491603b80790059490e8c88411234d49060e481d1035d48fe0e581d3035d46ae20e8411235548f61c783951e0548ee1018212a47319543268183066d1fce3f98893054620224adc2a5055e256a3f9c2a5055e1fca91bc2a5055e25a291ad235246e00c401a8f24a46f48d4739803b1cb148d60198039007e396a919c1f906ad) (ReplayFast.packedGroup 6 0x4a8a976c26726ba074c9765391868619c41ac538f8e920e729c6c0d1054603e29c5c5310b214e26133935d270f196419c53858a0a49329c1c52126394e0625c839f26ff1d2c3c4537d8f264dee3ba844ea6f301bc07d53778256059a996d32d0b114dd60fb806f26e712e4990816ca6e3019c12a536f852e0a742bb8278a6db1b04355536b86ae4cac0b65369a4920bfa9b3c0d507994d9630e8488a6c70de42f28157089d4d8606983cd0726162a9afc359267a03e29adc569054a4d6a9aec26705354d6e9a086cb0b114d660c78486a6af05ec305832aa6ab054c0b65353830a121a9a8c56707954d3e03880faa69b0ebc243534b89f24ca49a4d2a50abd4d1e99c83caa68b063c30e8486a6870cac12e829aa68307ac99fc67b06b14cf63578728a67719f41ac533987420f0299bc5d30c694cd62808538a6671ea42c553318c22121a997c56706f20f32365c72b0f691afe36586be86a70c3c1548352a65b4b9c25c532b8d8a1ca2980c37907394bf62b3858aa5cf1e2c3d952dda2ee03ea966c75d0d514b262be829aa58f140c28c8538a56303ec8bb858aa5371db439a5283a49603ea93cc23920c149b602d805d03c5491e00786d0a34f07143ca51778d621ed2564c0d301f526f682b84fb20c91f7e2b982988fbb083498047db80964ac2164c34905911f661a592e68faf4b2496347d5807249e23e9c4f525351f4627e92ae8f9f13d48d347c7861a49b23e0c34b25f91eee4de8ac88f630d7c96e469980821a623d7c54725991e3601f92828f0713f4951421584060852109c04504251d8e2799176856b082415a420f8406083a130c20704c10996103826484c7081c131472d83ea491a111c2050445087e102821e84430814110421d840a08721d5c3630755097e103825e8577082415d42b784120ada1b8c35f06e10fde1b283f686ff0d841bf43f386ca0fca1fdc36507f50fd61b283f4879712b41e546c98e5a1b22395c72d0e551c4e39687128d8f1cb436346b18e5a1ac20e2c78d03891d363c687628d5f1e34357471f8f1a1d32362c78d0d891b8e38f86e28d4f1c7c353470b8e3e1c2a007c783001d1dfe3c1877e8d4b1e0c352476f8f061dba3d4c7b10f5d1d863d887608e971ec43a547758f8e1dd23a4c7c70e9104563e981148e2f1f4c38b47918fae1e4234ac7d70d291dce3eb87728ebb1f5c3ae47158fae1c52386c7d70e1905f63d4817c8f331ea43dd477d8f521df238ec7a90e391dee3e0877a8eab1f043aa46ff8f821bfa350c7c10d411bf63e886fc8dab1f3c36a46878f9e1a1a3b3c7cf0ecd192e3ed864a8f2f1f7c32547958fba192a3c9c7d90c951e463ea864a89971e5426546d78f26132a36ac79109951b4e3cc84ca8da31e5c26541c58daa0712366c6d303891b2636b81c48d671b440e246958d9a07120bec6c902f904563598114801f1a5400746918d22003a346c68d001d1a1e343800e889b12ac226444b8956112a227c4ab089d0f2625683c8879b12b41e643a986c60ea21d6c36307590e9e1b183a687f30d941fc4335868e0cd21bac36706e902162588084a617082c98552f9868e4be2982c36d26094aa633e92a8a5bf151c96f47318b5e1cc2943c35f250d4ca627c925aa64f07f425f46e580be1b9295fc4b1257d49be1a5926ea64b140c928429986960a621ecc4b507b109ce105827284ef082c13b4275841609d2240c4b109010ede1b583b685f70d2417d42ff86920bfa180c349060110161b6840486770d1c19d4333868e0cca13cc20b04f110361b6840c880f0db4203438d86d20e32231c4b308c51186259846088bf12cc22f42f986920be217ec34905f90b3610682cc84f7082c13d438b86d20e2a1c3c369070d0e261b4838888170db4205445b8966116a22ec4b308b912262588488890b12c424244838962120a243c4b1090d4bfe1b692fea5d3082c974528189664a023a8c3490ea14c8e0b493218f0e1b063e386c0a63f18b483246cf8d9e07123bbc78d0eed1c3e3e3870ea63b15cc2c8531b8d721ef298cc0e301be00b298bd3170836105c8075317a046108c8f653158c2218e2204c36d08114c4e1a580db24dd0cd63098334a5ef4bdc84a84151f6912e625384b886eb01241ba51f3a3e6107c81453118ade15b4274530f8f0e1f163e387c4937b0c44189830913794c1e983819f03423962983ce79033a3992204c5af08112b265649306a61b4c2452d4409824e1022985c36b0aa213a2984c33d16450cde1a3833695930c3c1838ac8a60f280418289caa60b04742055303a15e104484b4469896612bc2345301859a00b4138818b06714bfe25884b308094bf613383348573082415c4bb588323bda544ca89067a2ed297dc36d023a102297cc613066d4bde20f84111f754bd61b684088d3b1e0c34e52f3808e0202978c3690a320e2a977c0d105250ce61a38338a5db0d1c3098338a5d7060c0d752e98aa2028c13c429d86960a72973c29925cb15ec2bb84e8a5c7081c0448264a40f481c8f9839323b9481e1ca8391240d4b8601e92dca5bf081c0488264a5bb13dc1b847378f061cda35cc7830d711a661af819d250e1a6496dc7390d771c7c35d52d989ae136430f52d7899e134430f52d58ad20a9c0688290a5a719c41ab52d189ea00d4951479b89ea1e6a967d2630db14b3604882628e03)) (q (ReplayFast.packedGroup 6 0x305c00a801d05a2094c04054bb808630a41168215291a537ca5d8e3b002a007416894e1072a30f2a70c5210206094c03f54df8dc21cdc20c8370a9bb525c37054ab985208b410886df0db61e643458dfb295637ec6148511045a14b4a6e8e0105a25302a6ed48d1bda17cc2ca8db5059e374465c841b0fa1536e2a287cea9b3022c23983aca9af1b8c10854d584225286952855a9afb0e3c6be5289808a4a2263ccc5d294231e2a69c7a50d4a5292a68c5a325e9533e280843124995336316926aa99718b465054c98c663282a63c34929860a8ca62c8fd060e2512a61c3490696273c1838b009b3737341698d9aa98336d46bb834d1ba152fe26f827aa97b043ca5dc3470692523416685a51c75394e20e8e52a97352e427984f119f152e66fb84ff1a2552de1518aa0a96b0d1c1a494b382360b32a58c10327dd52be9388168a95b31242f98c2ea957160c6bb54a984f609faa53c09704f5529604480aca9471ce43718214a9430d1c1a5949f8aa2028c13d549d806a0852a4dd45d0fa552663db87d2a9031b64108546b8d7204daa2bc59507ed352627e923a9a6f12b406a81c49a5f0c244804d25821a51aa691c76f0dc1338632e81d5084a1212650c4f925463166952926a985330a46978ce11942316401d8d250db21b8436e92610d4a4acc1dc8d491a6e13e4691926b0116501c0584d2599c2328462c93291a913286a408c2998523284a2b841d1a49515e6708d4f808613fc1b887391a571b8c9514d259a9e0b546928d2a9a4f022ca494c299852349c2108d4e9a83114469dc05f0719151e0488547075934b604580b09a4f30a4207865d0caa107c20a8d2f1a7614142d1863b0bb530a667082031852353c3c68ce11a4e00fc6964c299a4e338401f8d41185234b637086b91a5a04da614cc2919c2515ca254d4199c200fc6a08d2f09fe526437092a2a933338427f803f292f1cdc1b84d418a0a0dd42188d40a92b017c94454938dc21a9405845c38dbe1e642e1549186920c62696c19f1a59523e2d185da9a4f043c0868d3b1a4e52361a3834928e7049c2d782cca64b013c9924d238a8a51cc691548ba5661562a44c20f290f51c405654858002000c13287050575520e27c855aa9030efc6974d259a4a34b2a3fc347069651b2692c34d1a4951f61838b1aa8f718bc5a9547989da1a4aa3bc7cf274e02c2a3ac089016151ce1a3834b0a7e150c13d80a31a6d4b8e2a292e2a8e31a8436e545f809e517aa37c503249951b604b8272a8d704d493e8214a8d300fc09a927d2475519e22892faa8cb14641c654638b3a044c1fb54618a0a10c41ba545f8a0a4efaa2ec7990dbd516e027924ca8b314141ba5457847a3492a2ac50306e9514e2d19304a8a3492ca1b544f8c121e429f3c1cb03a64f9aa26c70d0e414d7e33d81f5055e4d7a2d6c20b053116a62d685a884d300b498c8268a89700fc10754498bc217d2a23c569054e162a9d0c0d527415116327865f0b21510e0378ef6a8830304a1fc1fb035d1a3e347923aa87b063c30e848481af035c06c802ca67b4cf41ad543b8bda0c02a1cc67d286d4eee0fb93baa86f07dc25c543582a617842265153a2a60e448a55433856616cc16f5431a2e23c7c11e90baa85f0904830542da85a50bc83d823d225d50be125824520a550b675c8edb047e3a2a389c1f30e2550ae3c387890f8a1ea42fe86470b0d1c4e25c94230e261e3aa14c42708c54a7604b820b253917de2f1830d0bed509e24a849317e150961869414a8470c340a885e305e150860cf81a11e69507e8e291bd071e474252aca551692123c52e4a55891a126c52a52bba35a4aec8cd541d82c2118aa0dc48d136d50660f9816ca82f17842fc541582a2502a090c1250242078aa09c049010150461fe845aa81f05140d4540d835e4bac0c08278a81719d49b9c1f326e55026764839122a9501e24a83aca80b0d1c0c181e2a807060c19c540180de4eca9ebca35091a289a391c15727ad1c5e19587170e454cee0fc933a8d7f07f4975453d8d7e063c9ac83388a7714ec266853ca7ff038c14e46cd8d9a03e29fec04501994fee1fe845ea7f3015411153db8afa4f6a9fbc29727eb076418053f380de05b29f8c6c50e214fbe023807ca7db056417c53eb8ec21e229f4c0cb25d54f9e06581a8a7cb058423053e381a603445b653e1881a11029efd31905394f761b6836b09054f6e073829ca7b3060c0d653d78bca0bba35fc3b5031a121a0d1c6bf03454dee9bd875ea7ab1b243b246b38d821aca9e9c04b019909a6134829aa79f0a6414b865f279d4e6e1e683cb0a1e4e6c1d653d1853a4f3e0ec82fea593039c96453cd8d4e1ce237ac26500aa003c37a53cb8afa0fb29e4c067278f148412c53c58cba18ea9e1c04724da00b29e0c6c10e4a0d6a9a6c61126994efe21b924ca77b046c19b535984ee09cc2a89358a777034c07c535d8cb24d729dcc7730f0a12e29dbc17f03024912962c0bd25894ed60bf818100594ece0a8816ca76306140d746cd8d5a1b32958c52900e24ac29d7c17f027a06b29d6c4b9264205ba9d5c64f0cae18ea9d4c55f274f1a9c3d353a58d02184c31d53a38bce19a29d0c56b079516a62d48668a73f15ac148539d8e521e2c25c538983064e229cdc7590da14e660658282a72f017c03e53958a9e09ea9c9c6870db2) (q (ReplayFast.packedGroup 6 0x1a8434654eb836a12e2999d3330e4d53a607583eca9cf0a2c11054e3823a1032646c4b30962538a60dcc1b191953962d192fea9c70474203473186da1cc2a6fc05f0711306e25984b5071e31dc1ca838900be306aa6ec681264d52f62f081530cee0c4c1ad87250d821dd43e2816d2977113c1c985fca96b2a2ca56c48d1505525e30e818f0671506e2a18c7d89ee31f24d7c9af283626c2a4ac42b06e95216090842725e94fe602c8220a55f13241fc529ba4fe4ca23b7c3b91d251c263b78708a4af18442404e3b8c421572700c08b015912260c284889bef015411043ab8116150c1d54dbf8a224fe26cdc3e3071531be637923a9a131aec09a4cf38cae193c677c5d50c6d33762f7941c9973022c2a1925707551c1e01d80351ccd09b6136818b06650ad638384c504221b64931870105691c1e15b94850e0e1b7c1074cb3a5360dc2657c227247531be92986da856b0adc15a84c90016099261ac04309fe0dc260bc28b1b1105f664d8c17186a05f2626ccc90bf130d62078d4e982f05f464d87d11b3e32e461494e5007e3744107810d081e1b8435c8c16982b4d2491d426182260982315c4ff0b37010c95142618b3a0fe20becc9b02fa374402184ff04c21b8439b8ddb0f62107c6594261985248ec1138d7282fb326c3e8817d18de3194626804309fe4a8c37086b904bf04340cf841f026d0666043827a82fb326c3e8825f197200fc6cf8c1505ae0b7c2cd8dfb09f24a8c36c86e10dbe1b7493187010d724acc0be8d091ab105f638e8303021a30a418e854503320aec15a826104ca18ac313859905d20a2c147828d011a1e5467981c503ce05f22cdccb90c4237ec01f8c1509f24a8c36c86df0dba498c380871d2566066461a8d5883330434614831d0a8a098413282bb068a0ad42ac828f051a02342cc859b0cf6066417491a684bf0b7c12f8caf19af010c27f92a30dc21cdc20f837084bf010c27f92a30dba4acc36c870124c6353c20f825f194e538466b853f099e137c677425f863a3374130825f0992347600582ba99bb3374614417d863a07c4338835b0e521c840e2879102220234303817c99e70d0c0974cef8abe18842ed4cdd851632aa664c72b0f99326e3e88cf918a6366c67b8cf319de337464d82d51a3a13ec2cb841d1b7e339ca708d170a7e33226f6c7990f4536fe67982d51a3a10742cb84fb19ee37dc0018ded1b7d37de18e859705761c043db85c91bdb18bc68b4cdd99ba33ba6f0c04529291c2e15d870b0da5337620f8cdc9b9b19dc1ad4b2586862c9266ec10d19ee345c27b8cdc9b8f04dc35b873506e136fe2e494970f7936ee08e81489a13538426784df0bb52e2e1a3834917160d0c5334c958a8a157a61ad4e10a7e157a617c5191a811f46a4687d1186a33e46848c951a3a0b4c64d8c2f0832326c67b8cdd80820dc439c86bb182d32563e88cf9186a314c66e94b5193652346848c951a2e4abc67b4cdd99ba345a6cdccf7069a33aa66ec4df29c2339c2a2948d1a12105c2ca8cf7199318bc2e487b925661e6a64acdbb0f7931269278220986b1f4467c84f71a2d1f46a468c290fa213fc27e8ded1c020b441698db51ba232e4114803f185e512c37086b9082a305e0cf81368fa330d46cd87d1182e107c6248c951963010ca564c959bc230a263ec371256a156a624c3490632010c6244c69845648ea624c2252959305ea468cc9182e32c41688cdd082e32ac0218c29044e52b260bd48d1992010c614822924761b8439b8c1719ba30f620b8370982f0d1c1a485a5059a005400e830306921eec03e82508fa3366c3e88c17189a0c0c1a481032955305e61487d1045203ac61a8043291a48ec370869d29ba305c6248419020630f2624cc290086537a617c10b2979305e636834d18bd1f4661a80431b36305ca468df70fa231f46268c6929760b4464a47d1808652343e88103185e312491d86e11b771cdc9434c4985a2010ca468e3b083252b2617c0431b8e36fc61794bb1b9a0e442808dbb0a323122a5dd4e324751f463e88cb0a923093ca4847d1a91a33241688cdd0b2a105c0218cd724761b7c3cc87d1196537de6148227195630a41138df71b2a0b446b74df79852089c021948d2546538c6c24c359b36305ca468c291bee31bc6f68cb9007e52ec61a94e3247653961138d76a9c7165420d810f0db21b8436f87670d721e641fc9285092a172261ac0eb007e30a470082d11b6a08a491d86e10d3a53740818c34a9bb01540b28074a97700fc6148d77044e48ec36e92b329763564a708dd11bf614fca60c6330abd4abe20d8595255d52ee6bb94bb04ba09faa5dcc29044e0d241a5947f1ab20a2c4a18aa116022c3c1848db5049e30d403789ce9b370b3c6cd94c09bc3089c1148d6e9b370b3c169948d056652ec6f08d9a93c70c2418989e29bc3010ca6e87829b37366c6f0834d1b2953861a3834b294d537e11494aca97710742088e3aa95b537491d54ab84a21eea624c2510a71305ea468c29045a52ac0218c1705a652d42c982cf042a1b7c3cc94bb29be0e5461e8c49295a105c2e354bb98fa3254a5d8c68a9bf14841298c1ca977105c65fc5f30b8d30760818082982f52ac60b8c4d197e0e5460e4cbf808a0e3ca4a8cbe982f52ac0218c29045a08543708737250e14841a38349297632542d28395059a) (ReplayFast.packedGroup 6 0x97e12f956d0a421964328863b04aa55d428290bf0c622d4c2928b54aaeb426c1e083d10dca0e3c852557387be15faab8c3d32a51097eab686590ca218ec12f858325b718cc5a9425f877e55b429084eb0a0e426c16a8fc10082107c1b892db05aa0b447e0825f20d955b629086590ca242342c182552ada42042828637211e55be3168b52aadb55b41e9956aaadb1b94ab5c38f210555a601e941aaacf150c8dc556587a61b92a6ad5630466410c2c194d4aac72abc2928ab0aac318c4791555f826e557600580b0aab707ec084555995660d0c51b55578c5a3bbaaaacb53067e2c82aa9c6590ca233baa6ac52b16a11a461048690a90b13e4a6a529b80764a6a714ce29290909a62d68268aaa34b9414e53ad83e64eb2164c4e5059132fe2778cbe88d302242344d25807e3492a00c1ef280114f630e853ca6b719ec9ad554f807648eaaa6c03f2475552e01e8370aa9313dc9355427891e509a9c6c1f527190d4e0f78352a92b057417f48218bde20826dfc2391b7d514e28294948e0f010c38353b18852519a9c8c1eb27214b860fe93b0a4670d7c97047af840e1eba3c6c2030f1922de33e9232908f10bca294837906e22dc19e8846906f0cfc1a18836aa8f0a7c4254e2f883638baaa2d42d0476092474c5543811215141315541a6de09ca9f2c5ef27c954fe28a85170cd154f62f182eeaa77099ca4b553987fa54de0c28484aa6b480c23991feaa67012403e553189b6134c299552f80c60e22a96c1d1039206aaa95c549076d54a628d838aaa4f01840f1542f848e0934a1740d983f603640f15525a1e248c4a91c511044154868f0862d23c5547e16781ac8d1f1a3c03a551d985208ac1138c2c81bb12d406e81e2a83b07c40b44821a83a05842138460903f207c41084e8aa3707ac0fa81f111f1545e3bd876aaa2307e40f88a2ca6c3159c06987290e4e1abc3a687a926c203ea2bac57509d116962d285daaa13025c13c54e58ca2196431a534382e2074c9a154e386120c1c51654b58cea505a717c03f2a2d35a67178d091ad14ee633a81f3277250d2a4ec4b30962168c206527f807e49fc91d53d5a96a2a126b8c23f1ae14df63b987c2a55f11cc95794d8a59f080c3c692cf0f5d4bce3a186e09c53109ca724d818836171a65ed50d1a893146a2e923a984300fc09a4aab895e12c45558aad091e28da60dc2452939302604b8276975f306c63946d19c82055462886d1077e32f2472ce2908e638e2349c693153914362398bae88d3068405841559c8211a40aa86d1077232f2234c50d08d205546848e4119d223941dc8cfc91cb151404484ed06be00f44728d211a225444685841125c21cbc39c87330ece1a9c95982d30162157c678849504c123961af841d29b64ad4970450d9c82055466d8a2f1c260e3c723850d1bfd1b46368838f198511a60aa84691c8223945178d8091cb0ee41c78d7a8d2730242478c0e88d3055468480a70502199432985911c821d8c36e92b30d26239423446938ec61b7495986e10e6e00ec279840f1a120dc41dc869291cb12bc25885830aba2d2c2468b468d2737fc6ae85450d2511a62348e468ec700ec3b1459b82260aea252c701056d101e2888055047208820aace410b3605546638407197a129466186d1aa060e5461044a5871e32f2203ccdf1c82334c2778407199a165420986d11986143c25246d1896612d41c38509094b00342a18cda880f12cc2588425080d11de00a924c82ab166c23b86d125e61434a7e8e41094a12c47268e3308e623949be8154a5e7166c23b86d129fa390428692f31c9a13bc7198595081e3904291800d26fb150c72352f39c9a196c32984b11c66104c23986352a12391a3acce4d0be63712368ce1f0a1b10cc234450ba7aa0f2a23bd50d08ed0036239836329b21d5c3ac876d0da200341fc4155882611cc2ca84ef06c653643ab87590f321db436885c107e60fe4285850d0a1e188c314815526f91a461b1951902261a4223bd2f31be911d623b8475234d4bce2cd8e4109e200f497983710e721b8c6a28d11045a0852979c41d1c9932de25984b129c532b602f92f2993f543421c459b9c82166c64f8cad014e0f02656c50528b5327ea728cc7199a336c276854329b249843cf8cac8b3739042cd8cc70116327c01d925b0dc21a9405881a1196d496e279925aaa3311cc1304cad8d2632b22cdc42f086e103c720859b19fa342c68384f1007a0dc4239872f0ece09841698cf08b3739042078437086a37d401d84f306e213cc39c86e30b353906a868e408f2717d43e28792aa2f16545149284aa2b18b44c546918eda1a42a89d30f0bf954462148c8caa1f165c2e4550d895e12cc236550ba53e1ec2a84c62d17d94bfe2a18473074d101e20392ff002a1344926550788565392a82c5050862516aa81c4b3096a537aa80d2a10e6953fe0868134a9fb10b464654fb884a0dd2a7cc4df081953de25784b115162fb42478bf09a1312c425a8449814615441db44478082342494343c78892111c1e383c5234d53d600d80cca9e71f142fe54ef855e53baa78c4b309621cc2517c4b3096212d41c3838909ae006c1db4a29a63617224d7c9af145e289424d8a28945f123c24a8a2e9a13342439c539f81aa4e7a923c10f0b2a491aa77c67b0ace07d4a76d33306b54b9e973858a8d1b)))) (q (q (ReplayFast.packedGroup 6 0x493c28094e5069e0944b1c96271df658dc791562786a20a2402a821d05c6589ab1cd0e321e258de2de8370ac6b0abc4a443c987420f22b18c6752c6558b678f91f907224832a45d48b0db958ae2de834eac5351ecb14962d12a60a8c586962b2c6158b6b169628ac6707dc25c924b01e94fe628993f8ac630114333866500fa4a3c02d805d04a61f6cb17c50105c158b61a8857d0cca0fb4022807d251e016c02e93fd26de07f4a025629a8f658a44a982a3161a0944b15c9530afa07d44ee830312a62cb406980a700de03d435586c1280257b2b14d47b04a251ec12a8501062e589e83795bb0a4a19cc18196210bc605442fe87cb0f861b1438682ef0566507409582de8f8f41bc2928673062e56ec3e39621855e2512b08c1eb06864b4aa3dc25f28f608f411d95a505560f9c5a589dd0cfa197c9b995c70296054458c96172aaa569e15e8300a8f75694b08962501b62abcad3947b2c420d3403383e7155a19e4ae193ad025606c2a3dd5a5155e0f9c55689b92b8e0c4ca3d45b98b721b52ad3c3e7155a04240fd95532b4d5896adc8aaeac470884a40d24f29015886aa99558a8e300eca3894a4ac3f00ec0579471a8e248eab0ecf1b2c3747d41c89208ac33438c1c890e8ac2356941f396112c2f1964328863aac235844ad282ab16962d4c060961589362962b09d28d07595846ad283e72aa62ab455980c1093628daad3ca370936569a0dac465264d05be2ff87cb0d8a05ae0b781b502d5583e1c78f90ac173bec871960b23c158362118d4eac17015c2898220ab4b569455782a912a558261c580e3052d581e0c39244849309241179040ab1319dc9b54f799cc63de41ca8f6e9d0f091c1178e86a36756248d9536b83e24daab02c0592a45580e1b98506ac03017423155ff8cea544aafece8704663a62afdc3e715e957e674b8231207d57de6648356a4e7178c9399400ab83037cae054238cee07c4a1155f583e257ce1ab8cc90bf948f678c923d1ded57c6808841d206157be0fd80c101b957b618b8b18abd7178c0a891a6abd342d4119903eabcf571c4ee55e58cea578e0f984b8a9eb0044a7a5583a176560c85255e182a24dca378c6f10441577e3a7872b06ae07ac05755dd88ca0e1aaedc92b00e623f2aecc067061227544e882ff029605844ec85e1064d4e3e9c7875eabaf0a944e74b239d2e425c1c890a0864f0de4980844f0ee61d1a0dec5630cbe41bcae695d7060e15f4acb839d16362cbc12e874705f61c543ae82b3057a0f3459181bd064d575e32f95cd060e15f458d8b2f05fe0de40b08b40a89b18b41a75423a84651341ab55d586262ce2ae9c30913a1574621995cf87ce11baae6c2a5161d5726ae48aa4a6ff4dfc25c559d8ce65672ae5c0331d1d1f263a587c8ab930de455455c783e222daae2c1f113b9570e15589b8ab83025c14b55bf83f607fc52b5323a64612e2adec379089d56ee15788fcab730a941558aa0ab6f07e445b55b595462ac418689b8ab670abc4a5558d8a562aba06ec0dd03b20422a6ac393072a478245bc67d273a22daa3dc2ab15614b6e76e80f11ef541be1578954a08b0a9c58743d3804603321a8c2a5055e250a1a7c2af12ad097e328825f06a20f4c32c834f208a0d3483d85010c6e51ec83f5045ab1a41ba1a7c65107a6196432f858525b6535428086370c660abc1a6834f12ae2d54ad890452a27544c25c55b18bc2178c5a18b1d2b5b058417f54d5a5b60f4c1a6907aa5b719441e98659211641bc280863725b62d5418989e0a5b71404316908e87a70f4c96d8501211653542ea8b52a9ab196431083432aaa535452c54f38d4a380296dd5ad07a64b6c280908b0cb2194431d94f2ab5b0f4c96d85d52b4d037626784cd0cce55fc08480dd01b615fa96dc5010c66422a3eec40f08dd0f4e32c86510c6e0f4c96d86590ca218dc1e987dd2b5a18bca79d4f316a956be2f185fca9e71614059c2af12ae0d3c18183e7169e0c5c25c8b1d0f0e178ca7940af8166000405755ad8b0a0c0c3198b55055e0d3c4ab85ff0f961e2c25c904587ce2d3a3eed5ad16a655543178aaf09a6134433386590cca0d0c154829f14b2254c586818303f6036c0f18337208a0bcc08f82cf046206a474e80bd24da1f72ad6d5a70c5e14ec85e55ab859e06a21e9c6590ca218dc84583d3211d56a602f92f087a7140c84083030a76093cab785851d1a133431683912112420c1e9838708a2421c20b8b3b08ca2d3c45b81f92739569e1558ab2ab4b0abc155892aab474c3c25c55a183f60304084559f8f624ad4aa4559983060cdaac2c08701590d4612f908d2b320d44ac255998a0242ea1a8d08d217e1964328863706a2564e3188b5286a3097c84686590ca218dcac990bf06a20c5c18185632b322d5458e959d8bc6161c2fe959b8f8a1eb2accc6312119565e06d8296ab2b255c19f8946ab27097c29d90baab1f1e24ac3c7a90b0d097e12f958f2b0d564657d83131391563e2c1852104a656345578233206d56365a8958b86262772ac4d195072a3b72ac3c25f211a56161a6907cab070e3c84d5581854a292aabfc1c703a60422abec1fb035155ee0a99372aaf3017c1c55575966e2d4cab6c5bd16a153560c182d1066d097ea6a956d04be160caba55778cb255545a982d1066e0d0c0c18a58aaeb1964328863b25b5) (ReplayFast.packedGroup 6 0x1b6c10840dd8cea0c0ca8985e32bd902ce907821f28f6097c1cb90ef016603740fd81ff04aa15f4144830301d6089427584cd0a421404281870724761b6437086dd249e1a9439b92b30cf61a741bb838b0022014c00e86d31cce3bec7528efd07360884aef84c70f351b4e91d86e10e6e0dc420781490da64c1cb0f46d399ae396234ec69d06e21b4a34ec40f08de3ea47814397a41e51ec12f821f21de02cc06e81ff03f607942758225006a48ec075867b2afe15f4370869d0606133432c86511e9e0ddc1c582550022014c00e85210a0201d47c383970e9e1d2c395878906ae12e4adf863706862d3a7c3c03524761b8439b8371081e11bc0a48f872c3e04b47c6c41d20593e1e7d292871e693d3e2be828909d6089401a923b0dba4acc37087370d4a1b6492782550a02140c7c6960b1e9e02b404380071c023e1c90693f921bd3e1e32c952b090a3e1c9fc90e121bb11bc1fe846c9f0f43748f18221098e1f3a7a7cf4f27f23e1a7c6c371081e11bc7c6961aa41f0944a3d520da3b638047c34f8d87223e343d850ef899e1334ab9821ea1d30a945854f938626273a756c44508d91616289837e8167097ca3d821f04aa089405985851f260f9c7564fa9a7f23a9a756c5030a02148432c86512bde18d47568efd0c5a2d3c52e81ed27013ab62be82890a0213ac021923b0db21b8436e924f0e6e4acc3d88ead27f23ea497880530442131c2af86332aad3ab620e8eac9f2751ec10f822504be13ac01a923b0db21b8436e924f0d3a1cdc95983e7099e565ca84857d05120eec08280ff0a061404290830301d613ac33386651f2643bc02a93f9043a01d4874815125e2018c0f1832d05be04ac1cb941d0d8e1d3a877d0e5299a437a874d52124d6476a7c9c57d0a02134426686670cca197c1c887b1081e3e4c7d4c40f08de3e327d3c18f030e102a7c6c41d241502ce12a85010a42089432c86511f1a19ec77686372ac202cc5aa4f8d899e565ca84857d0512041407f85210ac619ec2c387ad0e920f9c275803524761b8439b86d9249e140c2908f8d21c64fe41cb4f8d8a02134427584cd0cce199432f839106e2103c7c68f93a5e20e1c00e806303c6063c237840b08bd3e3620e92108f9331bc9fc47c78cea1d960b6837da4e217e210fc25f28f658a410f837d0afa16d64a9854185462c3210fc4cf099a15fc144825f28f658a41be822509d6158c32f8953165a12b406985b50a4214042818b5129ca2d4c335821f00ce093c0fa87650f8e553c36e92b30ab6150c2a083cb0ec2192c2f185e1163256b459f47c780ce034c7c980f50d521d741e583cd0a864fe495c855a8ecb08942b18765007648ec36c86e1249e1cdcb1c93f9073a0f343ae87468ecb3e347d585bd1a9d087e5a8866b0a06140429080d3095a0a2411284eb0ac61c1c91d86d90dc21b749278737256607d412883030f8e156c26385430a820f2c3af87650ec21f14395864b2c7e4b4c2f187b10c5e087c87247c78e0e48ec37087370db2493c33580d32c724fe41e6875f0f8a58fc6a78efb01e23e3235fd48127f116d612f947b2c520df44a98b2d01a6089427585630b6a0fb412a806704a60c0c4ee81ef0f8e553c36e92b30aba156c310854307961d9439592d30686555435f8a588f8f07bc06982250ac603d4354875d0796177e2a194848b6b0df459684cf099a15fc144822509d60954abc82530f8e00ec91d86d9249e16d42ef920c8b6b0c0c4a982250ac627743e485b50a0a01241b994e500fa2cdc5a980532ada54923e4c0d3071e43a41e68511043e1d7c36094008f8f3e9c28283731f565394aba471f86122d422dad1e10b6a47e2369cef127f23a922efd3f921dd16d6b0290e28793010c91d437d86a215f4b1a84ad268e089410184eb099a158cabc871f0b0a160c3e385010a0641bc1be954f0dc60f241bd960f06c2155436985b50c06177c3c943c98b060d442be96350ac6019c1ce87470eba0f241e0437d86a215f4b1a82890f920df41bd96231f273d547a78f53883a353a3e4cf871f265394b158d4e8f8f1c7c266934706a215f4abc822509d61f2428282531ea6553c36c86dd249e4acc282858306a215f4b1a8289044a1f1c90783b924023e2e2a187ce9ea7160c7d494e528991f2638f8583268e0d442be9635044a13ac7a986d9249e094c1a8828900ce08943e487c7ac4e1f1a3e4c3030a0e16cc2c1858520de0e743e485fe9ea748ecaa780431f151c7e266934706a215f4abc8067044a13ac2b1871f0a421404281906f0ce6161c3d68749073a52041a8857d2c6a0a247a9803b24761b8439b96272c72583ea72834e9ea73d4cb138f908e3f4d1c033960f06de1c7a624cc490db158de00e807c8e3f158c83786730a4a161c1cf871f0f65583e266934706a215f4abc9635051208942758fa7007648ec36c924f2c1e4834877962786fa0dec110560f8a4a41baab2d1f5071e48227d3d5651f4e583c7c65347ac6e13ac11282550a061c1c91d86e10e6e1b64927906f0a0253941a7934704a21f1cb13963b2c821274b0f53478a0253941a7906f0ce6140c29083510afa58d42b180d304a20c0cb1e963b2c8258fc3e5874d268d5906919862d1df958fe2de85feac7739c4b1d8e66ac7b01bcadd563b8b7a1ec2b1bc25520de13ac11285030e0e48ec37087370db2)) (q (ReplayFast.packedGroup 6 0x218e033927682db0c4c0f8867b162e054443887cb0d8a4dc40b6421d8cf23ea42b985770af615f4059865f03f2478c3c387490f8a0874431887113bd218e29989d12cba59844ea89df00ce27642929300843b07e48f187870f8a1dd49e5872301b619e42bb857b0afa02cc431821d28fa21a4adb815126e6019c4388b2f2ae656849b18a5b1682126459c83ff8cb2197c1ff85d10b6155ce06d82c52c9e565a438c52527010876059857d0af615dc2b985331f52197cb2e966100ce087493a9572843b07e48f187870f8a19e432c86510ac6149410e83132c7249dc2fd85b30c5e18dc5a1486983f2478c3c387c50cb219442b1947d1636399c292821d0bf616cc317965890c721a4ae184e9241a14949c0836d06d221c466e8862acc359740b095790602593466e565f8d3e02c2b2ec31704b1596e0258148acb318dc58e565785820beab22c2af2c8959561ff965388be116c0af838aaca30db41b4845aa8fb0c4ca3e564fa61a5424aad564d841a0db42d784e8a79350949e495ae902b204c40a84e8ab87221c44484e890d3219c43484e890d721ac43684e8aaab0b0417e532f8e9a4cba7d4c573016656947d4857313ba1c8c44292e507ce15cc557830f00e6197c5a5867d26e6052c0a8815316322cfcb2684630b4655527d4c5732b4a0f9c15595c30ae62ab47d48ab0ac9b15dc2bd857d0cbe0e2cacb830100360b1c13c4fa983e2478c3c387c50cb219442b1958d06263ea4b1c85fb0c5e5932226c5e502ae196432f87750e1e1132b26c5b30c6e2aca9dcc1532772505c20d9322ac9717843b987c30bf9592627c923aac8f33741b683ff25c957a61ff846ea79715cc9e5558d8a4a5632391c20b2b2d17fe2ff95e88c83056c23045ff847e17fa226c44d0e460fbc15985b08bff089c87645fb8bfe19042fd56458fe21fbc2745545aa8a091ca16562bac562ab2b0dd61b12a9580eb018950a4033bfc900839523b5590e04d8276ac830744231563d81aa4dee0ab937aac77054c9b556398626571a9bdc3790bca4deaaf7c46d2bde11bab15c29f161558a60a896289d5308fc1138ea8ac5319bc9b9562786865622b12c10f24fd588eabc8254ac2b10942314cef8686295a059ccef07d202caaf7c3fd19b957061258231047a4102677c0b307ca33bc4a88cef11fa02cc2b985712b8214c4677867d03f2158c4a4894301aa03744aa84b908de0c4c3c38785000a1f143ae8317079a57bc4a2560b8626571c19f83431606292c0c1833705660af491e8b0099df588c05985730cb21944b0a8cef2c15588e05985732c370a8c5875615816657042b9960303ee58142b895df0f0e1e3c36087750e560a8c582831325a64834a00833f16122c0458195b1862e56c2b07c06f2531582e1518b10ac0b0a8c4e7560385462c2a346c68d016152bea5785f8abdf50941c995aeabbf19d425c55d98046007407455c1816615cca5bd4b72b820a7c4a155c1925652de15494b6ab7f0af449855b1857a1d42acec1610601564eae0936eab1f2c64a128b50aaf72d341868b16aaef4dc4a12557583e607bc49d5573969a2d0433c957aaadb1494ace55618b0e566c2ff5557857a0b7aaaac30f03e22d2c33e95c7169612e43c387c50cb219445a8852b0bfe18e4ac9552b8d5a03d2a92c1c709094dee9bd83ccaa430c4c1838ba4837b054c0de529982a6483494c816ca9030f9c5a5547bac2a2d4aa26c31705c14e0618495aea68f0544186869d2b5d4c1e8079017071e40a295cc31704a549d61818252a41b054c906523d82a254f2907c2b32a79087629281f9043948361bc92078bc2113a8f1c679097143be0a881688347079c0d181689f53149410e4f8785660b7a7a7c1bf0799399eadb8b168e97481c91e45b586a216d2383d6252b720a7c58646fd939e0a944ee45d980860dc21cdd26902c5097e33386650cbe0c0419681e2843f178c18685fc843b19e4ac784b883ff176428341bd8cfa4dca06ec5d92c0502ce06e947b0166019c4ee81bd16a219dc0f8824f060607fc58c85e302a24dac0b686c52aa61f2c5a995770bf255b42838373166d07fea3d8317037b03745a880dd043e51ec075822504be13ac0ff821f01ba02cc03389dd043a06f45a5421d8cee0c4c32f9373284a052c17f8b1881bb02cca3d80dd043e097c1f384cd0cbe0e6c2be95790cf60a94181821d13be276c29281f92a26178c18b89d0843b19ec127830300ce07c410e8b4d0a4a0c5c58b86d38bc6054493a469da4e205b210ec1f10cf60c0c11284eb275a0e5c25c803f029605440a7878724761d2436c924f043a1a74292831716351a761cf90ed06de11bc23694290a0d0e6e15280672bae57345859425062e2c021cbc67926e50376a3d8253016603741f3821e837b133c26683e30afd0376280852100ce196432885630cbe19ec06e8b4d13b607c418981bd2b1205b436186c50c6e1ea43e58b4f0b0e18bc2ff41bd8296054417f8b1681bb19ec29080670cbe03740de89df26e6052c0a882ff163506f60fc867b0cb219442b1865f2a2612e445b87870f121f143d486370bfe161c31795b081bb1484033834d01ba06f44ef40dd8a42197c18995d70afa5762059d20f016651ec5a883971696095429081f901b90e5e059821f01d651ec112825f099e13ac26683e30afe07fe14482b10dfa) (q (ReplayFast.packedGroup 6 0x4fde0ce961ea7d747448de83951dd14f262a5827aa773554c2ba8254a6e714042ba53238a0615d2990c1fb017e0422987c51b070d440e0f581f113660a944d350cd8b9e4ab2164d49505911906b288640858f197c23182c706da4c427a7c043283521de237846d0cbe0b1c43b8463084a141c9884d3784160a022bfc6670cb21994328953f0aea133c2bf4b1f8ce230422e9c5d329c92c2e866828b22051d7e2f08379079a1d7c3ae87750f0a53acade4b09812a024c0f14b07809a0332442c0610715113e2f083791e9e113a43ec54b04ed21ee15e92f903a20bf243bd42908d921ae01181488e1b0c3438648698626181242fc14b060120ceacd85fa8e1b19ac0f3812d0b7a0652163c2c708c5112e105820d27ed0e661bc815326ce1d7c36087490eea059c1cc841908951c2e1bc84b927d64d9a37dc01f071516c62b095ae8a83100c2d842f196020a8c4a240b3847a3a9a047c0b307ca0bc404785408c0b054c2f081f10cee0d0c969936b0e4a1dd43e294ba8b772c1c151894a8a8315042b6c3e712a50b6e0f886770cb219449b18194843754a4231419582a2178ca5740b385e2065405983e913b902ce0ca82f101660fa45a840b3832a0bc405983e9169502ce0ca80b307d20bc40478881110a1c1c0609441030205fc922957e8167086c05982db1106196432893b90ade15b44358499106620c498842db85e2296424c8883166d086e178808f0166158c32f82db169621e443e962b169e15c433b831303e24c4459584ad04361c3458f833f06ae1c84a2785e30bc22c5c59e831702c2555210dc4ad0b2607c41898677169e2c2c43b887b0ac6295c1a183570e4a1ca4390870f0f8a4c8458b81510bc6508ca9e8d37289e1e4410d81730c0a1c2c2dd85f885b70b6c0ca82f1011e217c0fd81450df60fa443446fb83061bea434cb5316420cfcb1c485f832a0bc41f4947a8e1b060c43442db85e20b6c1f4819487ff062c13b42db96a6125c59b42c7abd211820cac2f1011e02cca5b96032c36101c1ff82db12a60c4c0ca894503e6577c9878b08832b250c2b8894901aa0c4c3f787f126221964328865f2b6e065448b82c7277256520cac313032a052caaa42db811e586c20383ff2c060b6ca3e937285b7023c20383130cbe21fc04784072c0607cc17885412bbe1e1c387867501661964151885f2c162c4498895550582173c0a582db02564c8a203d60511f90ffe181808f2c0652dc17880b30e1a254c3f887ef26220c5c4a293c9129605440f995df080e1e1c4a6870f241e0ffa0cac67503e6129caef95b726461e140ca8694a7931964328849712ae4ee62e786348e1b023cb0183030e1a4dce15181f32bbe1e1c360940116011c360478317296d0b1e2b686590306500c19b820b04ee0b1c3864b098cea4f22434c56d0cb20cdc19c820d058a09dc386c02726210bc604782f12bad1bee32c940310d206a22e6c5cd0c690bc604795cd05e251f422686fb0bc619cc04786590ca207cc584870d2bbe1e1c3e285f926c716cc31c4b0983e6023c32c95df0f0e1c3c152960a889b0a9458042f196120bc4226502983063ea615e833685e3051417880c103612c2617883e7011e560422690e9011e126c38688838bae539243fc20d05f521a62a58c088e274c3c2fd444d889a023c1788869011e1c4c19095cd0ce607cc25c87870f8a0c4c9dc486987ce43a2389c2a5161114d628a85348e1b0a9458846fba1d20f9c17845758a2a14ca226c65f2b5a023c18b95b886430a9458342f1811e0d420b6c5790ae9023e05982891f5208940b6808f01d60ac437d924f0ae652042b989dd0ae62d4433a8881110a4b940f982f1167e4d8c58c830d06410bc60f9857316a219d42be85770af60a2432f844d1632054418685e326e60bc4389444d8a665982203c1f908990bc62039512811f15cc0b680b31f52023c17889dc889b19f41848321897211343c342f18ae62d442b982f11696254c2be8b2d11022214972831306422cfc1bec1ef2c1d0c862be857b0cbe1194b2a42f18ae6254c0f78881110a4b9432f8b510cea577c3c382f1167e21a458c830d08990bc62be8573165a254c069856303de2d44aef87850eba0f341bb88812c8e40a2047c57302da254c0478b3685df29641a18b52822319ac2de85f8811f15cc0b689dd0ae605b45a881ef0afa15cc0b68b2d01a612b40598881110a4b94441887f1f52089414485630cbe01bc1be936316320c342f1815128021af4361870d0eba1a5435682f105de0f341e5808f01ea4fe402c81110dda1bac007871d015219dcac4879106420d129b1c5731102221497293218cbe21a21bec66b0b7a21a458c830d0bc60df4a005301a642059a814c06f2b1d405e807901707223a023e1c3071639189e815858320510c7e938941c82db05b41f395bb20de19cc292857d2c6a12b4059857b0aee59147d485630cbe21a4a3e962126c605442f1956d2b5e1f2c3e187cd0d8a1c343c8872b280254f44a682b303e20ffc1ab95b3063e189c9808947069e245c9e5c18325f14d8eb25920ca603178c0a8831303e219ec32c8651025a507436086c50e4a1f2c1ab85f9068616cc31b834e90d30c5cb2b444d8f8a113410ec5b3282d05b67d480b3043a276c5a685250ae615ec299867b0afa15dc32f81f1062605b4b30965d167a) (ReplayFast.packedGroup 6 0x2b2ab22cec522920e448a849f5861227d231bc2d10c6d4cde2d79336a9130224a44563f807e39ea9d4c54501124ea4056563589ee4b2ab15ceed23ae0e548e05409a8124532b0ac5d50a0d574e2288466a66719ec9999340a8fb51f4ae989de94e311bcb0a846c832b0c340ca49a9935229c24acc67712b20d6aaaad55514b126a618989a8ac4f478c29292e6a9c714942c54ba18cbe146cb29930e93fb538c5d0831313f9588e237962094df575c5375621a2d645441c79148ac1f3d9c8b5905f21f613cca38560b8cf60d6ab02cf690be63db2aebc3132bad4e769ce92a8ab6744b48b585f322dd561e08d8148a65b19e4996557783f219f425c92bd26751b2e365933eaaab0cf4590552b862e0bfaa75c3172b590ffe19a83ff25f1505e0fc81f103d626c2a01d403067e0d0c53b540397720cf454c536b84ce500a881c267058a0cd2538ca71060e26d2664c1f103d626d25dfc26704fd2e86a718ba096ef030c1434a6fab6620b24ccc999067e0d0c53d4999953e0cf45df498f8c5a561a4c3ca35060e2ea24b7c2af12dd256666485fa924f0164111491b80de05aa34ec1530d3a505a447d24105fd21de0a281b0864f01bc29285e102a60c9a401c4ab0bc2469a3f9c1c9097d0b1e1638287011d1f1e2f1830d29d614840a8830d26e2562216dd10312b10b1e04780cb0f8e0b1c16d87f3011e0f94b0780c9017615c42b7865f0546223c4f6889116d20c4c1be8b7702b6588c43b8640858f585c16d83e5058d181619f834312350b1e04782db0ae215bc3e387f32aaa26644868923100620144cd8313093a261c05d80c901ba588c163860485b7023c065961705b52476157892685b7555491b87f3123a0b6a4b7c2a3170d247605395f504a60c0c18b891c924f0a8c5b9491da20605440f7898f00de500429286c30d5a03d40688a632c4e2e1a16dd555246e1fcc16d8252916f2624152895e85b757d418b895902a20c0c9dc867704aa019c45b852505b522de9b589248f8f1fcc3e38571116e25bc0fb89270cea029c25c87890d5a2474033825a923b07dc07a891d01a6034418989e692df029c49387c70ae222dc18181f70cea12e43c486ad123a019cb02491d83ee03d4a9580d301a2279a480c1f9097122de537808f01960c0c18b960503f2249c33a84b90f0a12dcaaa82010f8e15c42b784a70fe6199c332865f2a7a55e4010801f00ba49b443b95f302e2118445b962b123a035434a896f02a6055c480496f921255dc4b756058fe60952a95c6750972502c3c481bf2a551f1e3e38a6f8fe6094a3e3c08f01960c5cb0295550fe6249c53783032bea1f1c881c2af2205581618b95550fe6249c53783032bea25643e3c5e302a207cca7285b304aa019c3e34a6fabea581418b84b72aee0abc5375605862e57d4abb8958924f5554b0589272aaa48dc2b880a727c607cc03780f50d5a1e24a1c4927aaaa48dc047880d101657cc0658926abe7196486695532621249e493849b1341544e33a85e12a2552ee1528918a66f049c205475f8cea1d7a4b6c88508c50b6e0f8831305b60a944b8962112491fce2c687f29107178c18494ea8fe7023c44185212aaa197c3f992372bea25b4a5d8313131f0abc151867724e62d6a4b6c08f0a2a14cc9b995550fe64cdc44185210cbe52ec91b95f5011e554c1898005131e119418993b901960b6c4b682a5068624924c7d2372bea0c4c33b9605131e1f2c0a986c5283a04ac170458580b2161299bc58d2aaa220c32f9337011e1fcca5d553d808a01f2a5dc87f017603249b4533791065554b1a846f297648dcafa953d2aaa57ccafa9237014e58cc99b54bb88da1454298857104a24a3c022957900fa008400f82c6a66f14542909555011e48dcaf993370a6525664ac8970a66f196432880cb266e52eab1ac8830a2a55542c696349a5f58fc1898d2eac7f24441838972ac6b48dcafa8533000a54f6a9e9520930707dcaff48838b1a220a4b6c67703e255cca7587250bc61f144b6963f12e9247648e8343130558ae48c834312d552eeb1594baa2070a8c5ad4959854a2562441c08f0196148412791032aaa0c0c18b95f50546220ab19c67500de4dd40df9632ac574ee4152849b12494ee64b582a5133d4b3e14592ce9107555491b93b9055e2d6c5318b870cee01bc0a8936a85b724644ac94bb05b6220c096895ea207555491b8303062e4ee4a5d82a512e224944cf91032c4152ee4b3891912b225aca5d96218bc60d0ca755607ac42263e4c78960abe7581caf9562185465882b03c2af2c0d58861578b78abe757cc4cb498f854a263ab05d60b1221583e1518b82ac170a8c4f8560785462e0291bd607246e0a8c5c25607a46e2672afad5f5055e0a9447f56058bfa56bc2f0896eabeb243c15189eeabe70a944b2498d823a10e2302c99b131a1814491459b8b2e166a2e6c6590ca217329b5c34326d526a618489a8abaf0c2440b55b980765922ad9c307114d0b1e0ad82c684db0af413655ab830656ac19b55a18316581aaaac08f2aaa0a1aacac46f00094dfe9bf839cab1f010c01f900e912b23c41528894aae719dc1ab4bad867a2eb2ab0c5250ce65582aaac0c3011d29be5d38a6f09362e7aa9ec2a513c553ae33b95f2a9770a940f881eb134d52be18489fea8f719dcafa5429821a1a1aa11c5130019))))) (q (q (q (ReplayFast.packedGroup 6 0x1b74959834b068e527c6f3871f8a86530231bcd770c6e36d4a6394c307d21c7aa61c637298636d238fcd770c6e36d41a482a50e3e2c6231bc6371b3f51fc1a38d59a5d20f0231bcd771ab25d746e8834b068e2c0c32e8655067e0c7458886371b3d5d7e1e795a8aebb30a41458d58aeb740ac8fa841924415d660f881f5121958f62b5963cad775aec793819f1ebd5d5e25984b52e9d314627e8c512cc1199633286530b21480e90584172405106e087841b0de316541fc42638de2098a624cc4924755d56b7b92bd2df55d4e0c2975183fa06b2ba7c519070d5d062d1842b0bb506360c69740ae9b374cba5c41f196927ee189830913f554de2d085a32a6d5d260c7861d066d5d1e28c8d3aae8b135427385daae8714042ed5741831200b2b29d73d2ca65cfc27456538806179cb29573f87661202939c30d24e54d960c793648ac3087c2b0923cae7b185430c84e8ae7713f420986312cc15ce637195b8978712b425484a717a611945e1486b802621aab9bc5170bce13a2b9ac04f085a4932b99c047272d5c9e026924c9a8331fcb938c75183213646a057318eb61b8cb97c7631b2135066a08c84ae5b5c74b89d7132e495cae3718c1aae5300740a45719895a12a4b8c572798fe313c63a93b119095c9625484a72e3d5c8e25484ab0b2a0fcaa8bc4a90956165420997232a2e0fcab91c4a9094e18b4209849eae43025c016571f8c5a127ab8ec4ad0952150c1d3571b84865532b88d711192d5c6604583a8ae2f06742505715895212ac08783f4ae2749843bc57118ec6365a0bcc11d00590236931808d04ca05e434342b98b3a0ae2b54c4111a9d32be2a183ac894b13fc65742b584520b9410782b50db213242524f8f9f123e3c1c78fa08bff17fcb54570f8ae649bcb83d70705315c3626b84cf0a7116ae1bc8bd88b4f16ac2d38668ae17179c33485ab08c55c262099094ae0f037c13c57058a32221493757038b42167c334534f855207d49a74dc58276050498c4dc39b8a370c0f157018cf65b028bbc67b0e5a45dca2356ff86b606fc39286c127e54cf60fa933cadfb17842fe527b9c0249ec1d5533da67a03eab7dc2af2c155be60a985e10cee0d6c39286c10eea1f14a0e9435083617e2903c153240d4fce0f793f2a6574cacb0556f78cf250dab75c6470b155abe18992a8815f15749d380aea2d7050406381b095833b148b5839522912476b758ac1054624f245bc91d116d4326b5790c9048608dc81a56f58a3a19a2b79d53f0a655bc6128853aaddf0e448a756eda26218b489956eb855e0a94496530f853a15f498756e9a0b20e4c74453df8b5a4f7ab73c93f055e2bea86ac22704764352419c5251066538ab72c36b06ce0f02acdc1f506b1512629285692b365122913c1f50cf6489ab6fc1f5244f4d841ac521ba43611cc91354e38ce6538a3d6c5670ce614942c587ad0f661dd4b6f56e3a67a03e2097c03f247649f409756e18eee5b7e3a6844eadbb168c20256db89b214cab6cc5190a655b5e4a596d5855e2cdab32d66522911bee26e86faada7136444256d1883e451ab57d12f2d5e414aacdd59b0b155b3e6bb8d7d9afa363297ec2ab25f95b3632c864d0b215b2e2eb863cac4f19ccb1356c9819606c2b63d4a704fd5b160538282ad8719dcb60c1f927395afe2978531258504e627f8419021e51a2099c139000604cab5ec23d2b7151e62a1947894770cfc51d56bb833a06847ec4c0f867e2a7254acc03181e125454a56b995f212545214e2f89fa38bab39c4ff2ce5433630690cca47b0c3491e53678ad64d9ab5bc61126a556b62f795ac88eb12a423a43c7895a0f1a285c4ad0a155ace89796b32249580602f9600ad6b0104a0d50c9a19208a483056b3871e449ab58c46308d95abe11690c0a60307cc98052e582060a1a86dd0db211a08b48eb5103a2064b92b56c05f28255aae02f9528ad53417c8b5822d218d5a9e1f39680ad4b51742e543d78a360f5cabc56a38cb2197c23196a183a21212b4fc3712d3b127c3bd8732ad37028423d8190ad33067409b800b01555a4eb49913cad2f5a5c7f4841d1fb55a5e210841f229d5a5614f82ab16e55a4e82a822d21855a4624c849315dd5a3e1888a2ca4f344b48d6824b1db13aa67549278a52b4a548d6568d857a0cd2b45c2d106015a264dc831315613c6678c8ea7045a3a5a551caa3155a26e4a128ab0ad0f3b241229062ad0b44bc89283951d715a0e20e8370a97b07c4a5e56818bae11bab3fc41d08223c5aafecf3d033a3ebaae0c20b04fd3aa6ae08ea92bf959f655d82a515c559ee27d90bcacf300dca0d503d80aa015c81e4e9f84823a7aac3c2e12b0e0b62b3bc4fd22e959d62799230ace713dc27890baace313cc27c84ff23f159be8ba84231fcd59b62148dba937b26f427e84ff229d59aeb358e7b1cfe105c742566bacd6108c20c8f16acd73bf420d8ef4acd30bfc3dd5665a2de108c7f15279a4f23b1cb328e88a4f359a493c9034acd3091411590c8accf3b1c1218e88accb09141168e9eacc71e64b30c5950b91595eb2b96599dd63a341168ea2acaf595c84582392071595e115824521b1595676290c70456417ab28c18f25f1593e66e846cac97452c6a79060a2a70c0418c4ebfa2a63b1c75f838f1d79454e8a98393072a450ab23d5530b9e4c42565ca43067a) (ReplayFast.packedGroup 6 0x10c27f836d21ce0e4478895f91db208ec91d86e10e6e2ed41698c3d1e392ed602184ff2bf2439c1c88ed9047648ec370873706da3c441b38e81176a0dc2873c36906ce2c8cafc83691e06439c118836b23fe0d9c3a597afaa6216042ef9208af5b0af417d82f90cae5da2bd5c03700863a5aafcc36706d25912059d5f9044e02cabd4c5690ace231c44bd78d112d4c5e24088e8924f144c49350c9a62e47dc81684192445237e4548cdd11bd092612490c8af4f030c13e579790825e5c42457a590464d9440c57a386d20db40a881532f432284bcfccdd11b1477e1b3836906da477c2089204af3b23d446488f7105e0c9c46f579b86ce0db40a2843a917323d445c88c911d223dc41788a90ace19cc0bd84ad01a6182c0f795eaaf2f5e5c4775799906a337441f5797891e23a2420c841092a126c4704841908612344205795af2a127424d88ceaf2b20f424b8842af27051422051cfa39e10448df579188e63c4abc7c36b06da495abc6c57d06d20dac07383d8af1707440e481acaf13032c1e05787882a104473d578586ce0db473f841f1de95e0e0c293dc90db21b441e578186d20dac2b1856707b222eabbfd77f10395dee1b4836b01a2034cbbd577f86d20db40a881532ef918fe073863e90db5b94065886caefb227466e88caaef722ec31f888ca6fb1784189943526fa17e2ab0c52503e20c4c2fd95610f9a18cc39592d2a6870cfc3049342aef30aa448b577780be54a69ed952905395dd633484792ed55dc683d976f9a9e464a109c21301055dae2d3840a84275c8402f8213050d5c861f48706a71f4e3c9b3537f8cf214949bf4e498a564dfa721c0a1076d092672182491c9159ce2b896aa8e0f59cc38356e782a20c34a0c56df89362452426c7ed05462132b39d5a52ce3023c6c455538556554aaefcacf067e2bfaaedc2a9133d55b6ab689c8981f5dac7de4bbd955a28dc24d8ab294f3303c53c83431779303e19e8c0eab3b24941518a62aadb0aa4487555391f60abc4e455118b46102aa6bd6712ce6426c2769098933b5b9c15582a9133941be8378b50a91b26241548ae2a7af40ac211922ea783082c02f8369008a5c829d9d2b30ab94e8e14f82a912bd4356155829f0552259a2d2c5a505ad39267219037046641ea721c23f21a938c62b982c69c370c244974dd7850e025c13f4d1d863a34741324da9a4fa512a6c4c0db0539357e0fb95de9a1b19fc98e4ccf811e1642641d5db00e201bc4dc4c4d8bde567260bc681097d2ee626c8b8b89a214ca5b2c3cf071529ee35c813287f31d9c1fc4a77a4aa32ba533c30d2ad9297e18393b28f070aac15789408e3f0a2caa142b59852076c0ef81cd03aa0ad46d4948d1c62375c38f8ccf059e0b4c6868dc31c9208a4b9d84fd29ae1efa38fcd0d056a36a4a468e31082a375c0cf810f1852076c0ef81cd03aa00fc09b86b70d721b7c3de973b1c920b446e1822928950ad6686871f056a1e0c01d8c828e3f073432a84bf1bae1c7c6af831d056630a41a381d506920d2c66782df05ae06b40cf85b30606299c53b8a5f05d607e433e828b06b6313453d47839bae1c7c6af831d182e30a40ed865d03be19540e681d50f060b5431d8dc301962e2a3c1c2b5006a04ac0e68655097e375c38f8d5f063a0acc614865d068e0d2c72482d90c7218c41818b651772282c145867d27810ad60e68655097e375c38f8d5f063a30a40ed865d068e077c0ea82b51b860b5472486390b2e1e0c27e86310dbe2ee43cc871d0b9212641a2471f9bae30a41a3834b293e386c7218d8909f2089c10886dd25661c7a60bcdd7068e0d2c60b8d5f293e51fc7218e1b190600eca644c179bae30a41a3834b063a305c5815313883a552a5c5c2e517150f2e1e58a31055e43364888b7713bd332625993a28797277c1e589cb26260aa44884a0989b2134429c43cb999220b441583cb0cfe4c74297827f04d643345044cc9946a3324516977113be4e2e0658286a6d70ff4a1e51038b520b32664c3e712220abc1f28a3094134e2c27443cb8ae628c41e58a2d07ce24441579617146a28244da93910ae628c4664867b0afa4d8450b4a098afa285c2b98a31079628b4b0b8a3513be19ec32c936b14120cfc1f38911055e5b7a2c4d55322050f2e2b98a310afa285c32c8563096e19e4bb79617146a126c9eb89b5030a4d4ca2083a11222034c1e5875d0f5616243199510aee7029c143576faede585c51a576faede5dc624d89b4aedf023c2b98a31055e2444bb6c0bf050d544651685731462544499d87290f16478a0bcc41102f1444e8799113063a448a0dbd521146105e627f954a81fb011c0bc40f781ee06dc07e56eb8ce61c9439387c50f5217f6b7585fc8d9305443644c239852308c1188ceaaed7108485c576983a20cda9a0c0d326bd0b062f482c106011c5e19e934102ea1c5abb3c22904563ae274fce9f21815d96153856925cf19e497396f6a78305ac0f893c08573044c15c576389e60842b7cc1f12df15d862b3937a87370e6c0f1575d89ba1354299567b89e259eaa79c30f1461480e90191dca98f135ca61c4cf0a655306105829a9bf70afc17c431f8cee054c18f96fc99f34ed40d446378c6e33e413f4de781e202b26e8c4f9294256e26dad5b9007635dea7986e099f335dc6148cf9044e37446fd84f90422)) (q (ReplayFast.packedGroup 6 0x641f3880d00fa01bc1f3880d03de034c0a8978f11ce12a401388d3274a22d40bd850b0d2a11cc35e93772f09009eb658026904b585c6c4430b8a560c2c4c1481f9c62164240bc673289120261c78fda89c30da41b685e11111136e27284d309c2136c1b4836d0bc2178c40f8cdd102d20160fb928290070af416b470b8ad61c2a156c2ad25611ffe2928792804f20d43ff88ed004e210c40188eb028a23bc335836706da5e6c22085b311da202441297a306d20db41f4880508da07bc0378cdd0eca0c3445048038b02200a404c36906da17842f197a0900720d43ff802710860514475917b11de23b4335836706d20db4292979b2f06110423688e10b66337425486070f26178c45047ff87ce009c010801900fa2ed423288930ffe20443f5883f11b20f6c41d47ff8042006403e8bb508ca200c1f2880906ce0db4bc1814514de11043ff889703de0f6c3fc489787b6206a449c021003201f45da84651006009c1f2880906ce0db44168845101a05140f787ff08812026336866b11e51ffebc18a6f06d20dacba881d30ffe158c1ec88c510361fe445e88c70a4a01bc18992768fff5e0c457925314de16cc46d88970ffe1e4c44985251011224e06888932f1a231440d88bd055e52f2449c5251125225e40688c701a2225a46dd783115e5d440b892531e0206c405387ff105a2374406815300de1a5435480f48fff008400c807d2a62139426984e109b60dac2f0881f0ffe236c9008f0aa4a712ac25488d6915f18043048607115e40a444d880111c6239c44f92058a4a49ca780d78314de07f40d68171234e0f6c40d8153117929be010801900fa54c4193c36906da29bc9008379064e3c04929806f10124814406525386d20db44168829240b149423992049e030da41b684731e010c9e40088e310460c9c473520189ca134c27084db06da207c46e87ff11b6235c03785252f2129be27284d309c2136c1b58a6f06f2207c46e87ff11b63c2e03785251e1529be1b3836906d6480246cc06f03de0c4c94c489187ca23d2013c835004e23bc401c3e7101e0f941ed802b08ca5e72013c835004e20944769253100a236444883df118603542b5880291b3494c402866b06d20dac1b6978d118629bc256872107d223ac8bd849511c24d9424088b127ba195ca2781d108c6178446c5253af460d0c189806f2b1129be1899610900719ac0f397a306d20dac1b68a6f11c24f74240817103a2195c300846310062362537c66b03ce5e8c1b4836d0952181c0bb81c52bd61e5445085e12f3d009e015836706d6009c1e080a708ca030c1f283db068629bc92992df10d220a49a087e8a5bf20349a088f2a4a71ffc9a088da94df206c45e8869118d009e0c9802700325b941f380cc91370dac1b697a490830da41b6889b19ba22f241ad253093621041b3836d106a5e4c408483590820d9c1b688352f26211241ac8350d821e1caf2483590820d9c1b4836d106a33741899793096e20fc0a9941900ce11b45da483594de07cc1b3836d088204ac0a2816902a220d2929c82f11be23dc0f98841096e0d9c1b4836d0872110409595e50f0e1b040b4830d2c9e22a246fc36906da054c0a888de908316cc420882f11ee57943c387c5062619d41b4836d0bf252d4444c5e311bd21062d9866f1082222424d881110ea0c4c2fc87cb0f162402444c49b108921d61b4836d0bc2178cbcc4841908221d409596c890eb04ac27284d309c2136c40a88890362029c06087f1062658ca420c841028a21d2921c8d719ba227a43ad7832d92123443a4841805610d433784b706d20dac1b6924320064004802849b108220449ee848103e605c40e881d30cae180432c846307b220fc1e3883aa48712dcbcb836b06da4d9419f834310710aee2ce82ba915f182430388aea43f0de49b3520391c24d9445851ff8cf60a942c5517b8ace15a4461978d1121439e0eb8668a047010c27f8cb32a313c0e781823b045e40fa781d05f0452431a1e4c4ff07911c0e172870305711c1678190968e071c0c92989268577044c18e82bb0e0a4b7a7cdd6630f453c0e850838f21693b361b3836906da480c1c7921f082e48b21fdc4ab09520fea75ac2030076022c9c94ea780fa2ed2015c01900422ed4015807c869b13fc658402b976a0d9c1b5836d01d600ac84b90a9215e4c0c0818f47007a022c056869f0d4e498439c8ea72a9500ae5da802106ce00641b5836d0102089401591e523da11cc1a68eb5087210ec169917b04c21dc4371821109f247d275ac36b06da2334bc793dd2f06120446a81c70c9a12fcbca434d86da0d9c8f68413082a47dc80782d5248646f41a6914880572ed400c802101020894075802b06da13fc021923b0dc21cdc1b8840f0822107c81181490326040cb0f8f9a9d4f130ca6c4e81806a3ad25dace81044a0d9c5da8ef706d6479426984db1d4e14cc2c09097006a47d42a18eb589f2528491d4ea786ce0da43a54e8186ce0da426984db0a721d2a61ed089047a3ba25dac36906ce1d2cafc836b16462ed41c8823d2f5e47fa5dac36706d22c8c27f97ab176a3b341b68f11022616741b58f0906d23c0c10195f909c20d740598ea72476016436c8687249e1c04048808b27f20aec75a8e6d05120c6ca534bb586ce0da459190e707220db41b38bb505a20b3cb358d4e976b) (q (ReplayFast.packedGroup 6 0x565c3fc802b005220041f6480d862e0be2175c32505d20bac8d3480184161f7a3ffc5dd06011fee069933c8e470cfc43245ad83e20c3c27043a383ea19ec1d1457d90620cf4432444b989a11aa10dc33f2b3500ae073857d298100a63fc820b0e4616b49ed87df052e197c225802b0ffe007c32c935303b2033c328856309ce00a499387fb0816086c40080cb247d1ffe1058297077648fa015c7f90b5a197c225820b052e072c0e980cf0cb219443ef93db0e46139c014801f09aa009427180170ffe20341db8485097e4bd422883bb077234dc2ba808f005520363fc87230b5a4f6c10587df052e033c0e5865f08961ffc26a8017249a0f043fc820b0e46009400b827f0199086e32f821a90032184433937b10dd1ffe32884bf0ff7158c00f84d5002e11942ba807d1d52095442a885326f6213a3fcd5c110b91fde06592e0817f02fc69b47f184164e623f5c20b2f4d0cee0c7833a8fd3083410583348fc315dc14d47978cee4cf23c9c1fd0355162600c8588879b0de43ae8773079a191cade4021804250e22fcc5e302a21b0438787c502d248f42fc812b28651cb619b83330a9e302235ec56709c11ace11c8245207d1896a5881032516017402d87da8c0f012403f45b78926127424c8c0686770834105861d0675142e86a891c89cb523415782ab1269138633d94ec89b7554cab644d389a63b841c991be89a70e441c78eea87474d84b7d436d83e24caca0e436b8726462a1b4c07d04b10d9e33e96c0864f3b4c1c78eda82230e441ca919c805701f475f4027aece3a7a010d24b0e590066015836702220c9c013802100320f9c1f2953100fa4e9445688b30fee206403784da86cf134c1b388ef064e0da41b683a307ca337441783e711ea22a42df880e86cf16dc088849d09ca13841b583e50a160d9c088832706d20db447183a30ace337444d8a67113d138624885b686d716dc269811106d60db4458936509c1142e26985b702220dac1b68491240616dc2488625093a0c9c2de866b06ce12b408883e509ca1af447185670ffd13961b5836d26ca5e0c41c44d3896e00aa1b3c5b7064e181c1b385bd11921e4c47743678d66181c2db84e509a6009c2ed836707ba142ca988ecd23ed1e4ebc6832711320f7c1ee880f11ea1494bb246b38c0e16dc46484971185181e2db84e509a6009c2ed8111064e0dac1b683e507b62314a9888c9115614942de9365243622fa2dbc111064e009c1b5836d101a22b446a93650cd6233425486070b6e22ecbc683df07ba22343fd88d1054e15a429292668b6f0c9c01388d50cd60db41b58111115a4d9446686070b6e009c1b6836b022222b49b288cd0952203419383e507ce23443fd85670a4a0abc93345b7804e0db41b58111115a4d9446688d5091a233a2c3c72f250d122630992ac86bb178c18485f882231224013836906da0e8c1f28cdd07ce0444359881c822312242c383e706d20db41d18cdd2f060c9c1ae833f2bae04440fa81f10fd1044633583570e4a12443e286bd0221161e193835d0cd6161c013883d10ea0cfc408831303e257dc08844898912161c1ae8843004e125c41e448986ba009cbc18489119e138624888e08913161c013886d092e0d762c3835d004e0da41b688d51092122466e83a311de122cbc188e887470f9c1d14489864e0d742c38849091222a43c988ef2f0623a4270831b07ca0f9c45c880e89c312a4270978d07c2226447a85b70ce61e5c363882f07c6237c18693f3101d1e4e1ae802711aa1e4c24588e88f270d742c39783109116de2b5856911920f8447a448986d60db4300860b091223a22c3c35d0b0e16dc4778027093223522dbc32706ba161c3c985b70ce622423c9c36b06da180430593168b6f0d742c385b707b623222dbc35d0b0e22441ae85870b6e0f9c40745b7895a0c9c1ae858709c2159c0ba81e901a6469c46f882e8b0f064c193802706d20dac1b686090cd65e5424a849d07ce0f94466880d0ff623449ee848107b607440e9865711765decbc08463095a1e5499788ca86bb5e3c193802700562004254860b02f61fe41f3835d07ca161c40687fb11a207a406986730ace5dfc8d34587805620041f3849306bb0d741d1c027004200642358ea686bb00ac400860b0ff20f94a98817b09521884193802100320da41b68cdd00fa0d7435985b70b0e0e8c3f546b3864e009c3fd88d1113a16fe33992048b6f008400c807d0fe2161e06981ef00de136c4528151061a1acca0044db86ce0db42928ef908223c4a1d1c36706d65e221aed53109520c9c013835d103a20a426d87e10fd219cc2b3864b01a614943b087a923be1e4c9a8858706f616fc2db83a30e351fe601583e7106a0f6c193802710761fe4a6e83e508d6206c46284450ce614949398840906b20040138835092622ea41ac3db0055208e18981f12df52036193802706d20db44064801864e20d44718673004e2334015836906da0f9c1ed88012a6222fc29291df06f2235c66e889f24e6208a41ac3e5005520b632f8462901b17842f1977c8d7b0da41b685e10bc6490a015c02708de00aa193c02b064e142e013846e864f0f9401388d3064e23dc28588e72f061274422450b864e23dc013849111a50c9e1ed88c72f1e54c447997a9004200641b4836d07ce142c03e88a719ba0c9a285c82d0042) (ReplayFast.packedGroup 6 0x12bc25885b71116122c2488a98911712c425785b71526125c546488987e212bc2588889295a2a12444c4af0962126c24a8be891031cc46e043f1839e075c25881af019622041f88887167612345994887892e122c5a443f183ae073c0d780cb110e12bc25984b1167a2d141f88b34910f22040e781d7035a32340d780cb095e375444383bb11ca18cc5a74887895e12c45a248818cb621e6329863a90eb1cc46c348739c3e11cc7194871833e3752437c443196e10e2436c4ef09e63482433d4f11b45183620585a30c1a18e23e3c1f10f8d2196337937490c30d0c19f89aa90bf07c433b86d290bb0a8c1548abe90b7094c04147018b2e13d431785450b921edc93187011a39216627d841d0c5a54043d848578d3e51d242ac1f701f1214e64a92550a8d2146394874d243d018e0319526831f063c30e8fa8909f028c2a88276909b0f6c56a484b886a11aa424c0e50059211605e957c908709bc67984e890833e9c97c460780be181a41fc0f1006a35dcb5e483d89ba1464032802c9077425c74b8037216e506c854468788ca12fc0e493fa8a3707bc03792dd29c5066628d96f481fb493ca9186870512066200cc01901f920e600c9652906f0064b9e483580325cda0c6c019031920c600c8cf8905f00649ef482b80324b12414c0192769209e00c96be903b00646e2481b8032591a40cc0192be5205600c95a0902700649db481180324da20b6c01902d909a600c826881af006406b480f80325542406c0192539202e00c93c2900f006498847d980321f62400c01925851ffe00c924882b700640ad47fd80324912016c019005913a600c84e88feb18b42ae47f18b9213243e747ef8dde157431691ea8fdb3fe41168fb08fd7075487343a3855e0e8a3f2c2af244d1e4620890228e4715a48ff430b8bc60c2a305c2272ecd15ae0fc9754894b010c252453781a64d3a10ec4e70439149e33e890089c75474611439989f64c4a1b4c4ff2cf50cee279971a864b07e4bac432383ea5bea176c1591bf50ba600c828900524c62164c0392d310a3e2b58398851b00eca444235862651ea10ec5e90591086e33b887084330c4cac4417b8b4638a205fc30d280101ee33b93808057009c81a9053046a3a22012c0bf051a01ec176802b005208343f8836906764eac254817b04321fbc06881f7051e0094053821b10ce15ac9dd86cd0d52052c37b871506024bbc94b82e910c1086e1ee80be804b00ac05f867f25820094271821b07ba0eda10cc3e9017f0a3403d82ed0052139c26a84e309ba086405f8323110221842b4821d0cf60c9443c84a726761c84a20818510e6182c3c885e32b850c961f382188647086417680c106460834176924110190c8e10c82ed017e01ec01484d509ba551c29b884a8433082c13f821885d744e42089134843301ec10c828d0052083410587ef110203442b482a703ea19ec99f90f5218635d43908323064a1a54175879102961ffc430407b85da01eca2081850182009427183df076e086a10ec2a50051086e176802b0362135400b863d277e0f0203dc28d043a01ec254817b2b8207d401480d1041a204c44386770626086c39481c502a2054c4308c4d10dd01ee03d8369805619fc17687f1258221ca19dc2ed0fe20f9443c421d841609fc3f7421b85460d6a03dd75d00520a2400f8017043a01ec4158895101623c40f7888704360da4b05407b843a5d7403d8858843b5d74106820b00560cd40148289043a142c03d88570676214203dc01f002e01ea19dc2ed0676149c3f8884a843b19dc014820d0e460a943f587e503e20c4cb0587250f8a17e43fa8c4d062e1ff410e82d88fd71c8c93a87ea86d30c0c1b447eb8052034415293710f2d1c8e33b8029100e209c06882a303ea0c4c1ad87250bf21e5c45180672cb915f6af2830d0bf21e1a03dc07b1d510cee106820b223a0c7487e42ed85da570441842edab820cec3f783e705d90ceeae08723067605dc25481e90afa08343f58861189a21bc0a988128fd70544409472385da5704015835510e515f601482a301a21a54390959b0cee221a1aac68125810cee106820b00560cd4ae0857c85db5704106820b00560cd443c857d09ce135427184dd102658e4ae1428f854600a2146c20d041600ac19a95c110c9086e39486af0052082cb62938c8057083410595c1111600ac39183430666060c418402b851a5704445802b09ce135427184dd102a0c5c4308887060619c40f8821b25a50a36ae08813111608344438313051a0b5c16c83432e8a0514418428d8052082c5859122843717e43924219805208341059101222a0a2c865402b80561fac014821b053e0cec27384d509c6137444588650e4619c48618d7520aa08a41aa87290e4208640f88814805700a410d829f067600ac44588650fde1c8c33881f52b3635d4146402b80520a7c69b802b019620da10dc33b00520a24106820b10b6212c42888010ce21fac42687ed218635d487a911501a207d410d828f06461ca439081c5289e052c17685dd0602213a29bc5372d250a363948721043300a4106820b218643d488a8219051e0a341918861289e07142ee885e9003216c19f88508677082c19d827f11151fe601e947486770cec106820b0666060c13f8873092a20c2015c01f002e4154861807b04563aea014c7f90416)))) (q (q (ReplayFast.packedGroup 6 0x12c46588e050be605144da8a27091e28b22ecc6650b5639040aa84f306ca0fc42078db91b9e010c2ec87390dc635c46a4466582aa16ac1b286650da21ef46e783bf18d61d6435b86df0f191ef62d586650da20fc4720815509e6103c121833b1a4a51a437086df021e1ae43cc8133033a225c2f985cb0c5a21d2332c3f10b560554720843329fa0784121866483c30d940f081dd039e075c6e1475986ca0fc420784b30962067401c81311112043c4408d9c82ab228c3ac85ab1c820d941f8840f184e33d467e88a51a420efc44e8c5702aa067465f8a7b0f792296a308d10914716ac7208759184e540c1c78d0091130fc420794fe90db0fc421d94f11b551d6625784b308da16ac4448e410da2228c436836507e2103c25784b10eb2289c5168d111c9a1234b528c1a914716ac72083f1197a10d411c888a911304ac451888929e2073c0ee8365006616ac72083f1081e078425784b303ae11b46d58dc3021a04d41ca86b91bea1ef4a838e4d0b2e32fa444c5ab07e21a644448df1086238ca451c067025616ac72083ef0d3232f411c88a308e622942d58e41095e12cc2368a2f07263832452c5ab07e222246f5843110e5228e1b285ab096209644e248a1a4c21d9c957487187e2103c6108133021e21c22d5d50d06ca07840ee81cf03ae16ac6e1486f87d2020a2d5c5ab11420d9433081dd05fe34443dd822511160fc42078d4f1bea514c1df886e8b57073c1b281dd2eae0fc420781e103ae38346a28d8b1b8639341178d1109fa32c46fa85ab1c8e0ee401f862d1942387a450c1e1039e0d9433081dd05fe075ca558dc29117222c688489f877e0422445c3f1086e222a44ac0c1019616d2445c3f1081e0d346fa486f87e2103c6438e3319a600ec087819d1b5204da36ac23d1d011a360f081dd039e075c445465ba9f20eda1b2c4af096611b468883652a1a35146fa84ff07e2103c36a8cb086cb10f432d8e4104060fc421884372a0e5d5c6a28cd31c66383402c803f06ca043c4378e1f1a120ef46b08c8701120674346486faeae383423986d510de093c6218d8b077e321c41f8e4690df12cc25884b515ae0de457446d5844e362a32dc43d07e232f4116865b0862541c332ce33077e0ee47238c871c3e150cadc928d29b1196e65e822d095e12cc23684f307e2103c6588df48b271234520443d8cca12cc25a8593087a5d3c70b443d8b2610f433283f10cb61b54bab8cc308663832378ccaf00161bc236ac4b3096a5d3c6f2465b8b26199425984b50cb618b4ba78e128cb7225427e83f1081e176439a879906de164c3328653193e12cc25a94f12e9e369a329c4fd2a1d164e44a843d0b56194c32d950d06c20fc443785930daa144c6a68d330086216236ac4fd04060fc4207889f0bb237fc2e487b70daa150c2a28deb1a12357244fc4fd2a01196e21e88950b560d8410183f1081e354c72b8e050a2658d42ec872f2a1a21bc2c9865a8ca712bc259846d087a22542d5836104060fc4207886f0b26194cb1a862d1aa6381428985d90e5e196e36a85430a8a35a2329ce570c62377a2d5c3f10b56336c2198e468b570fc41b082030ca6196c31a84b3096212d427c889f0866109466f8ca5199a18b42898595114216ac5fd48a1999a11cc6638d09114232a244fc6530cb618d47268361096212d43168d4519a6144ca7e8e330b2a227c2d588731a123584450c5450e35227e25984b117f60ee44394895895e12cc2368d10887b10f46908ce51a3613d4102862d112a227444f8d07145e34041b085130e35227e690889d040a346c450889e913b16542cb889d1a15228625984b50a12144c1c38d00913f0d8c44a8d2109ea1b54a4c48958a8615146838d0919d110f621e84f909fa395a21ec43d112a53c46d8810d007e0fc42078d4f2546381437086b9026e067444bc3bf193122560958698887b04ac1f884af096622541f7843c912b00fc44a8d3f1a9a53c46948597112e1f4a44cc59710b1225609583f1095e12cc44a846d0885225644a82271b2618b444c87d30992165c9a583bf190253c46334899807e225e69587be912b0fc401f923b0dbe1b743cc92b3112a18b471c84251c8d22561f8840f0b9213242cb855f10eb12cc2588daf0e6238e23cdc2110dbe1b743cc92b30b9213243cd469987e212bc259843d88da10f2332ce4110da32f41f8889510ea199444c8233112e33f462b815502561a64220889da9e233c244bc89d112e31ca44ece4107e2103c2ec87390dc61d8c5d748999c820fc4207889c8ccb32f444a88751c8221b41f8840f0cca226444ecced1af6226e1168cb0913332f47208233095e12d41f680c30182040c12a8aaa90eb0efc720886d07e2103c25984b1113233b4631822d02aa067493f810d021e21d46b648998cca390443681cf03ae08cc44c8155033a04ac0d588970cb6194c31a8d1b0b0618b454e48998cb6078432984af0966073c25a83ed0c6a324c08485830c5a540c5ff8be106f231da44bce4107e2103c0aa803b033a1d8c370927f0d4a557244ace4110da12bc25a8d991a4208fc44a8e050cca0efc64c8155033a53a4b0f4895847e0fc42078cb091271b8c1e44891925224842468922911b13c402083709117370c621816519a521e6008972887e3196c43c83f091130e5472043f187e2222c44494f69117) (ReplayFast.packedGroup 6 0xfc1df8f7d236a022c079d2932b7103b60249455114e089412780ed032e0efc1dc84cb1fe63ec40798f28899710cc21b91b0832f03b4453824f044a5154ad483b9032e103c1df855f206e41cc7d8907d040a144c21684cb20ed157e2e38f290abe3fea2e3c40f086610b48d782030abe3d347b886291ee9157e2a195b90dba4acc3e741979fe610cc8d04115a4c21b8c6578001247503b6367811528aa03b421b8433114e08940cb922f086e10cc2af83c780760f1a2afc3bf1f490f1e27c854302aa1b74959855f0dc21a9436c9261011632bc24a80b0832f1b3c08a945501da10b421988a7044a103cad484fd0fe2234401d923b0dba4acc7c5808b007613f491d86e10d4a02b405881e9032e488427e923b0dbe1e6436c876724c2165462884730b8e19ac31183f3078e0ea2468c4fd042223441df8fa291a31b7495988c589fa53323f8c7f1077e13f44628f908fe313f41d0803b011648ec36c92612a6a32bc90446cf822a1b3ca2a80ed085a10cc4538225077251542079217242618b41df8c51007613f47cb8f950de318b40aa945d2cc11b3ea2a80ed086e10cc1dc9218822b51540768433022a0ee48544115877e0452314c51309950456a2a80ed085a103cad481150c523cec7a28f43040a144c2658f488c5303b408a9455085a10cc20795a9214242bc2ca90b7207e150c27a9422822b515421b8433217103b637888a7044a5154ad48049077e0ee40768fb71f5a3ee47e08513022a3f0ca678fbc822b081420784cb1f7610947de40ed881e03b480f8f3109f256e436f86dd0f324acc08a90210c5a1fc208ad4cf203903b620780ed01e63ce4a678f3481e7045427c80f311950456045803b24761b6437086dd24c21a9495980b1022a150c65784950abd045681980f3a99e40aa076c36309fa084436c86e10dbe1b7492792610ece1a943cc92b311a200ec0459719115202c407680f31f1640647e6819700b2249c75a82e705ca1b3c08a84730b2a59841f983a90c52188c1e348d1a99a3cda467d5b9119b4a943fa48cb89f213f481944c388e6130c26294d924ba0fca464d2610ece32bc00583f4918f50f4a4f48c58c5a316410848bb850e213a454c03b1c011bc645386f101d60894ad49455077e0ee445484371f5e3c9c7f38db51fbd22a64548faf1e4e3f9c0d58fde9153103c219842d11751bc645483e50de122a6a2a88a7044a0ee41df83ed0b0222a42198437115922a67d78f271fce3f7c398c5431ba11bc64539455081e56a43788431264a10947e28fdd1f5e3fa41df83b90a263f9c3988fde8de3012403e805d28aa093c28186f1097e073445482ff0cae1a62454c3b9077e103c28185330a12230c7eb90c1226210dc216820511511bc6024807d049e5154281864f292a14cc28486f091572dec8bb8bfc8de3103c1df83b9118a22ac21686f0915322a489948ab9f5e3c9c7f38fdf11563fa2462c4371fae230e143947c917f150cb0948bda4de016c03e48bba2a2431c28986f0917344b483c822721a522d61518abc88ff11fc3f5c54d076d11f623e87ea916718cc2ae48a7914e020a458c837090d22be27a862d1f361fd2456d16d1ece456c82f916f115700eca6548a9a252132c89548a787d214ea452c10f033a00e445086b5026d1bc68b6916322b6431c378916e8357022c0d54731840618b4265854326963d92378c20509951b5e9a28730899713d42a1836308e6165436b84cb0eaa1db437848a3831a0ed405245359e7e06747d8407f8a0614d402483b907be0f64072807e8a6b15c429a489d8062379a44dcee90722471244bc1590251222e2ee864f270657fa444d5e5257a5aba10fd6e70726087a440c67503ee01c47244835906a190243ac3fd2e7d062e138818b270e0a6a3edc7db047a08fc790487385d20a6a438c039033a4a12436c3b92399219e0d281e2901b2034813841d2019203620884132029202e04f81e28fb741948b982451d95168618b88108b3f176c3de859f0b4216342c7843c8f7b5b6c2ed415589f20842031c15500c506660aa81988c4b055431247a182aa5dd23acc1552ed50e6e0aa839a8da3055488146b782aa5c2a34cc1552de51a360aa8b088b4f05542d3466982aa5c0a06cc15501b119960aa953e8b5305542d4466182aa50122ecc155101904860aa81208b57055440544b582aa49b2259c1550fb512c60aa87a0895f0554934443d82aa19a20f1c15503c50fc6181942f2a8a599a1b2c12d03290b760aa8063071508de0058003015907863be849e83bb4f3494341d7a54a1bba0e7d48724b506ae994803b290d05560aa83f1087a10dc2d58cbd1c820d9420781ab19ea36e4279889a835716ac21e8cbd02aa0fc421a8e41046e222a0aac1550d3253c41b282dc82ab54340f085ab1c8232f411b86d102aa0d941f8840f096612d434681ab1bea21b444682e50e5e493c49394df1c1906ae1b2866103ba0bfca8385ab0da205540f081cf03ae12c41df83b90356321c439819d15220c3453541e1895e12cc23681e082ab16ac0aa86d10bb20fc425784b10bae05144d741558b56176465e8e4102aa08b427983f1081e5534a3486e102161ae4a4e88708bb316ac720815509e60fc420786650bb2090c35b812b1a4a110465888668d6f16ac36885ab1c8205542ec82430cca13cc1f8840f095e)) (q (ReplayFast.packedGroup 6 0x431411690569ad319dc6b44d75a25a084c95d4d71945a20426b6c7070e11151e3d792590a8d1a4e25b869298d300d4634436583ce0d926b4c3132c75217e189885e9ac300944184d5d89f232521aec67706b916263f485889aa719dc9be431f86260c7a6a4c67b1a9135362f794ea901f009440747d9804a1f6243ac61910e901fe03f80a48317037c0c542078ce650aa046c2070119352629492fc9a8b109ca474d3f85520d9a2e9caa70552252a165c5d32d11061e0c382ca9a6f47dc210900e9a5351cc137964c8aa700942a942b9a7460ae2384d66519e50ae649a82a3157509861308709057121fe694887e9a6750ec29c4d2b882a2aac8f8423b84763b12694c30f2d1d21fe57b8313138d204643f881086730c4c1848a0285970094165833897e3048c0f14ad19c024e9c3774a3b94760d0c19e8ad0947728ec5244bb197e20cfc5d842cb84de0b2c19b4b9197220b7a692c32f05bd348626f854f0be210f2403c15b08bd154e40385529a3b28fc1a18aec9a37056c22880649a2304843ac4d0b904e10f2684c9db06262d32683c1070202078a542ca85087933a60128521104e33a42fd4d0193b6278424d89a499fb009c8298e8b046240da305c67f0c75009e013860b047a08ec7504cf199e244b205ec0b5017a00b2059c0b32ca933e68448d4f237933d682a8d4f226933ce8a48d4f20bd22e678188b89057057c4154cf19db208f483c4cef83d60d6a676ca5b06862d52592c33d164933a62d992ac99cb0d9c5a64cdf86ce276a4e9c9e1067e274a66dccef169d050609d81410059334e33b867116a91ace78c86b321da08ac85a4ccd93c20d0c4d24689a9a61a22182c311060a2c6a664d1951a9e41f2663c46d0bde29c2661c03b039d174e188830f13bd17362e985cd100d2d1652b8495168932fe2488b44997b00940d781b1008e20a265bc18d09050fae0ea83ea914b10544524cb1895e05221f8c3f128592b9e57f89cd15ce2bb418996f8995319a42ed4a9380823c922f5c5eb0a3d225e3eb8ebc857f0afc44b468f806a1a3a245c48b152532963ff8318993f133426c85da993302840c683b699273c8c20b8f1491d7018c47581e2991b0cc421e4c87870e54bca1d4c81872a3b2263bc1610bde569a2f8c5170be131ce00d92f0936f21844db4c2d8c6e30b41ca8d8c98d73a2482c839120ad319e8309059071e415a46ec8dd1f5d318e0838103004a204ca0748099fca20247ee4c599042539206bc0d72ab5315e27c96768b373adc765859b1d85310e207834c984f076414e4c23a7ea49ba610c3e508d92ffe9ed83ec888f108c2234a6f8cd229ba2a9c55309d12ff604f8278953b13ec27f9635217d2a3e04c83d8887f19a42d3843e8273059409c46938d26126c2468a8e8b4317bc2d044b1868e10f42588a9c97f704fc016459b8b361c24a314baf8cae2eba5f0d1951dba0e448cf4bb5aaca48aa415c0b510552ebe2a98a2c972351cc2204b7b83fe11aa5aec46d14f611ba5a4c67f0b212cf62d392f4961707340ef8108825f13cc0974b09945a10f2574c06f12792b5678d91f5072a48aa55ec04f24a1239627f88e49557107c4064a9d8c2e13a2542ccc90bd613a253dc4530881058e25e846502c529be2d384408a8320dc2a04a6b8b4e299e09092f4945f107c2109196833306641c54a2d8bda17a427449f98bc627e2514c27909be0b322a6c54d0879289e98095e293e34f5c8fa49d1a0e241ec1c7907287373a5c85a8395212d058e0f1846b0736058c0908440938b209c31d46979d9e45fc1c8918088b30e24abc84590d2e078a4d5d18323a217cc8ea498396ba0c1c4f84923945204da477d62d29aa3bec1c78f0489a7134c47791b6923b02540664901804a074c0e5881d03512066012867f1032164247bc41d23b123d6b86827891e7074c0e581ac8b5319a42d482de91e34f6c05248efa38e0e5477142cb859613a2476c393210523ae22c838891d301249cb48e79d1a0e5484548e5883e32c2471c05f2a79046e08d802c91c318b4319914091bf200431a48bd906e1faa161c34705861a3401640ed93a2273c4ea963d13b1029605283e9009222f407688d5114e02941f480250a5e0c0c281804907721634947807d28fa0174a4a82f9043a195c2748553057a09ca052c5030a66137402488df264636241df851709ae2354076830307720404a3e82fb05fe20440e880a5057a09d246fc3bf0a0603b418180490c52230a46ed05b20ba229479e48db831a121246cc26f0aa5235e41b84808daf1b5ca3948d5877e0a1a469c0390d721a94aaf48d1ab5a11b2462c6e1041d18a6314805d00f91fc6a49820e836f5484a5781b68d9f0c1c5c8462985fe145c29940ed81da188e12788a68b8f0a7c4b245358a720c6428b968a87d7197424342c98a760fac23640ed81da03ce11288a681db0ee407980ed025656a41649075077e3cfc29a907d0072022c2a194768593515420782c909961b7495986e10d4a00fc46283bf1ef6157e04592908593132c36e92b30dc21a9435c86d9249e4664868912927f20efc7b991a305920a9c3fa44cb89fa5532079c3b901e5065e224930b287a4afca4f853303a649ba079c0ed28aa103c0248197299e10ac1df91a120f23ddc045803f01e646a4087819d1142597a079c08b007e03ca0cbd07f234a) (q (ReplayFast.packedGroup 6 0x3a867509709213923de47b91be9d0f59fc77a84131df9368e6d1841d1d0d368e6d191f69d73475420e91bc950b193c5424eb5830a120a54cca9909222a32542c6570cbe2a12753c1252d353a8620e841121653a7e32b865f0cc62a12743c41323d939767d9819d1e81395e18889b49c9b150c6ea4e47a56a1fd26d7c6752b4619d42fa49858cfe391a405c3091601026e04d880a923f15741e9d2a502a90dae00a83d2864f247c4c28495131504461b58111064d01b61f2806c922324446d74e4983ea220a723c02513892e5e1838b969c8356b42354e39904e4ab23d0c4530f411f0e3e189e09c670d9c57c4e1f86ce2d3a70bc6330c6246d26efd57b13b533f64a0833f126132361b38aac95474504316913e85ff150c36a406d84a201b43dd95ad08da0bfa547cf69072a3982305c093151d15f672e828b1cbd0b760f9857c815f56dc49d406d80da02bc12c942d05fe11b4ad683e92d0a2a8c237840f07ba5b342c0860b050632347bc82dd01e21124767936b2a7228ea646c87717c101b60578259285a0bfc23695ad05fe5b3430583bb08de103c1f48581154638cc065827f17c2323451d91b304ce38e46ef8ed11daa01b4a0d4c8da30e38e47674be192765b7c4a040af9c2e02bc14342dda5b603c470f40af84a25c3470b80af08de103c236858d0b1e0fa42c080cb07ba0eec05d820119fa0b747688edd1daa3d3c74542dd8b0209fca708e3917c21464b82845705ba323413d4e399c7241c4678918c9c7313dc01b837128361ce444990749c67449475c91312cf244a2714c91506862502517ca2f1fde10747fe4e1f9da2398cab48ed49c37384c0378cde9c2f09441f482ff08da33f4ad68aa280db010c0368e8a815f09440574e1386ce25421b5d19306d63b42706c03d18f9381603787fa9547320c5514e0192aa0c4c47e4dffabaa275a6fdc429084e0b826fac1e9121937c624a8c049bd7154405188bd1509164e24d859285ff02bca228deb0f7656b417f874b07ba54ba6f5c0af2529379e06280b7102137966ef88fa815f0f940574dd589f252849514dcf8cd25d0a488c30f06222442134c57304d1371616c94b305c1226e1df8280815f2c2446a80ae8477226c8de40af961202bcb868dc509d61404143823b0f7616046e78b232c3a084436e92b31ba9377e15189ba9bab0eec377855d0c5a48626e7c3dd1b6137163dd8025145a0bfc17d81d9057a49bcb638286815f0fa42c0912d000a3b648d785390a32434c8cd8231072246441df8f7701e224ec47d80af2b8d014606480509b8715cc4174dc18a06516a466c4f9119a48ea678c5431d0122be20988ae9417522c91d49b781d212ba430c861136e0cf45054b09961233c26dcc52916a12c26584853a9b3314641ec4d8b9c3624fa678c2cb1db249e46c54b0987d20b2c6418ed8847733c411d8cf1048e366226fc4730a8d00ae58481e2804f00ac67e80271d0d103626f83b3081936d651682fe9b6356b41c3952f0a3a0bfa6d7c8fb062624fa6d5ca2d05f5172e257965a8b8b172c26285c497f707c4b054147828e2fea6cccec50482417a6c9c495132508ee11d8e969b17320c55883e92b1a14ec8d64d878ad24cb26bdc62d1db935de06d9642981b582c1ad86771819122e2db849709152ede0ce88d2887310e41a1833d176d2eb61a18bac9adb2cec1a18a509a5718b485e4c1d857a5da4ad34081983a02025f8c349023e4fb25d7c65f175d047e08f8bf09a4b470431691c28adf15bc28f4d11ab4a49bca5b480d901a10846954cc98c221fac1e04cad9fb610447f04b0988fa34422a6d5f11612362a2a4c5490a990a36021828c9613107caf849d186922c22437c2bd2ca11c1e19694bf05990c1618295b48493010c6cc40819a4a0924040870728c2020c1f3846f08660b82124c08301021c1c124886f13a214ec1f3846f081e33242c1977093a321bc040824904261c1c04183e708de103c143853b16a22abc4e8852b2edd0926383808110de020c0758cad2d5a504c029805d049235ec3dd42498a7644c47ae912f224e4304276850f20a635dc124803b1892364c14488ba995b020c65687bb07ce2342656c86f0a764494b598cad1fae335c82947079ada21bc1438706815f18cc0d080ae9aeb564418894f29adb35b404180eb1ece45b482f81ab0772456a6b6c86f010214ec6ba8d25850e0b2a663c54f1a4a09e2549d6952cf91f7601e8a92851b00ec01f8f2c83bb0d9c59a41cf80be55c2040c2871b0e0a1c041886f039e5ab4024808100ba0f9c18c853b198e4f948a885ff07be57220e7c08310de14ec18c83e71b56073c42783c0839f21bc04183e7063203ac29d81dd2c4211b42378cdd081e208421481ce83bb020c43783e707be14ec18c80eb00be0e240408c4d051a011c16881dd0fba35b26d5c10107be5ddc14b96212bde11241e04da98c5e4a9a6d3d13b1ece066c7f14da38822488a200c40111ad36764df833f1399073eb2581dd1ec243dc04481ce83bb353c79e9065208e3ebc01e81dd294935de7ae912f20a629d48944a8ba2de10748a44a758116330a21cca75067e2a2a146cf6120ae43dc1468d772295103620684389b3300f479e4d939eba414c879853b04920a32134d3ff04d1362e21091fa9b0f21bc3834d7b87ce331a0e7cf611fb6415c01c81ce9aef) (ReplayFast.packedGroup 6 0x46bc83c91911eee13dc7fe94710a86441c42791a08e2346441a690788e1744948298f3b2265098e289826288eb14043de421f833a1fc20abd14f069a4192057c3e9127e0f941f488fb02ae164433f8911127657943c3870f015e2f8467e923905660af491e892e82af0fa41f2893b11f657943c2875d0f0e1f1436095750e1624d40ab8937288a158c2b88573126624b49b380d527420ddc23a821f125e3164af78941091a24e223ac3770cea24dc23093e52822052c497847512711c2e1f483e51032304217dc40f037b0f94237415787ca0fa449f893b0cea055c4a0867f0b224c742b8892d03f21c2c499415787d218840ab8591037a23ea0abc3e90ac62504b66871102ae0bec48a471187d22d9449f4157927e178433584ab0e221e543048931030624fc814892f1b160cdc0ab920e85f70fa449f85e10ce215cc49685711266158c2559445219621443ca83031b161824adf82faa1970fa45b2c5711266158cb70485190a258420dec3e903e21a0c49d893f1222149ca8981bd0f0e1dd41c99206958314645b245ffa0be452402182b521962b0402380810bfe0f2437096210d4a017c03e80eb020e0404081960f095e3d9c10595850ff9432e311914920be02cc1a690c385aa2a2a860c41118691a1e1fe8687097e195ca9250b580fa580423582b4a167586cb0190b3284a101a859cb0100422512857c0bf27e248f283fc4510bd541f64d28a57149a296c0379424a0f75de451b42dd8cea0b7232dcc830cb63b1a83bc5bf1639226601b8898a0eb59bc8a645f9a29e3b2c1ca9172840f09541f3852106060c5c5bb90750bf255fca1f82068bf32ddc18b83e706060304103c63d040e17e283acb7707ce362404785f8a0e718c43294c819902453282cc433078109ce13b82730a9e5662419c569106541162a782769f432cdc2928b38840f0fa460695b71a02505c1f48cdb05de33b433e91e305ba081c3198b1c9ef35084803819d1f0130368748b4a8bf30c0c18b85f8835748ac0d58fa08bf30fa47bc8cdf03e2339433b82dd0bf21c94606503796220a945a950278b060ac2190c3e90641299e22a8a66a04718c44709174a03f112419946fd87d21bf280cc2a514960cf458142638516016413148538c5a11cc429500d8a22088a190c08f166e36241904ffd89f24d24adc41aba16a06ac90a4fcd8782527c1414fc5811632ba7ddd58114b128a65148499092e29727dcc321166d3ede92b8190953b2a749654a29969e127452b409f813e047c1968a289d4f3a7c23147018e023b226dcc6552789085e01b8371042e01d25d1cea70881196eab1958d1b71028609280a108f6196a536cba314da12545cd4eb798ae418c27690608c3350f497482790c321202752c5252dd537d60f1811f0af12c1652a8a9e93f3079c6fa47ff84de09fa0d9c1b305ea5d22180c0250ffe0c024a4c5e113f1225e56480fb12922c123ebc8970fae3a3c1138ea48e033abc75d8ecb0e023ada7d4cb4b16a22774a0a8b189f4f023c14e85b49f2b3e544aa4f9ba37611cc8dc4f97811e16d41a5843c9f2b41145a84d21a2c211cc8b44d1b883a10448b44c119276125c4a0494981a203544a44bcd92a2125c4ab470d9296245c4a2895712aa1c3447e4b45ab6e2cd24dbc35f06c2476a490c8b7109216f491b4837894e12ac2568bcc830f008c0c3827a8f371244490451f887a147c41b45a58b4a0b82383c86b136e0522367c3130d9d18e6317879a8af3027c383454b8d0218e21c0c57907010a562a5829488ff0c5c040420d814211fa08dc20d0235065e280819688b3017c22c40fd840a03f22fcc30d0bf12aae0088d1a8a6b140429a48438a96348210fc675043d0b0e10682c28b3f14042cf479b89ea1e6a3f4c7e910852a661b78aaa89174f542458a9888eb178c23a4a9f968a2d3a54bc08b0fe12a466088a97153e1234548434f869e2d4a7c8c0cb2cb51fc601d87f09f173a7420e8e8e9efb20a40d74c119822126c2478c0a9ef746ac8cb4f7986ce2c5a7bac08f053216d27b9c951055e2d2a14ac2952c8520469ff865f10213a7e3278e9e958726ec1898ac2945b28b4a954f718c9e1fca4bcc60512f20cf44944f4f8b2a165c88c47838f06576c57e42bba24245a487f82bb22c13d3625d86849da70054b1b43699da60da484e84ef213100ae22a845300553d2e79e834d1ec13d0e8ee93f921c11d962f181510ec93cfe2e182109d9b455cb778eca951f2a3c7b0499188da4374766498192d225cc4c0963d13213cee20e834c92df3ebc6a78fda909325bc9dc44cda5921332073d30f01c6039c1c444cd90921334b044c178d02305c30881cd0cc93cd623293e096bf0cf45af4f2d839612fa792c33d176530f661e913a931b26342214f119e3a105c7884df183a60f62608cdf118213c8657f8af70936291a78ccc13055e2682789c1fd27d13c2e16797489d63451c209914e8f5f3bcc3d78eb08b1316249764f03882a5b4257cc037008239ca06bd57f01ae55f2062caf915fe22244e640b7816e03140164f0181e23d2a424d2c90fb25b4c14b413d83a6072c0d440d7827a050c06b40e181c22122368c11f0da13be64198a7887030e042f54ee389fa170c95149b5946a0d0c4da444b859e112c18c4c498a22312276dd6eb17f53b4e1b484fd09e647ea766d6410905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36546b58d8f1ade18cc32940659b020d2418c8cbf04aa0ad4012872303b619740ef804b023a59b4214846b17721144982806526a602640164cbf856a36041df87230096524465f966d02065ccc31b834b112a35f265fc663009632fc20781032169360605383bf0fa20c1416c4d6f9b2a105c6c24cbf877e29341a6863685ef0efc52680a705ee103c23782b4949b089404084e28e47293404084e30e45293611287238b020c1405383bf0c6e326c54e83c90dba4acc1dd834d1ca61bbc2ae862d1c550c163918a4d05aa32fc18286670caa0d2c6b785910a151c8e5268722860b29341a48d8101860c126c0ca4d05aa030c1a58a5b1add32fe15a8a4d114e4c9441e853a949b225c16a8917112e0ad421a82d50a02198c0258251110e42d423780c7291d245e0028250912f0b5412948878096052432f8ed28d87385c8c4862d230d197e002884a8b87245ca2041e5aba2079215dc887197e2d3a0f2c1e508660aec23743eb8c5a170a15dc43306ea13440418ed3008e052403e805d00b6064c112928f272e133c27581fd07d61984982846b08c6197c331882f1a4e0ee413d8a4d226e41545288f5e83cb011c03e805b00ba10cc76981490576079433081f10d850aee21980471da6052403e805b00ba0aec3618d810cc11b0e21980471da60524a2c863d2716274a15dced3008e01f402d805d08660524947939706ea134426794591b1619842378db906060b3c0b5846b0d861ab41f5930508c6197c3318897105e349c1dc827b149a18c415d43eb830a4b8425a83bd07d5225e769843328b2011c23783e50c7a197c331882f1a4e0f6c4248287112e255a6dcce411b89362e02384331da605246c0c1fd08dd34fe0cf841f0082371a693ced32a7a11bcb2d805d00b607f44334d1baafe50fa5fed50917fa06a2674c41f1fc532a627d85c898b34064aaa418d831a102a4cbc2ab132d1f069ae87c0950b16546c04873950a116a138c023002609c44394c118a0a10c4b934139848204e25f8c519171714042994b6580da14ea2e1c03b0486170c264934a959322a435286e12895202e28c8b8b27611bce27c81d709491a86023966c8c0f202cb0d407f8c0e01fa099d27d02650d060ce8a508163022437986a125664b8c0588341192929762a28543221d296eb9094b694b319fcad2488f9bce223a52bc46f20f23fdc4729190941753945a447138e26579241ec2d500d905fe0e9817f107920a61f4808300d9083627c8a0a818f537431e8a59041a537425e81ad2756585c0d88681018e0094414863b03a636e431e978b036a00ac52b846294b3175c2354a578bae1754235838510010a36146837094ab299c0f14a5387b61122526d23f05060a6c259c3e50b69083625983bb0966537425e8681035e18ec1ed820c910b346c758484b84a60202259c4b329ba032c526482b804a20ac92044b3a9ba5adc52683e707b602e46dc863d2756211c425804b004a056c23184b3110a0e1440e80e890975374425863c94a300ec693954e949f00ec01a8e60949b18f4a8283c08b8713f42e1923a949751d49d38c94946f5aec2b849a5881e4bd46d1492f835e55fc48bc8130101209e0d88f790ae11f76280843d104e32a2337c2af0f2d0c8e1578ea5064515c64d287dd14ae28dc52e866f0ae2245c52d486582a2219248bc7dd07d2245c52b8a3714ba292c529831303e719bc0f984b9125e1e1a525c3e9122e28dc52e87dd14ae292c2f78a4d02a20c344324a4b8fba0fa448b879720fa53ac83d49238b6618f2086c597021a248a51bc7dd14ae292c48b85270f1e1cac5288a37149e29644118a5a94a30c3c69f4a4f94b61f7452b85270f1e1cac3c387c506265abc33f8ce9199d292e3ee8a5707d2296433c8571abc61e3c3958a5b0fba295c2b896ae92670aac187835a925f1b0447dc15327e5228e0688569054e146a3eec7dd14b515c652c857111451f763ee857107ca2964451cfbb055e362448b47f1862e4f423eec7f10fba1e5c48b47dd87d229642b387dc90a30c4c76d47f18f2e245c1f48a590a4a1fc23cbc1ef00de19dc18996ff267915c60478a5b10a229641f48571122e293c06989a500de07bc56486ab0d821dd405f920d149a294cad683030f2d214652d8525011e158c4d287f183e20c4c27047dd87c6293a1e6c0d315920f3435447c98cea19bc5aa47bd80ee0202391c3490f750a3614687dc8d970a9436587228d3313f479f46858112098a30fc4fd09fe465a2bfcfb90dfa04b47dd42f78c6e0d3464d400596ee0f7c05283e70102093c002846d2b5a11bc207808100ce08941f4947d1f520a3c0478d89181a1bf433c95e108990a3e892834d20a500161ef95a907ce0ad405281070202040c1f4975d1772531c040807700f2093c112806701d60a3c34287bd000a1a6417b91af20f21c448c8912d1eee303427b84992c3d0bdea3e8d712f5a09d4451861e800b0fa41ef80811772040c08080a52b520f9c3de857f049e019c03c8077020e0a3c34282b52eba531c280800528fa34245f897ad05b21ff413a88a325ae10f417b8d07105229523dec22505123624407808f09d64524863905f22a209243e4428f844a0fa41478d890ebb4dcca72428f8c420f7c1f4975d01d61d74a3e95ad17e23df4b65941702923de45278a51134a292c1478a528ebb) (ReplayFast.packedGroup 6 0xd2c1a3949f1c4237645268d1329720684528406582fa0192234c0a71ef901961a58d9f1aae11a41f48fa900ca225465387d1833e15c2234c34b185218dc1a88ce7094a359436e92b3116509260d48637068e0d2c6b98d55293e360c0be947f04ea363c62f853f09ee0922141ccab0ae109265268ceb14a20d0c7fe417d82fa0194143417daee605f20d4c249050609746148347039a07541a5817d014e06a413e857119560a2c581833d1bb50926141825d0c6e0194526827d0fa235cc675824918be0f2437086a508d11f460328c29068e07340ea834b05162c0c6ed833d035e15c2141c25d1bce0194141863718520d1c1a58a4d1f9e0a2c5818cf70fa231b418e8c6499ef0d1c1a58c2905162c0c27b803d0ff23f0c67b833f14953f3e31b8ceb0ff2317a6f3c25d0c6e07340ea827f02fa029c0d485711f8632ae6f38caa9f8730a41a3834b05161c7c5819263067a1b642528cf68ff313fc01e923b0dc21cdc91986dd25661a943fc4fa9800a2c2a76dcedb0ae13e9676981489efb01940be47f98ff2127464a4f7b8b464ec27bcc45129a11fb63f68fc699df19ec6774f5f800a01f279fd00508220d3279cce9f100d3b6e76d900b03423cda78ec4f71a7d3ba602b85130462539a76dc19f033a3e12758c19f033a3e0a742c8d30f4938ae7158f809ca73ba478e862f1e3537b6317855d1bda17122a0c54109d139068fa862f23ed38ae7d2862f1f45385e796880e9b9b07ac6e642b989ca370c15c4deb883e34da6f3c19b1ae515fe1f4857e9b8f0e548044929864e24a424989949b730ee480142938ad20a4a6d8cfaf18e6518404394fb1fc20dd420783bf1e4e00ec62886311fb1366e400863a8d1f51a4004868e803f006c00f4c6398c602026ccc4f70ddd24ce0f8893288031364200454189ce1502688d7211a21189603286248bb301942ec49f9a08a4d62343c681262915e6232868683db07b44fc4123824615e203fc00500fd26de1b189b6819b012c0668867834e01944334aab841637aa206c3b9081918a600286288f431e8459e401f803e2aaa6c9c0251ef9100626884008a8313642a04d8b862e36c49f24d6f902655fa401c317100532fe2818d7d014a0ee465f4d0184ea09e4613809a8b6316c491e48cb8a4a2a4245fc65f04a11476105943d293e32da22fc0db101d0ac622f845d0a3a0e2a12cd45110a902b642d8258810f40b47e188bf20420ac480a80ad1d0a00dc8198087072a0e44818901b0a32232c54cc2250a75232e2a184f724760d3436c86dd24c24accaa4880d092211441d383c3070d22fe0568e850562405446590310722406c28c83cf1f9e0e1c1158451153102b60568f39020622fc471901a917f361481882b1071e4052056cfc30562405481984f7015a35bc45f8d01204135be11280829a033f0c6c29031056240541a6838f101a406c22883cf29bd02b68198fc3056240540218d85206213dc0758081044a3fa491d834d2c3e160c0564a9995320d3254fc3cf2af1232e68082b19f860ee48109033077e3ce415888cb117d0ac61588d851d0a08ac7e742b19b3235bc7e19033056256e436c9261206213cc54f42b185623a14639c225010122fe04595b9117e150c52884951ff91a26279875b24c21b8c3cf82150a521bba158cfe91b3240c4819858309da03c401883b915a2408213bc4f70d1102b636e849d2765021e6398e851fd2362c79c80f1006240cc2c08fc3047a232cb5e86e10dba1a9437f82b105121b54a3880ad0a7e3f54043828704ed362e7e18c731d0a3fa411e88cb006a48ec36e92b32066160437783bb204131ce639805f1b1531ce6398d8ba036364c8198081044a3f0c2c08d8b1ba236661df8f389b1740cc2a18d6f87724082639cd8b1b0a40c47e184f31fd235bc6cc8f39202a1d8c36c926118e640ca6b7cd6f1b3340b46c5836f1f860d3420796731b0a11bc23583e1071641fc4064d8b9b0a40c46c58fc29b2740546c2838f2061362e11f8fe89b0b229c6c0c24f05c135f61ee80a49adf0efc80a4d01872a4052639c3b920422a7e2a1808b14a2501c7fe4a9583be199c1ec481f8d06207a010cb110042255a2f3c1b1146d15062f385408f5f32ac20c8d848e0331cc45e46c3836215c2349c15b1d4d058e3498a94812b2a8c559409380ca35bc04a80930036189421a84330d861ebc25e8163012e019434682f3081e0c5c1f295a519061c023d7c0650d860c0c6b7804b07760094214801b196e10d40958145282e080431e868d1a02052c0b486c10f0e2a7c3e495e28d8701946b784290c4a10d42198d7d0c7a0eec04b840f00da0b643d786c316a62d54429c32312ad1ebe54e82cb28fa380411282bd0f5e36048469087211e412442990849b034c34430866f14f11ebe54e8211069a1b6436e926325663604986886114f201bc45187ae9b030d348e091c3221218b46ae4d7d817235be0a293d29ad7126c6c94cbf8aea36642994c9b90d64f4a551d02315451c8e0ae82f8860b3dec8d58413231d0bde1898a4680cb029c1df80651935026601b885880cb0ad452683bf0c6e0194621846a80cb02641a3834b0e4636041a48319197e0954a6394a700ca0ad417b81db0cc6012c232846304fe052443c85191b360daa04cc34b0e46019452683bf0c6e0f2436f8799014e1f4418288951ae6)) (q (ReplayFast.packedGroup 6 0x1f72415c0071055172e00385ca813f001c04f47c1800e299a3d7c0071be91c1e00387068a3f001c28f402b800e00aa368c0070da11e8600387a08eb3001c6e7471f800e2aaa38ec0071679047e003811e8a93001c2a44719800e210a379c0071a0d16a600385a88db7001c475443f800e10fa367c00714dd0666003819888b3001c22c4063800e018a35bc0070eb11a3600386b68d17001c34645a7800e169a334c0070cd1036600380d88ccb001c3324121800e04822d5c0070b5512d600384b4895f001c257443d800e10f20f1c00703c51a1e0038a6a8ccf0abcabb4663800e295232ec42708e9195600384bb0c221a1c3328b8a8c7f4fec1fe96a08c6f001c0d28141034e018a2cfc0070b3d18d65f58bf5092a2a1a2dbc123226a239482a4249800e0922245c48b284e16dc5f6849b17d10a0e20f82828c2f277c29289dc8c0f10c49c245e3aa1235622d8c1d912d916be0f7937889e35c1c40744e3875e18fa244c2a90556255c1f48b5288d307c452f43d7964a15c21aec1e721dd0d2e91e943306b90d1e159923c868b13cc624431d862655ca15ac5cf0baa13a2132d445000e19fc685859082f7001c228817a84930cb425a82c284670c44b61422f81a603445af8a6083bf08940408ea8830f0c7427c86330a8a0d1438c871d24c61b7c13280012545048e0918fff077e061c8048fb302463ffc8058f2b03be39e4052807f07863f64143822511e256e47e486d924c6498438f83ab0491077e7d981df047a3f620efc1231ffe402c7d983c71b71061e7d981231ffe402c1df83b91e56400c1e3822d1f91048e7e482b51cf2402c7ec8123201208cc2c1838f20023ecc379900307ae401c1e78a9f29be41fc79f4123856a39e43118fd91f920ad473c8fed045e3ecc25286d9249e0d1c0c39001024658bc2344123800e3f647d984a50db2400402c8513200e3fb4117924f29ce3f4c49382e305ca3fac09181df09ae0d2c14394a7065e19942c784bb1e9a0fb4b65934d266e3cfa234cfd91f66129436c80590a26401c7f6822f249e539c7e98469050e0d2a234cfd91fda08bc02c8fb3094a1b64927851329ce3f4c04b892705ca3fac1718f3f0b5e049c6948dfb13f2102a1a5c1df08d2402a0c3c2b51cf23f247ec8fed045e3ecc25286d9249e0d1c0ef900b2e8e1464ad495ad07860d2c1458fd32c5e061c234c351109e1bcc801434bac5e0ad473c95a9078614647f68fd903be181c0c3cfd91f66129436e92b30dc21cdc36c926100860ad473c900b04fe0a1c6eb93c1030e14fc2a890032a921ec41a4c491074d061e01284e904f6185c0c343479f920a249ed93f92b52400215acfb3056a371a199c48911e90ad615a8fd9047a0d3420e808707221404b6c9000856b001c8058fd9047a0f2436e92b30b020d3420e855d081e021c310859e8507107404341df96ee001c1f4900b03be3ffc7ec808f1f660a0c80480051cf208f41a683c90722103c36e9001256614647e48d89056a3f4c6ae828b0c422a842cf82f1840e094215ad00b109e400c41f8f2b29863022141cfb31fb2077c7ff823f069a0f9c207846f200d09267e9884f2005077e1f48249077e0f9c5a581b103be15c4803849908622cda124cfd92016160c8048005077e39e479583b9200620fc7d941df810e402c31e956e83b70abc9c841d584ce0ccc0e987c0839b0734189830913ed07365cb8a1c835313e4279917081fb17cc04340eda8b613449d840658d9e27d450b4007850606a412482510606001c12a83bf0a42076c1a5806503be197432a81cd03aa0d243318f9701fa586c2f182b5086210cc31a81af2a360b7caff82b32c060f8423280ed19a616c2141c8d5000d092600383bf000e076c474834b00ca199c32a8249152a02942c8800a84930ee400341db83be001c32e865503aa092408182b5086210cc67086352afa0f9c1438b0483530ad41a580650506142c0d483e503b50a0e04082498506001a0efc065000e0d2c12481df0a160204141c3bf1615077e15a95cf000e077c12a8375099e0d2c0328249068e16d4947827b113509260d481df856a06f400394550a0601940ef81cd0696227cb93800a83b7001c0ed8663258e29c20bec19d149501966148ceb02fa08b40328d8c8447093c03f417d99d6001c1dc83bf1b06363c1e38c5e80cb001c112807f09c5001e032817d0a42212c00380650a4230b20bec00700ca148461680070c6e01942348c5f185233ac1168043042a1b8439b852102fa363c91996cf056a103cb99846b08a21eba0bec08100f201dc1118469000e317c0be81cd05aa35841414223800e18dc032846918be30a4675822d00860854370873707323652003c469000d03f61a4834b05e1001e1a58249000e002e14385b4800f0d2c1a38223293e09740328637185203ac3458583000e314c3798c78800f01942c1834b068e527c61482330c6e13c41af803d15a2340c2528cc3290a1b64003800b0a7e03f2345cc8f1a2e29d4712422380ca30a411985110c6e13c432e83470caa07340ea866306962c0c62e8ce70ec6092452686d90db60a04927868b14b63e5c07586fd161a088c152852d0f8e06bc62c4b0d80ca001c6614b0398520a2c526c065069609241408b0d06961494587424980ca14840d4c6670caa1642032c1a9049201946b184691912) (q (ReplayFast.packedGroup 6 0x4c8431e8b3a820b085c123824d18e232ec07f8105095e37f4079862d00ce12ac2078413004a172c6f98def264202f431e801f1685091e0798247083a00dc3bd42c987763872123ccd91c8a093464880f3083a012c07f810500ce12a425582471c6e59b421481a52642198c59984031661091e079841d006e13ec3d4421781d603cc1d480330592059434784fb083a1dec6c88247088e002410b468f87520b240b280eb01e637f427a84211af2091c3478cfa85930ea403383e901e60b246fe8db71be610841038d790f1a245c6fc478d8956129c2c1824b15ea2b8c2328aea859300cc079841d09f6019c25483710e5e1d9c1c8841b0ef639147088e371b96114410382c9072a393a3bdc6ff01e50ea6079850f083a010422c8103188e0ea41dd8c3a88b303cc27d824d08b23242287c24d18e2040c61b43a9aa165c72126c50f049a03cc1d4803d0dff13d422cc371108a1cd2126c50f075203cc44086ff07721164095824c88b3220437f83b90ef6331421684591c3909366828cc52e4a09343c6477b9102143c1d480f3117e3864b91876b0ef65c9245fc3b90dfd0ff625684a7106e0ff45e246ff8a1e0ea40798cfb0dfe5c92440c50f01e60ea42569713075521163be97248b0b12b425585848aef12d403e450f881e03cc1d484f5095a18b420e84130842143c22c8def077232e470c450f883a18b427a84ad1be60ee465c8e1c88b30ea4079862d09ea029c25684590aee21141dc850e908b12b41dc945b09a24ec465c8e068aef378c03183c088b318b427a8459197633ec316803b1af2211461b96bd25e615da422c4a9094e1a840c984a30dff09349944577895a12ac02b823d06fe131c2664459877212b422c850f9972331222cc4ad1b82116465c8d0488b312b401d8cb91c46143c69c43a981e612b425484591bfa15dc2078d19084233641dc8dc11c4e393c0459731075115de22c8dfd0772389c2bb85031c9e3464b9786ff0db115de04584591bfa03cc25684a907521d5c3b6877d2e4638dcb9a857719b11bfe930971888b3391407984fb0dfe38444228e3700c6389c20e845880c711441e78389106e028425e8062908b03cc20b97230eda1cd41cc46ff807a03cc27d86ff1c6e105c3d4ccb32e451bfe1c88c4701e612a42538399083a1cd43be84a1032606743508cd88cfb37e41c98c368aef12a4253971688b35c6494f954a874f08fc1a6424d8dc61e02116c22d184a093468a422d8486090462240f381e63952115d71d24aa3662079cd1f01e608b4701822b07223852115c3a7192e03cc01a84ad045638b41d5927b0eb601c4b9c422b81e608b470183951ca2146472583cf070e3544228822b069a104471e43a7874e1b64930971d0cf90e9e079803509f2365c13bc23d247508b611683bf192d08b607983b91c5a20fc6cb40f3895a312c1d38c97007603cc075927b1c5a08b41dc8e02845b312c07980051ca2365c2c18081044a03ac1d38c97007613e491d86dd0dfe409c1448101020e01e42bb82771c2a359c72583df08b103ce625822d1ca21ea470183a707825d7c70a80f30aed1ea61d38c97077201fc7168775844a0f1a116c3a7192e1dd470183b91c5a0f1c1168d508eeb0e9c64b87750dc21cdc9198283071e5ccc70a4775874e5c42287c50f095a12ac116805924764bcc1bf43a7874e0efc70143a7874e19f61dd8e2c874f12b42548543074e1d6c3718c73079115de25684ab1aa20164289837f11261d120b3c06f0b5e4db40b344e5914e2d921f1c1f52dc50c863418590862b3f948a58cd720c100a654984e5051200a2185cb750052257c4f4830b0cde2dca185c3e516ea27a4014895f00de07bc18a8b6716e211bc18586750972509455d878716ae1dd49068d8b16dd0c565ba832116e20f74014895f0cea50dc3c7872b116e5abc4f4430b96ea2dc4014895f11020ddc1858b570a5601c40fb867513d211bc18a927727ca2dba190c32107c22dca190c02912be2dd433789e880532ddc01440db861e0d9a014c029154e0fa459b867b13ae24cc39387a90e521e2c6a48527164e0f8c59a402994aa2ddc014832101b60fa46c4937304a9036e06d80772a52516400295cf2c4100a65bb8a5500520f9c2bb8b4511ea2c5418389d68aef036c52d8d6d0aee062c42288bf00ee081a2bbcd6d03f6036c14b8d890aee564c9b789d317fa556c04d812b00ce052c1f38bb10cfa289a422c141108a0b844098206908b07ec0a0884505be047c0164a5ba9ca362252aca5507ce2dc252ac9e914aa0c4c5ba4a5587d22dcc33d89e903e22ddc7dc939c922f0fa400282070a7523d618b8917257103a631e88f50bae5c9c14380e8899b13e460a40e987ca18f447a83e70d0203a425f83bf03961332526d05f22da3d9c1e3915a899b517c31d860f0c26293452a40e987ce18f4340843128be3044303846b0022004c00a83db06aa4eac31d95110c1e184c13c8a5503b203a4266846294ab0a6c2f34a4d84f2004c2eb924c94970f6c052429b811e0a6c2da4a1d9ce639f474183c71cb127e6628819d010d196e041865a93ef3a0c0ce8e6e865305d419449f5962a3e844418b3892db07ac2b848f58a0a18f2478d3ff00f923ae53b855c913f3efc0209098800f001c680489b800e32c2439c0071a4d026e003809a9087001c43947dd800e) (ReplayFast.packedGroup 6 0xdbc0c484ad07ba129c1428a7f08b203741fe418988b603ac14280dd01fe01d401e836f095a129c1ef8a7f17b611641b683c109ee0ed411b8bdf275206241fed74d07f9062625684a7050a29fc4608645287a02145d581890e2e0aacabf87fd15b108de25684a7050a29fc06e80ff00ea12a4255849d07fa48cc39787390ece1a9c11b83f508bb0674665445b80ea0dbc1f683af078111660d080fe86db037407f819d19b10a1606e81b083830e3c72740dd81ba065603a836f0781059e449875a81bb059c1ed816701ba03cc0e0835525c2065443c8c9f0715065606e816703824b8443c8194838312b42548a53050a2ca20cac16701e60b5406e8459095a0d54ba481950ea207045068439171a0c1c6d941c182ce0d540e084ad135a127450c41c188b203cc16a80dd02ce0d540ca87512e9201d41b784ad06da2a045c983e7175a07021b6c45901e60b5406e816706aa06543a8974900ea0dbc256849d14e629a41f3833f03830c1c9f78696832b12b42558bc114fa12745e8416782ce129c25681c1171e12b42538a130256129c2568bdd01e616cc0dc864303290706287845901e60b543a841678a1e03cc25484a7079e059c1d7884719ba2e6a0b3c0f302ce0ebc4234167879e143c095816701ba11ba0b3c0f30b6612a40dc8643094e116c22e865703a212140e040dd825603cc2d984a90372190c253842f086a13940b392810a5a03741e7845b08ba195c0e8848517360706602819514490376079842f086a139409581670a5a12b425484a717a6230443a80dd0382210a06ec0f30a0203720e0c0f3085e10d4272812b02ce14b425684a717b64a045c78ba107da12b42538a13060e07041528d8916d107060e0836c8a5b12b4254852d079e08e45ea83e712fa28443378bd6847315e432782388a5b116c7b8845c82cf143c25681b90382070c25583db07ce2f3c4bd82af02ce283a287c4a90956129c41b83af17f1139628784e507ca0ebc41b450f87ca00940798435085e12b425484a707ba2f4c43a850f0a0220e428c88428a1f129c25683dd01e612a45e98875086a009406e8e9f2d9a18fa272c4ad095212ac2538bf907c22f2a22cc2d301e510ae1c7807580ea0ee4079807528be06c407f842b198a06741438570885703cc03a945f01fe5c643ab877d08b233642158cb488b303fcb8c875b0d4e00e42af4231881e18842cf407580ea37e407f83c11a6235e46fe84e5186e33ec6988d79046203c46fe96bd09f21b6437094710e761a9422c8d5a89cb5d7c6f185850e8a1b8c67d82272b7111662a880a31af203cc2808d310b0a378c560975f0a320f3c008801d186e4c2c1db80f10b4654dc3ea8197029232ea11cc64d0c7d01d66fe80ff08b21b7c03a8c3719f631ccadc40758dd634c402a8511047236fc6bc80310f3a1a8c34d84ed01e616cc0dc86430b0603c429687d5032a01d222cc77d08b112be22b843c893f1054b8a445981fe37f42158dd2888f14042c786650a7110b60c28792885712a425381a10c66128a07fc0f301fe313c215945f18e10fee2ce811307f510ae64280f301fe313c21a842b0b3e322c1c78c85085a30646308c9101e603fc62784350856167c6458583045631ec2568c751a82017c1e7841127de0fa45e3442d990a03cc07f8c4f086a10ac2cf8395191510ae310842b18aa12a4253969d186910ae079836f085a10ac2809614885b03cc2d1842c88571884648836f01fe313c079842b19160b542728c55004a089402183c9099a1b6429f873b09d2146462d858518e910ae215842d882231fa215c0ff189e4ec41c78c7481ff32442158c71008203fc20780f30f621cbc3b3971518fe109c642442b81fe103c079842b18fe5c543b58755077231ecb8e8c9081ff03cc64280ff1916167c3108c91049a31c4201c0e908dd093625484a7083e010427b969e81ff03fc63a824d071e31c2126c0f328b20e4c60c41058e7e1d54b8e40ff81fe3064019839518e20ee463d8c5519221a24b8e40ff990a03cc25584a728b231c420f888d0e5e1d9cb8a8c7f08a2537c1ed8be481e709340828403189e324407f80f308425cb41dc8c7a88070414126842d18fe100c648442d81fe09340828c9101e612a42538c55085a30641dc8c7b0c5a5c7464287570d421df40c984a2885b093408280ff085a37046458c91077231ecb8e972b0eb504161df80ff849a03cc07f810518e237f467d84470db24b42223d2610776091eb8e8de8820b041420e80f2820b041407f803701e613ec1b887350efa12a425386ff093e18c46ee4105849a03cc63882471bf903fe12680f3020a31c46fe80ff048f5cb41dd8de881ff041461b824d18e203fc0798421082637cc65d82471bdd0416079841d0209091e9f786a1042f017402d8866820b0414079821700821bfc1238c46875308941a6424781e6010437f8d4b008a091c70885850e76161a123c0ff272d085e07f8105042e03cc68c8c9d184a5c949f7877900be338c39d858519fd085e07980430dfe336462394b100be352c708862b25e61612082c0f3049a107422c804318a903fe10b80ff0a1e04141268c911832001464580f32a2e0e3c6a04105895a129c1f383df01862caa07fc217049a03cc033824718e237f465d80ff0c5a012c08284031bde0ea46f94403aa2e03ca1d4d66d0852)))) (q (q (ReplayFast.packedGroup 6 0x18b4145896b00de27ca079c47311921e7c3fa8f6d1eaa3d64145854681bb03747308e5f0afa137c73540dd80ea3c5c73f8eb309ea18b401c817c80eb150c23984c311924aaa030c5010cd213a2026c01f0a3216041ee9579009a0efc77990df212613e463486dd256622cc8dc404d8b1a163c1ee974f08ae10f4978801b00225c1428c801f004a0f0428193250c0e493496384b1081e089402693950501013601285192e9e115c21e880108a24bc400d97052af241141f48581009a0184316806392ae01bc4f0406194ba3e646e890ac80a72c745a7895716aa27843e49272809b48d47348f0f1d263c1c73e862d13f238ba00fc51906ee16342c7852107d200941dc8ac12ebe0f3c00d80612e9e5c1400f8457087a15243eb88bd0fd614c4a1e83bb04f60a046418aa5271e2a82004c0f3009a140402985190012018c06e400980ea3914029804d00ea14640798501001214cc2c0822b059101d6026805301e6140428c80638a66018c026802500a614640798501001212b425484a707760f941ee88d717a5014e03a8cff00ea002402683bf1bc6010c7058e1101e6014c70485a30332109cba18e070c423282029c07500120efc6f180f321821cbc3b381b907f633041698da4809b01d4004804d020a01d402680ff1c1d0136029804d0382070c026812500a6019c07984ad046e090c6e48e35045a04e42088cd5086a065471183cf04ae2b4a0cac0531b9204e466a80f30f220652121c0ff009908de0268053072a345210bc4271ef1070e0268053072a018c71f404d824a014c03380f3095603740268df919f636dc12281c31bde109c2288f790812095c69893ed1b420b9456341c381ba01346fc805319f6091427981251b6e078406e804d1bf2014c67d8c1b0db21d9c1fd81c283c30594087841528d1049602980f303c203740268df919f60b5465d80631bde127cb95877080c703cc2d1842708a23de40318405003a04949988c9f07190136026800883c3014c0e080f305aa03fc66a81e1042e38d20f0cd1503721db439a90c081ff0e54029c0f30952129c0f0823701fe014c61282d5183e107c61a87350efa12840cf8c3280a7091c0294217884e059e228846a80a7059c004804500ea03cc7058cff1c12040c6398043084e020c03e846f08d634d4029805b097a12ec6bf802b058e0a241a2416780ea03cc1238cff05aa34d46608d7f093e348c25240ff80ea002407f8c311bc236f207fc1e100ea03cc07f8c411872309411683c90dc21cdc61a90c1081e107c61f8c1f0b46519a07fc1e1046e085c687824302ce00241dd80fe842f01d400480f3048e093466084352962085c43c424d846e01d40f0824719fe0cec3708737083e07844468236848f3784004423780ea00247078de11889078603a800901e603740f094611bc2378a0f0c0dd001203cc6088c3683830e5471f4189885e36ea082c3bf1bc5037611b8df280eb00241dd807501ba1cfc3aa80ff9c8a5c7470e40dd80ea16146a1407581fe03cc03a842701ba167c31084a9094e041414281891a9633642c2841f03c21d02082c0ff072203cc03a842701ba167c3108199020a161439f87552e3a30ec0c4824d198904166158189049a328a07fc237048e0db43a940dd81ba08dc0e040dd833208dc06e8de9020a0ab206ec3b503320e3c27b8e232e3a1d6c3a986e30e7a03fc04080dd1a290ed61da838f072231121dac2370cf90a1611b8dfd0722311a0e0c1c11bf901d603a80091c6e34f42c2873f0eaa5c741dd8e18848f00241dd82471bf906661dd800880eb00241df8074809b013430380f280eb01d40cc8285197506660cc8075076a5c520ccc075050a10540cc428580ea0a141fd83b58ed20db639e82ad8b0a34c2142c0f305a6368211bc3bf0011070e00480f303320b4c1df8da0833300241df8cba80eb104403a419585a636b20c4c009000a21ca03ac0750e5e1cec3b385852e2a062203ac4a9095601d41fa83f3000613141b840758ed21cf42c280750313350c07fc38f0b0a002407980ff1a8e00146518137886a21ca07fc585072230aa03ac0410ed21cf403a40dd844a553203ac5850f62352a004c0dd0012334409b80ff033a070c03a80ff24661cd43be84a9094e128209bce450013070c07f80750952129c0048137033a12843bc877d0ece1cd424f9233032a38440318e36826f062425d819501ba01d40798cc1079e1bec0cc8c1f072a335428085192e9e14cc29c846508ae16343ee400981fe01d406e800919b248cc142872e801303fc03a803d095a12a425584a7033a12843bc87810efa1cec35d87352a9613041bf8009026d06660c484bb032a03cc1e7805f2ae2537c37281990cd211945e186110bb5070e03a841f01ba01d46688411199608dc660842b19aa070c3bc82858e761614651423780c606520e1c0f301ba01d4207836f0952129c2cf86210386128a0bdc45129be0f540bd41b988325c520c4c1b9031212a4253807501ba0dbc1428a8d03871164ba641b980ea062425484a7095a2f4c1ef89930372070c324864307ba300c156834d01ba327425484a7050a0624546819d01fd06260c48581050a037403a80ff095a12a425584a707ba29fc1b68237076a48cc706872f09921d9c1f9845c876b12b4253828503120f7453f845901ba5d2c03a423780ea) (ReplayFast.packedGroup 6 0x47a4967910c81df00bc1478efb0a5e089423280ef23c23ba4493910d05c61c6220dc68308a510164c283ac87fb1b7c26492a087f718b431991c2878b4acc3fa914e86f700d4b1f4135a28e0d3482e40ef87c25772017c3bf07f603bc210802f0066009424f85310a5e08942c0858f0b1a0dec1fe841b07ca3ab4077810f07f6165424f802f006610841fb87710d7601bc09a437b884a11dc22940ef8a6214bc012847d077e06f4207802507f616cc71c802f093e4c941b785310a5e0ee41f283dd11ae03bc7f08fe71e4e3f7c2ca801f0c5a13d42a18473001a3f741bd8bd881df14bc298802511ae16cc71c932506de160407880ef1e6e3ccc798801f0c5a1fd42398f2f0f3e302c5ec8c0711920f143af43fba64a0fec043843108090fee0de802f093e10c41dc83fb077e10ba1fdc4250862103c017849f264a0a3c1128581077e11642318cf11f3100be1df802e83af075caa643f9807e0fea017c02f264a0a3c11283f913ee3a0c7918e6f00720ee47868d2d0d4a1b842658e9a87f31604147802f07f24c9411284850fea12843d397391ce5121674e83c7090912862c0828f005e0fe40ce84211d0a1fd2242c3b91e1d0fe699282251cb239c427a87f50f4e1b8caa68e5a805f4c9414782250b023044a678485005e12842538e591cd6396c20a810f09f248ec48f8dd524fe1b64264849507f1129e254819d094e3a541e383b91e0d12a61dc8a1c894f105408788a525361dba250c9f71e2a3a0c7378e9b082a234c462445d88ba224224fc3bf07d200940de84311c72127c99285310a5e0ee41f288d708ba06c4448449f8a6214bc012847d884a493400a858f0b1a114e3d0871d0d6e22c4229847c890b14c4212852f004a523c33f8d9a88c73d2479b8fab246a0fec7ce445d9ad62654247899a88b7104c20a808688b303c40ce8c572c4a45a2217cf0120c9106e82e80f11e890ff626586dd25660fec1fe80f10fea459a1fec4cb0dbe1e647ce820d8c5a1f4c264820c87f7132c37086b90db21d9c628841b092a4a121eac46307aa16c2147c24f1afa16341fd8c2107ca11bc20795ad00ce08941f4947d07fa0a3c9ff953d085d0fee1f4928f0b1a163c0cb824f0a6214bc012828711c654f402e8c210d1a13a4170887308ca05143ff83fa885f093c6be858f1c6214c429783e500ce0fa423695ad21660a649ed871f078110ae29f8c7c88334294204d09b07223a6a202c9850b3d0ece1d988d687eb024c64d42739cda3c2474b83c71e3509be2978531004a0eec46b83e5019626142454097832e01b418b82d1060614bc1f480250a0216cc29089850b1e16341f2859f0b5201842368053081e21d404b854f0fbe09bc67a8e1b0c663b22137d61b2c061c4c203409787ca09cc1e08553012e09bc582427387ca0eec0d88b0484df23cc9378272832f0fa403394610c4606f4207843507ea08941378197251e4ff41f288f308da49bcad683fda8fa42cc147419784de0fd429781bd086a109ca3083e9004a16cc29081b10bce0f941e0896d1c62065c2c787df00c2586cb0185490bba36ba137c1bd086a5b241fa8dd704fe0a1c29783e9004a163c2c683e500c209bca9e83fb803a080423684b510ea06420cbc3c107ba065a1fac62328c220a21dacd4d08d50eb63ac868308dd0e3627d968286db0abca5d434b811e179a17ac2f504a10d16bc38ef4867712f410042fda0f246bc7bb83c723410b2675e834d1d110ab601a84cc8517492cb7b425796120c0c3598c8c849b061c040863d2716031c12b818701024e2c31e80c7049a5e2c9d581870c7a0b448a942859a7e415a12bc2d5049b5a045844247824a073488991290a1a44aa004c00924cd091600486c8845b0024a27422b80121b320e2c0090389077600486948387002432541c180121e520c3c63d0bae585c0c389851691061e01293ab0382061c18b949502724eacbc5952a830f031c31e938b038607041128115032651f4115822d05a20b5447995930b6a51b40c3824503b9061e0c3914c848b5a046744243883e3f9a11bc41f1f81061e14d90f70b6e445c0c39056845b4e2c06381c3038251f4012822d034e069409d80b90b560942116c22514ad08ae0e1863d044a031c9e582d305a2295a0e1c1c10c7a1754b9341c1a75618f49c58115018e06c4920923f05aa0b4c9e582fd28fa517c1e092e905365a0489641b9930a282a0ccc46f01fd065602e93ee82fb25441548aac827302e40a0411581820452092cf03195904560fd8025125d0416063846e81ff34dc6f58f8c81e70b7447e40dd82d204ac1a540758932023c4a883e91b123032026c08f1b121bf200fc01f009a01d428c858101ba0f74abc974f088a114403687d701e6425423980ff11921e7c2ae8633210103fe97b82d51d4103ce2a184f90daa156c77a879f0f4e11cc08a40dd8a8603743cf87a724c21b8c82b84f90a3203cc8a3847325fe32bc1e180012af21f5c91d40f3985e43146348ebc81bb1604a41905680eb14642c6858f004a16042819325077e35f41ee92f12e9e5c14008801b088a114422b8607249a10f425888df081e4e5406e80f300ea022c2a180ff0d3e1a9c93192610f4e0eb408294db2a86348414590ea820b1f3c88840ff81fe227487c40ff806251d444e819d1fc103ce1f4858101e63e7c7a88f651eae)) (q (ReplayFast.packedGroup 6 0x3cc4a2401980c60084001800100c214c4297852107d200941288067251e3b4c0238dc307ba0f042c7858d07ca22f421e832500321774b0d9603216636bcad689d1043a16cc4d2840d0b75018e00082868043000414380611b820f9400c8e3107d2009421b8e39009e04fc0a2882f0ae2580c24d80208003018400c898507d20f9403180cb040202ec71880610096029c0018531004a160411280ef00ce3b4c0ca862327de221c2d5882f081e0efc388827307ba0eec00094951ae20be45d7853f05a60cb4a428cf9217225e46f69403045e58c2000c9a913fa000424d855c80031e943d387370dc6055484b90a90f62123c24d800111d503be0318003044a075c030804b019636ec137406380c20fa4298852f000600942c08225012e03bc1f281d71b820eec11b8c9b030e069445882ba8043018c01041d78b02103c1df83bb046d025e947819527de016c066406183ae103c04b8e310a6214bc00180250b0208942c783dd056e10fc274853f00c201b4abc826107760a3a130c3c104c24c2c82690a1207e1a147a34261869a0982030c24f0a6214bc01280971c62163c00181d7056e10fc274853f081e160411282c5077648d4139806118fa425a162c2b70006075c1278097081e16041128236856f0efc001828d850e209a0ebc0971c6214c42978003004a08942c789c503ad09ce85b834d23e9075e2c780250b02167c0eb828d04e62a7486485a709d214fc4f8855b0f4e1b8c15b83c91f7a108c85c42b79f1256e484b42738b02075c6be83b9246a303c15b8272851b16040eb83e9051a35f41dc923504e60adc7a390b7217203c4a8a42b7856e3e8c815921701e22b2215bce810a86233490c428d8b1e2a742c08061212e42dc85c8e470519075eb9383bb01fe0adc8fa900f212e47dc01f88cc812f000c7f1916d0b02089482f803f012e1604001916d044a0b140eb905f1ece56e436e92b30aba18843708fe30b3e103c5db41d7a2da417c27c8fe30b020ef40eb915a858b000c7f1916d2292417c27f80030b020894aa6834d0dba103cb3292b31c76167a147c28f056f0d3485490b72d6a3ef2147d09704c352148fa423790760d348f291f505fe3bda030c0250b020d347c491f500763744466853f00c247da00cc01901df000c12882250b0245b482f8ec50bfe00d4a2f8097919a45ba00cc097000614c4297822507d2009412780471a7645b4863912d22a203bc264853f0a861514274915b21f64a3c00c801d1b86527c18d82c522360b9449386e7056d0066023811b0032446c381916281df16048b6948520bd025e0018531044a00942c0916d20be521429f85430a8a3a7c8ad90fb0146025c12885ff2e6a013c4034097808e20d479c805f003100ce1af836123b900be4aa894501e6254200fc28703623b6a001c01f0066000c0178287012d007e0198003003e08940778237069a103c1218e31080908de0778003003e08942c0834d0462247a077c0330006007c147852f004a160457c80ef0b1e16342028061081e10aa077c02f000603bc8318e31080a109c858803305a241b41478e9b2086015400f823715f214bc012858f0776018485584730d22098404882e3209e1c642a784af083103be017828f00d900ce001802f051e20f2001c0330b020a3c017801f01de0eb47188a9d000642fc74d90a5083a00dc1b8872f0ece007c20e852f07ba0bec1c390ab088a1144858859508e60fca001c581051e00bc00f80ef075a00cc1f28e31153a000c01b83c50e664acc6cc87f5215a0bec85343c586e20e342078ea12ba6429a001c3e50b020a3c017801f01de0eb47188a9d0a6214bc001403387ca1604147802f003e03bc1d68e31153a14c429783c50722000e74e8f8b0fea1e7c3d287670e6e0dc494380031ce600cc2368e95088a515a1e2c28f005e03bc20443ad9d12418c83280370fea4ad41c642fb8a6214bc012858f07ba0e1c38084ae823b0a0c1a640ef803e089417d834c80670094214811d083611ba00fc01f005e00cc80983e521360894237846d081e1114077842723de043c1d684c507ee1dc4371944a875b00bc00f83e508de03bc21391ef08da111420780332026426c1478efb006a089491d81e10db246543b382d128c645f2077c02f003e45341f2846f0066404c84d828f1df600d41128a9d24761b64927858f01dd00ce017801f21360a3c77d803507ca0894036846f05aa10a454e91fd23de48ec36f87992e76470200fc02f051e08942c083e500662a7400f846f08520f142178efd21ca31a436e92b3075910be2c0862d123d0f162c0909d115e425200fc02f006600941e283e51c6214c4297801f0b1e10bc274854f16ba10f2217c6cf08dd0eb61fd855c803f0eb40178033153a0f1414782250b02007c1dd87ef0f3e1e9c92786e308a63a3c82590911dd240ea1d6c02500660f141f28e31005e14c429783c10b1e11bc36784e916ba1522019c3c51c6200bc14785310a5e08940128581130a35141d6840f086a00cc27c84530dba4acc2ad853f085d114e91d954d006a39ea019ce8f1f6a420484a80330c66067c087855d28d61e92217c5d109d10f160179057051e3af401a84f90a5e089401285811d0248ec2c7858d0a7e1b7403083c481df00bc87191fd213638c409585310a5e009436784e901de2d7421e85490a9e) (q (ReplayFast.packedGroup 6 0xf440528081044a42248e891d323aa44ec7c08583119d0cce1df83ea817b02f41df828c817b0f440528049017a54cc76988e900ba0ccc1f6944514e10cce1f283bf06960a1c4178332817b0f9c0a4808100ee02f431e8425009200941dc92e5196e2c1221fcb4113be25540a98b2e885f0efc41343d187a201241dc83df003201f21e8c3d107be0efc1a581490866020c8e98f8123921dd484444239196058a1a5c28706950fae14385e68427084c89e42639eea28da0a4c26307d203ac0a49459004a040c2e1808107ce4b942b885e7289a07ac03a89f484c70524024945900ce01f404183bf050e179c047944d27fe12cc85941498092098c08bcfa50292046408b86f284c7098c06580c1012d098e04080250b860124a2a807d04c6108c7c24263832a012403e805b28b25154033826303c607f423783eb08fe4e2c89d808f27fe42ca1f5d24d135656548e891d51f020fac8444263a47e10ac94788e90256019c0f28183044a4e2caa090d7221647147c0913b01121514131442b804a204ca2044238092493427580a7211a436c00f887910da064e0c98a5088370a249fc440d832e14ea00cc05f0031102602187b0880b0004b78440384b2100c64f43498a320ada11ec40f2d2e4c144424155880a3b6432f907921a6055489688b902fa094c11e80012322129436c924f081216d20aac41b20f210348c884051db222e41e486dd25661b649308711235e094c0aa919b2ebe56a48d083c30a860d24aa441558836094c8699079081a464445c83c90dba4acc388840f008646bc27c82030a26108c8d0954902aa18842cf91b088470eec143441b880a020476c440d917208f2204d0d3080a3b6414493db27f256a48cd440580ce094420291af0772468476c84091eee44b441f9078880b101476c44099db20efc202d191072a2d948d643f789f246521f9c907143653bc50643e189c60fb21e6c04315f10f16020803f2b950eb626b84cf056d0dc696c866486c3277447e89cf2eca276a111c3bf050e000499283bf04450d7e33282b6866716d42f3432d9f262c3a193c6770ce2304a17fc287044705f42f3420d8102088c7b48f3d1ed6019c1128f6728c23db41068f5b0b2e0bfc0f28f2685ff526c265420d9ed618b479e82cf1e4e132c36f87990842083429285c4841b3cf426586df0f3200fc1068f6a8587011416142fd95462b9a17dc45b2452108481242f1803a4bd2171c03f29910b160fd883085770c9c494849d0f350ade29c80010a6501fe1df8287056e0efc15d8581000201fc0be8c831d963b247448ebb1cc236a499442bb857614ea072c049014a3d7c0728cbe85770efc1438001298e18f41dc85030a662ee499182b7004a0efc15d8f750b6a13c414e818b01c60b1441381471b810b169928f4d198e199215dc5e7264a22b215bc3e9000a0bc429d42ad8a860ab204ac63d02fa0252137c045050d09968328d4f229d08f61df83b905f908c66668bbf10c1089e11380011a1a08c45df938b10c108c60008d0d0ae60c8466689db092e275c0a288f30539089e00083e52572089ca3e95b713b5089e00083e5044e07d495c8bbf271608c450289fd1362182496981750e421c54195825d0fbd08c6adb849b1351089e00092b90ae60fa401288fd04ca244c1f28bbf2716243469786052b6d073e4a48a010bca288208ec0d101f64b349d04059823a01647fc82271fde0e541c78e771fee3fc40e783c0844f3ec47eb80591ff208fc08e8f291ff60f1c11340599ff6016473b8fd71f620474794883f047a089e1dc8ff280b33f5c08e805904270a1c0be405984263fc47eb811d1e523fec7d884f9044a553c1e38fc70db23fcc02c8513249e0884a73828911763f42109cffb1fae3ec408e8f2904265d7c11283c71fe5073e7d881cf0fda0d3208ec3bf1ff63f5c7d88fef008604747fc826f047e4a9410a411d9fde010c1dd8ff30a863f1c113834d023a08c4266426f8b0609ba147c51904b109be6cc83bb1fe5073e0e7805f079e2a7c1c4907f08223fd211ecfef047a0d341c88ff10a3228bc12ccb8b00024cd2117c001088d05f6b9094b72b4a05f4117970d04b2098622386132e1d096611795a502fa52dc68887df01be0cca117c17d2b4a2964667417d845e569412c817d092e2aca12cc2a9045e2f341f295a4845f08bc2b895a504b2255c24d817d87ca05f212cd5a505520f945de422f8596174cad28c83045e24ac55889b919a609640be83e104c22a941be8aa884b34eb4b19812b014e06c2117cc830596174c11784890cd614acad282a911fa07c43699277128a25340a2826102fa56dc38985b304b1098634181b484b30cfc16f82bd128d08be1548954843b2cbc18989d48287075c93a800101020c0c0a1806c83af4e2c16541438002020418187bb03ae2c24281814283af140c0008025264a5c346da95ad03a211b41df879282870c0c3dd85390a2e223a05ec1fb275e009405e81b10286364a0dcc9e31305054e0a981ef00de0f320c3c85d0b8e24ea0aac54306c648ec26685b90db103ce0408ec681e3000412a40d78182035a056c45508cd018e00088a680c319dc1f140538cea0962010cce92291006602d83d8800700041f480ac8003018c01080030002018429083e90032093c2ff831705aa0f940dc80531ca638ac078802e81df) (ReplayFast.packedGroup 6 0x940d393e502c21a2c31b4097816a025c23540b5813e032c049409f834a510204bc0cb012e03040494097804a069404b81c7016a03640a0409788de112c065809707ca027c12a422f82fa3afa0f5c3cf078106ce2388fc482bf00dc0218e888213188c04f82230002057c0d98a9d02fa16040848e891d923af47658ebb0c5618bc36e92b30ab236642a28ec1109e3aba0d9c09f000205f411183e90c460b546418e891d7a335c73a415f813e0004504858d075a057c28082d5045e0984278880f11e618741f28b0482bf027c00082230c4605f40848e891d7a3d4c765410987d2320a04fc10903d60eb404f8c0909f6179a04fc27503d60bd448b8bb9075a148418193db07da12f455181b30ac60a5499185e303160aec1dd934502be08f414a865905e6078c12f809f05bd0bce18181d12f160cdc1b582f309c62e644c58bf717ea16fc1f9415f8bb2024c066815f08d50aeea06896d09c22d4a0d9c2f5122e4f6c1f68aa3097612f413a81eb177200941d68303184e0a74003809b05764c941a883c108b206cc1db42bb9546179c19988f307765a5c1b5934509c618d415d832317ed0bd629d822517724dcc16a82750bce0bd4ba183bf053a103c2db88f30fa225ba17ac2d5075a07ac60485e6821309d40f58bb90a760eb431185210606023c17a85b30a020b5432e8317086e089c38983351b1235dc0d68c09097a042219ac2270cee023c2da834f03f60a74278927311e650f44a784950ae10bd604781eb0a760eb43118521122e16d416e84bd0976001c1138677066a0acc1978f9705ea07ec2b08436866b023c0f583ad122e16d416e84bd000e0a740e98c2701364f6c01283372e9213ac663833506a320741fa433580fe0f0213ac63d066a07ac5dc83ad0a020d4413a82d107fd0d4604782dd274a13c219ac1eb17720eb431e850105aa179c604950927b6117c9d283ec83d70f440f585130eba0a620f5c1eb07a214ec311808f05320d44b53820683d70f4412685710a76188c290830316a2143c33b8f7503d6081c16885b3066a17ecaaa95f687a30c0c2268b5107a22d4c2908aa30b6657144ac43d196a214ec311808f05323dd410383d12bd9113629d86230a1a023c14c82271eea081c1e883170899143629083030a1a2d54336852d161e15a42c587b50e562fec4ef452dab2e4f6c4aa94ef165d1436286829926e614b2286c53b044a188c18184fb0bce0efc29685b317e214342db8633281114b618189171546214a289c3030a4209342b8850f19de07acb7584e10ad22c3a287c24d0ae214841818b5103d6248c4ac450d96222d544198b5289f70b5448b863d15462784588895716aa228c5a944eb9c86407a21bc04d086d029605380a489cf186c46c4407809a101a1fcc41307f110c6008881082ff07440bf41c78392071a193c67b064d03b621280ec880710c42014277806a09da1bdc04306f50c760f8831c89cb01247af409f83a6027a200c4e7080108e6232823889c73cd422144df82fa32320c0c8790e0d05fe0c0817e838f0764415402b80561a1a04fc1c7013d131691b95f510920b6c33593468987000c04044c1857a0be2258c4270f4112beb028f5c895b47dc6a790b8895712b4255899d095e0f9c57b44ab895e2bdc25580c7148e07ac2568afb0cf612c42578af70956031c523833d274a2b3a255c4ad09561304aef8ab1095e3c4c57b44c1895a2bec33d89cb03e212c61ac84ad15f619ec2578af707ce0f6c49f936115b912b625684af895e12c425b8f20896721ecb4685ed0bd21fa2258c4af148e5b2c24c8ae4895f2ac4065824d15fe21dc24b8ae4895b0f9457b44ab95fe291c79083e715f60d0c49f87e507b62b72254cae91391129e170847d2b0d12860fa93c70d95127e54d83131365122682b8e89072a4182242c931055e2b3200bc01708fb012c14344778a0e150222dc2dd0b69005e22d8477060605f400b8013002204ac18b81410ae211f4290800120de10dc0fd86772b5e49c41ae447d82fa011c12a447788b605f402382d5040d118ea3e815488b705f4023825088b3255c4f08b5320ee2d52229d0631a9e4532161c3b107b1063609087c1031a078a113cb5120de59c4ae641ad87d203d6b388c0c81df03bc4ef8b4d05ba0c0c0be8001011e2d245aa967112aa0c5c4328b1a81df0b7493782dd02fa59c418b81ad01de0b74047817d000259c42c8867f062e03c403381ad01ea2c74a1289e081eb59c416e81ad02fa03c403380e303b2072c067808f0002164433f864d064a0c5c11382c32bca50943c486ad06860cfc07a85711626029cad542c38c9a33344e995ab058648e2113d67105ba06b40be9639044d06b60be8317162e06b44ed42ddace241bcb388f7302fa0c5c21b82dd03f707ec4a24437ab7627721e8c5b507ce16d437e830d0a4216cc3898c0c835b05f4047802500021644341867f2c0649bc0e981cb07a220740d643d182fa336c3e341fb855e2c620b1c287011e058c0fd8d1b00ee32f20b1c1630b690e0e000881e82c7240414e414982c62a444d7845d0b7e58cc53640bd82b600b40708383105a0f62052c12b033a1b0a00fc149017a10dc1df81b102460f4405282ff050e179c1128571003e3ac472e84f92a9a1b74959812328f20ee40ce8f7e888f10dca30828c817b0efc05e81490866))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac48d41c58a422fcc2d985f71a9a2e520ddc2bb131206ec54381e904d20c5c5ca815104ea071215cc677057626240dd8a8703d23734b088357116e0ae45fa41bb943609345fa867105762624037825f017206ec5f795e30f0e1b042348b95062e56b4130846702a906ee15d898917e61e5cb6a88b70576031c5fa8671131207bc1308bbf04fe2ecc12e833f0c120d5c39287210d821c54195935703762faca0e812b2ea50aee5bb80e685731624792425f93120c3c154825f061e0aec54382c105721ab439396108577262418782a903ea031c5fa867106b61ca435782ba8583262415dc53707b62f1a15cc989061e0aa45fa825f274a2ecc19e83db06a62f1c39486af0a6d0a56425825084eb262406880d306164f6c5e3426982ea05dc5d98beb031e5d241a38b9484c3286c1898bf284bf0d9c5f7424b884a04ee228813a847b140c1a44237846e01cc0388906846f24d403789c28453107c80e4219871e429a0e3d51b098a33ca0dad74704a1069eacb93db05320a5c1f686511e59069672b89a283270eec1ec40b981ce064c05c8ae3034a125c57a41a5834a29140c980b915c612443fb8af0834b064c05c849d15c5064e05c8ae315fa0934522849915ea0d542498af08173064cb658afd017206920c9c0e70332291205cd6cb03262bf433881a7148a125405c8671034e29144e488690955069e1ed8adb032624f42548d750ff605f40ccc0cb10ed064e0cc8193148a2bf41f381a589362bd20ccc1992d962b8a0ccd5fb032612645224193aeda2aba0c6c0e9274a3f320c2d7630c56512c808418386da56720b1c95b16c20a8c4bb413f84fe0332093c40f033102ce2078dbb1b45018e0668063016611f4237813f04d102ce0b180cd050e0efc0b080b3077603249378dc303a6060c09382de8307120c220848a81674e2c0664063819a0a1c06580cd02c2058c143827f077e02cc221806304ce0f74b8280ff030902ce03180cd04fe099c14383bf000228240b18573184e058405983bb08fa0f74b828183131a09a20c1c30307d216040c18461030a3ae44bc8999280607dc4454185887208ea0c1d2fb0bfe368c11b84391879058e16885010ae6309c0008d33063105860668001075a19fc143827f0c7a140412c835f0a2e184ca53831905a2308a066c1090c4600040be83e919063b1200cc07d00320fb2043c84f10fa0062024cd8911e1007685f801d019a139406683bf028a03341dc80cd245e3eac00e8081243a021c9f7843302020122043c22502c1012690e80cd0092058c91484731f5600740c18081044a0dd426a8cb70326226c04382fb033a2a0a0b1d22f003a03340c1804929f6109426884d502c606320c1c1072a65058e7d5801d0102089408093ef02c30d0404340cd98e647f400e80cd27de239404340cd819a3eac8fe801d245e03ac002923101020404083807922ea1d8c37086a5071e48440b08a9f079e135c26e8c990db505860b08faa819b4a2400ec01d1b0a033402f921124620efc1c791fc819b31cc06691fd077200740438fab033a2a5c90e40cd803a0b8402f92110c460e3c918401da45e43c40b191b50452060c8fe801d069a103c16c841124524cdc43c92e108dd007602d805d003a006c3de80cd18863e420c1c163245e4c944254163a45e017c9088623010248c403b9175071e47f4219846f10e621e41f2816282c322a490e414589f259d209dc3870712136417841398b2e18bc65440e793ba039c5a58b510182222208cc30d0ec9039e0608b510f2e15b206cc30d06b903065a880c102fa0c5c4ee831303e219dc95c95ad0a422cfc4318250818303045a580d9018e15c43408b1916a219dc073861313ba046459b936306c904662eb854a81cf03045a580d9018e555458c817d16a21f1c4ee40d98276254c08c80e713ba07c458c815116a22d4c338830301822d2c03790af027208643b282b3167e03642de9239036a2cda09dc0c1169604640fe817d01ce27745a88b192ce21f1c06c818325d6547c3964119963205f44ee8b5105de1f1a073c9dd01ce15c458c8025060e04ec59b812d00b212744358879002e36ec5a9802d023202142498b46827703045a5830702762cfc2328154827703045a58b5107ce04e618389530b6a0df49ed8b2c81cf039c060948081cf03045a585b512a62c644ee830703e209345a9867103fa023c5a880e7166e05149ec8b2101b20d5c39087151eea4d0c12e8bfd25d24d5c2a78487168d039e4ee830703e209345a986710b7a01bc3b240c196a2562c25b80c1166e04e42b8848f168e04ecb3880e726d65554af3413b827215c42478b470b6a0134ae3853d01b104e61268b53091a2d1c0c28139288216d209cc24d16a612dc16e967112a6039cad68b1910ca2772073c0e707c1030624c8497018215c206cd5551642093419f8b52818309345a940b98172030406c8af112720d0c1ed87e515ad036611c893715d634743f2884c818328fc11c8a4081732bcc11c8aec816b4bbc37a8290813f5a1c125823f1d35025e0128138800f032c04f81a5034e012c2bb80b3012e03c412a83bf0bfe023c04f8097034a069c02580b5097e22547ba83ad0c9a20bc9de8006816b0b7444a40b3834a51041df80b90102025c012804b05aa0c646528145027618f405a82c1134a0ae405982fc816b) (ReplayFast.packedGroup 6 0x1961df843a80a33ebc1a68fda8047019402882d50a020adc28c8623004600242b89017033e08ea032c05105aa0024217405180a20f9402882d505a2140415b85150a321364311802300120a1c5bb80c900ca2efc4078c27105e385c0e981290d025d04a47840f04762c8c11889791a9e510a032c3ad004a140415b85190012375c14380c9106a2ddc13f805105aa188c2d9827b274a327c1df843b07de591491b95f51aa6581a028c06500a2030c143406580020c6428082d1056e145c1438dd701920c02028c0851bae01940008287077e0b5431180250a6a01446524085819a01961ef80850a024f6c15b85150a32188c0324085804614ec1ed83170a024f6c16882b70a2a14641d68303050e375c13f80a704f65d241ef819303a64be40a44065804600242da80650c162c1cb22406585aa0faa011c2d5004a008c00083190a6a05740ac952d016e0332011c501056e145428c8623004a0b54126847501ae23cc0d8916b032605fcba883ec8013065c000828f00120f6c17785010aea008c20184bb097a0d7c0428065020a09c4a1e86130fd611d41e0843527b24ff4b78410580ca00240cb80010a0215d45dc83ad09e10196280819700020bbc5dc8009101e1f6413380e3010a019412893ef05ae3b4c1664085801214040cb80010aea008c201862305aa309c084829d00a2074c17482d10251019628081970002002412c85170aea1fc2004c28f04b2065c00082ef004a0eb40118501001248dc0428475086a019416e8a2d03a212ec1b8848307760faa032c28f07b60a3c0cb8001010a11d423282ef00121484082951b246e26049f180651462285c5109761140101969f1806f0b5e1aac3608749073a22ac9aa837900c902160cb800117720bbc14783db274a031c00480230806175c1da8085023e07240c685d7018e0b5c25e804b0301072691b930d05d5047e9d282cd2bb2047a042c19700020bbc14793a5018e002491b80230806089416a8125151216da004c19700020bbc00481cf112a060c0429607048e0bbc0cb80010b6a072414783ad274a52a2123c84910d257d20e7c2ef032e000400541c985de02ec9478262810b0bbc0cb80010b6a375c0e74009851e065c00080250a0215d41d682590046100c5f8800908ca3a9c66e8c9f03a207240ec80c70d0202149d286d1039e21ac123818d146d091e1dd94a70176042412341cf832e00045f88501004a0a3c12c8465193e1a041ed835f075a008c201869319920114064810904a10026147810507b60022082c28f04b2008c08280c703fa4f6425d83711d6a0eec2164009832e000417785b30a420024a8d8959062628544f38817141d002616082dd051e065c00082ef0a0216cc290951b09760d7c3008959036e06e469786730ace228c0e7800885bb065c1d680250a020af418b8daa8583065c00082ef0b661484235951b05ba0b043da872b0bae4cfc428886085bb19dc4ac82dd0626178450f42dd8bea1f34395835b05ba0d62175d12305d60732160c56705810a3e0cb800105de0a3c17982fb246d0bce011819700022fc401285010aea0eb417942fb85f60bbc0cb800108de10d414785b50bae5b24424849b03050bee17d8501032e00042ba83ad00462fc41778025061a25fc4a8846d1d4e07640c98286861b065c00080250a0215d41d6802317e20c34179c2f305390c36290819700022fc4237830d08da28ac33b882124e62e7a186c19700020a3c2908bf108de19cc153846d13da20849398b5885f7065c00082ef07860fb217ac0d304410a3e2378435051e029c1f54263832e000413196f0851f0a3c011819700022fc417780250a0215d41d683ed07b20bce0ec8ea708d90a3e0cb846f081e100c11283bb1e95098e14381088443159c9329350804714046a285a3084e098c0cb862100022fc411282ef04b20eb42ba850905ea5b7499b9511108e111442080150216008c16b94cf0c4611bc143827f096e0bcca538289051e0bec11083cd05fb0f147da42fb9f5a410c81c8f1d20750886147820504421bb437492b305f6106417e8e8f1ce63c7474642fd8efe1d0c4db903d001e0dfc1c890811f6a424c0cf83a509450bee84f90a52a924242110d3f904420154748428f86f6083c36c86dd249e4acc17d828f27f23bfc78295491de10a3e1bd828f1d550bee10786d9249e37dcb0c828f99423f2c47290de84c7168c21385011a8a065c0008bf105de0eb42ba828f05ea4cdca8888471082008c0d8827904c50bd632a83ed075e37c49a6428f832e000417784270a02351414795110caa4372147c24d06d5065e201840d004a140414783ad0a762d9416a81971a8a0f9408482ff1bae0324349846c85e70d54178c3db076d0bbe1f482ef000a5bc2177cb770211041621a8105193d0b7624f833d17760c4c50342c18ce6162a15dc2c1077e0ee476e8e631daa055411182bb0a750b062028b64857708941e38e8a857313fc1fb40c381860fb208fc4bd023d09d695292a2832f088c31e819702c201b20e2c161038a0efc13041c5838a097c130c0011051097e14380cc838b000431e945f05fd06ee50d82bb0376097c05c41bb81ce09845f98a1b038a2f9c33b82b90e4a1ca438787c503765bf4134c52104a5071615d898914362fcc33b82b90e4a1ca4360870f0f8a06ec12981c505c2)) (q (ReplayFast.packedGroup 6 0x454770811f1cca3aec2c18e8d0ec61b7495986ef07723b9208ace8d015659641b7811f0156029408a86e10e6e0d3426993eb023e39941cc8179083e046a08fc11f077e3b8208fce8d0156029475d823f1dda0f2436e92b3077651e4772411b9dde048c7bd8ee681573a34055858100023bb475d817d050e0efc77080430776393477240ab9d1a14ec11280ab1dc2046c7678ebb1d461294370873700463bbc021838c82370c0cb78411589e6306caa78e6481570efc1dc8e65022a3bb2018c031255a0714b6640318cfe009440d80ab0bae1754b938025103600c42618b65169102ae0b08590806300045a4800107ba009471885cd07ca0efcb1196ab01e100566728e130f2e337a006d089001a0efc7a0400d823e029400f8e8d0772423484284ed0a86005455e950509a2423c316839321064ec484394d9082616543ab800d0f32148c2e04015a11a0ee4842808b003e3a3401880a70246397400a811b210e1a7c35a810f082a02ac0378130823f0ee4004908f211a13d499281230a06007c7468031014e421400a83630116150c84382b7047a142481c903d040a491a00ad08d210a3d040458425024232bc08f8471014a51bc00a840b04462ee2090cf41210a022c3ad86a7113a415208fc3ab0786092c476411b8a86022c1b1803124c253641d58caf210e0f0c238842504964cdc841906700ae0824a144115878e3b92052c0a5024604848df811b230a0b5408a40a5823e029c14380a4824344f41dc91cb023e007c77591d7107e422a08fc1071f05046e93a8213020f0efc08391be822b0dbc47b91d72116436420487390dc6129489e410b800a5cca083d1d709ee0dbc08a91d911ee042c95a8106822b04540918cd72115045689e80052116475c27b836f022a134c09b941e822b0dbc08a86e10e6e30d48e78f7b23a1045613b83c918e63baa085c3bb239653348eb4107986a422a080c1a5061e0bda07ac0011a1903ae0ce84210266132a06dc3dd29bd021627e8144801f05340a7800e80eb4e240ea818b01c6028c9f3400596ee036c0758023010a01d41f3800502fa5a0412b40eb810a036c1f396810201036e31e808480eb2ddc08a83e7282e01d41f480e707ce342407a807680eb036c1f3852700ea11b43c387c50e1e1b041f480e7022a505cadb8077086e59c41528c59161e56c403c8b0080eb04542b883e901ce0f9ca0b8085000a03ac06d815500ee081c03a96710bae3ee206dc8f528f902165bb83e901ce036c042811502fa0f9c66d83df1656159c55685290b5a4ccc4d840db810a05f40858ab301b62782042c3e7020e06b4042810b822a126c2b8410791ea0f9c08387c31c3d041e08a857107d2039c47a83e727221c943e2849b162e086c5a6410580e6337a081c4712d72164c2478a4882030014128800516ee2c2204fc09f2861037629285290955035e27381908187416423740c184b612aa05bc4f9254502b60858216814711f408d409ba7b656a2042c3e92ce240da03cc1f102a20372026cde103d6001402f92f110b500b685e821921390016002884b07ce00b405b8081044a040c00283e901d60c0c14080e700f20da40268cdf19ca01dc29281e71ed2587c830404d820600b404080b705020f9c181802507d2039c080829700ce01346068679072e4eb40a5812b0de635bc40a857f17460f0203cc103005a020414083e7060600941f480e702020a5c033836f085615c4a0b8077009a303433c84b9072e57843c3814b0e921bcc1cf8815062e14949848e6680ef582c7528ce4805b082c0408101020e019c1f483e7014600b409087fd0136052c9729671018230340268397054a0cb2016c0810416040c083802d102606ba016c0b70c7a0204056802d077201e41058077196e0f9c0818084815b082c016808100f2573c1dc8077196e040c82c82c5050e0f9c05b863d1609028e1f380a308de040c016865f0102028c10680ad000a02dc75b83b9044a03ac207837320b236c49fb88dc815b020401683b907ce082c11281030202041c09087fd0136293421280ac814700b41dc8081044a040c526402d816e020403b807902060404083800507be082c1e0802d0892185423c851d0a0e117a016c3df0782028c224802d0242236a05bc08100ee01e40818107000a0fa432f82d5050e35840738571016e175c41295cf1b4e15fc31340b787ce030c23780b6819b226c51b40b78102040c14383df07ce030c05b8077000a0fa464f838b2c4259c481b81ad092e3ee2061c08100f2040c1438c6301ae030c0c480cc81af318c0818287086a03361f383eb07d259c47dd9037093606b2061cc6302060a1c05b80c307ce00940408103000a019c1f480cd07ae33b466d8ccd102a19dc7c796210de659c47dd814b0336289a066c005283d030e631808102060a1c03b837707ce0f7ca6f92810562052c061913b00ce0fa411381ad009a51f4a0540c3a82e019c1f48ced19b63334a05937f2a4102de040807902061414223924c810b00141f480eb084606aa032c53b044a140415b851717e25d74042800900460554b788287077e01141dd80bb0c52190416b86d700ca169431081cd26065d6cac784cd0a8608a48f24085850e517c011826108fa517c01180090a0214842ba808500ce0014769862900923e44065840f0bae071a042c0232de1) (q (ReplayFast.packedGroup 6 0x7860ec83d4822f09040f04047808e045a145c4d7061908f627c932907fa4d2a0c3c28b10a9052e18081e282872014b7b400d801a4202051cdd7014502be0a58143047a5114b66830302fa09fc6eb8287014e0a7c150834f015e0a3c60e93c9064258cc0c342a18632050a0a5c53b0546052c0be827f050e00c41f282fd05425c341a894a685fb0a8c0be8143050e00c417e827f075a529c785808286a30eec9a2831485fb0eb40be8143004609fc14394a72aae0c6214fc14b053e12aa151d38b02f9050e0a582a3028507161d6827a82870bf411e81430012229c03f806c82870bf411e81c5069e050c11e83e50531050e0a1823c869f0a7c0a5434b8c5e02aa0a1c14302a90bf60a5829f015e08f20a5c14b047a0bf41f2819685fb052c11e82fd0696066a17ec14b02fa0bc6143849b019606920a5c2a906a228e41a7814b047a0bf455f82f12d9a12ac0e789bb158601bcb149639156a0cfc8148ab685e30d3c0a582fd157e12ac0e794390f0e1f14360852100f62ad44dd8ac32c7223ec19f82f118ee2ada1a8c34f02960bf424d8abe869f08f41a5c1c510310bf61f2823c82972b14151814a85e322d40e842c381720abc0e640fd81fa01620b6c1ab02da0b0a177c56729c503be1e6837b05f902f618b80ef000a101c03782ee805f0aa41784025804a02f2002c005005d00560028014869300145ff4163800a058a1a3c00507e90d060028920856b009415a4019800a006219dc00508b50cde012847683f700140fd4335800a1212198c005087d0cb60028458865700141a74325800a0d8218ac00508b90c3601283b28603001419d4187800a061a0cac00503290a6e002829a846f001411b42fb800a546a0a0c0250281060e002818285ef00143c14093800a024a179c00510e50bc6002899685df001485942eb800a196a174c00506490b760028fa683db00140f642db800a1c3216bc0250b410b360128a2c858b009465b42c1800a3b4a15bc0051091038601280e08563001478c4147804a051a152c00506d50a660028be0852f0014700428f800a3792142c0051c510a060028cfc84ef0014a624275800a53d2138c0051221099e002897884c7009446b4261800a267212cc0050b69095e00284da8497009440e4247800a5b5a11ec0050a1508ee00282da8453001445b4223800a34ba10dc0052c0d086600295f4842f00943204213800a48da0b6c02502d90836002928e82b700940ad420b800a0fb2100c0050401081e0028906840b001448741ef800a1f9a0f3c0050fc501f6002807c83ab001449541d1800a24da0e7c005125907360028914839300144a541c7800a23f20d7c005126106b600289028357009427441a7800a258a0d2c0051231067e0028942833700144b54197800a25920c6c00512b9062e002890483030014489417f800a24d20bdc005131505e6002893a82c300144b0415d800a23fa0acc00512d1053e002890c829b0014484414b800a25020a4c00512e9051600289a0826f00144924133800a23e2098c00512e504a60028970824300144cf411d800a259a08dc0051215046613a8d5c82072b5c51e849515bd020e0818af30b262bba02ed06504823b2a015c9a31e263672005c02b000a020c005824f023201f402f805d023a04a408d405d80160174002808302620e0c09041318016001408c807d00be020c127802b02530efcb104121800a046403e805f0106002c127802b000a16d416a801f0196060c1df819f260d0476002808300160e0c08c807d00b6017c127802b053a069c328808f04ce4c9c00f961712f20abc53c411b80ba002a08cc00b008a0172005c84b023a046c26180050016046403285b48017096428b937311864f44005411d9096292c015811b023a130c002928f04b20eb41e083db076e305c23a811f881e33ca08ec4c3000a019c022884b023214842808629037234bc8bb81b6823700ac0aa411989860014769804510964dcc417405d85aa0a34015c05d0056014416a834a80bb0024425402b80a251841e084bb001216440158005251e017408c82990c32294a08cc051050d0176028802b07b6017414088c714a501761d0800928c200140418225109e01742da810fa29641848b890fd0ff23da202ec0e7000a019c29286171f2a25545878b2f03de0472028c3bb251200246f0802b0976518401280510902195c32c960116f6147a028c0050012212c16a8303097a4a2425a805b00ba0114083802b28c2535c25d80830b660f941ed811b0cc22474112800500ce09fca8d82670662014442492372bea0b1c33581190d3a10f416d85ef2c0d014609280510b6e04d40cf810f2c4a0a1208dc0050012212c16a94611da64a3c0c880cb2b2616d409280e70236119421f85250629046e16a80091f420c52083c02b097a0014769928f049a041c94483bb274a3edc25a4107800a12eca30928f06aa4eac08d402b800a3b4c213951106aa0024002808304a60b541818ed3084e544425e817b0976518411285b305a25d24ba9802b0ac60d2c1dd83e5023e048408381230252335cab54129a37242048e085430b065212090c005133225e41918a78823f16dc77c89988057109ca3080051da612c4015805b2a7a0f0208dc3c10a920bc205ec0bd07623a9a00fc01f283d045600293ee81573bb405580a509da) (ReplayFast.packedGroup 6 0x45d4033906322da4c948b8809f072645541dc80ed22be459c020911f059e094c14380948083104c60d811311421b6201fc00100ce007c1b78395281245b48b88009101645d48b3841720c60004020401f8002007c199914d007e45c4011907520c601061d4853a807f0ccc0018c80803f45b400f8fe700063b24898816520c6090401f917103520e4c8aa83bf1ed6045c075819d22ce45d4056812e807f000400196f0803f44c40018ec9229a32048b8800920ea418c120834c800745b400180e5003d000e04082251fce45c4831803f29460ccc001401f80061ce43718fe7229a418c00f800922ea31cc265401fa0c63f9c020917118e60852001d14d1fce4a1c8ba800922e2090c44640018002000c143400180a60f940008081003d014e00183e507ba0c0c000825f10320a1c0ef817d1c660d9c3388ad9138e38140bc403d860659a2018c2bf0631007e165817d00d2041426f4003800202041f2803d0062007c1df80030046014c3844031803e00f41df800307ca014c2ff401f837a00f42c7858d077e000c011800114120eb40308063027e529c00f82df2aae0cbc21e8a7b0be1007e031803d0006008c1d6813f294e0c6c00080af00c2103c018804b000e59b41678f0b07ca11b4222859b003e020a031c03d00c6000a030c003007a0184031c3e500c5018600080af081e0efc67940538002018c057403d877e01b4001800107ca0f7401e83190e96014c16782d10886049c11b4053989a321a01ec00300020f9418180ab007a05f400a403d80da0004001831907ca00c40658053007a063c030406d87ca11bc03680930002000c23683bf0632021c2288c4d05a21102043c001045d01b61df83e508de000c00081ff063211b401883bb0196032401e806121ba57bc162838504c5018654889af062a0aa43cb403d8776000400183bf06061604255803d01560294b1580871d020e54ab340538d6628ea01ec3dd0062029c00082851476556401e806d0206034c029806080db00045df80ae803f01c418a4003877e01b2000c08b01e20efc00083e5000608942c08de108de1c145da8097003d000e00082550116000c1df804b081e0004a2282250c4a0f94065884b02160b540588705176a007c31c84ac8163042c0ca966d2d61000e207808b000203c40018de1077e319c404808b077608941a68453226a0b8c8a2400381e2000c045820d077e38c400083e5288a4a2426182c108da3784b0080bd0ade026c21390dd0a0e06ac06582010776035c25a4003811603c4058800101b6103c00182250b020efc1398705074e025c8de40b181160004a228045041a378410b409babd211b2045c0f1050e0f9426180bd09860c0c14383e500290186053803100c22c7c1f1403d87764d12001c003007a0efc04540978c66247a045c0010b02089404d809701621cc4045803d016a0214a2f821f205d02d600082250136025c0588a5103420292058c287000202c41f280bd22b902c61dc803c812f00047b483e5012d026e14383e50002043a01ec0f5000200f404d90bb016a08941f280f10c4a02c207ac0b50002026c11280a501ea1e9c37183c907ca043e05e906081eb160445940b5807a000484c91f9044a0f4c00091f929ae160437783bb23cd026e01e8001044a16041dd809b23f2479c2ef9098813700f406580c90002089404d90bb069a107c20e8411205e48c40c49224813700042c0809b0aba18cc052409b800200f411287a70dc60f243d187990f4a1cdc3cf924f07ca032c1dd9417288a00c407890410136042c02382cf05aa1c144c890a3005a103c8358a91124e04e4441409b8136227c3d8403d850e00f41f280bd016a1604000822522e245742a18dd120c102d61f28001017a3da201ec287007902c61a6809b881e11bc8f9403d813600041f282250b0202f47b4914b007a043c830884f069a233407a926f22e60b5409e8a28813700041f29171012f0a1c05e408d812e0d1a01dc069011a02d404d803b050e130c10593db224a01141dd829f0031026e05a808d00d20444005919707ca229c892809b01610446046907100d202d4005861f232e0f941ed95a9231614844539125044a433c0aa8465073e1d1c3a787730d8e044414486be82230864109821b02d60fe4a1a40b18c7a0d0204dd0710c3e433c112828901361afc8c5403ba0e20444892817d219e08947b7803b22fe465415c95b926721b6436e918d249e02c4baf91052316106c42741118c4a01641dd918d232a0b8c8bf40b5811a01a48929193232a160c838823f0986094c05c408d80d601a2044c62d011101ae072884a80d33b74745808d00d23b7c05a8e63007601ac76883b91af6328476a40b580d60efc768408d80d63b4404683bf1cc5023604683c71da9023603583b91da10226210823c80d73a2c6a7806b06de10742088edf02aa3b5c1518f7b022101ae1b78e8b1da2335c02c406985460fc2007c56901a207dc8f181431b0e5d940c387850f1e01a403586f725aa4bbc2a28089001e023405a8856801f09140ee8dbf001e1bb205ac0d102ea05cc05a41bf8a4a19cc0df87b50f9a17f20dfc6b10d8e16bc0df93f2810f239c006401b8036021a15dc0072cb50a8e01182ba8517133c14542a1803610c200ec01d1e450a7e16380ae851f14ec1754249808a09220f2c06703c9)))) (q (q (ReplayFast.packedGroup 6 0x236048811b011a04cc2478495029e004c0c04091838e036c06381810cda02ec0ae856908e2023409981e703de02740a782fb01e20d0c9c8935b0d961ca439085570aaa1d3437b871507b6062c06a939f274209740489497273606b4301822d0b320ca204ec0c7013a0602063c08d0266004c0f6814f01b602ec0ae8569219a03c4b1340bb81760604009814f011a04ccb658499040d02ee06d809d029e0f6c0c585670cda4334063814d0176178430481c303821d843bb844e818f02740a7808d026608e424e8206817754ec0d6409d811a126c099408da716071a01ec00705b100c6292866d046a0c743238727131e5582010c2a70ad21ecc134858a8027023401096cb08d6004c31e80090d0218ec30793ab2c2e0d549d283db01d2041c13f8a530782529c05d80c902b60a74417825503a600f404e813b2d0a0b54018409d8bd60ad2046c0210c7a00249d280c7020e077c12a80dd00aa05d419e80a480431a0425f81cb0c76183cb0b8355274a03a40108a5307820a74a53402184fe004eb6586810c7a18ec9d285d50c1e03a409485e3002612fc0e5813d28fa118c010815280274e94340863b0c1e03a42f183db2d96031c25e808d19920f04009809d0279023631e85d50d0218ec307812901d2173c9d2961706aa5b2c0638275054a023430684f1021e0494a3e8152802733241e08013013a0332094c1292d961a0416683b50fe504a60be812882a7039c4eb8b390392040c0df41178a56037207dc339130d024ea3e8f130f76045c0dc856904460344153830305f626a49d280fb05220974a4b8153014e024c0bb89fb18160d0c9af40fb85f615a406882a70df21bdc35787ab0b5e03eca718067136a12820a9c27d28f9024e2b480d1054e08ac07c86a90d5e1bdc3d9829329c60b9c5ce84951751022e08e81190126022c5df80ed0f8d051631986310039013e0278c6a816b09ac3f04021a1860082043c24d034206a405a8145010e054c1d183db17c5054e043814500de0c0c187830709562ea40a98be327b62e24134917682a705140a995ad180102d61268165035206840d58797016906ae0f883131d4a0d6a0d4c1a103fa09340498181146a07d41ed8a190f5a034c17783a314461ecc18183090d5e45ac50180f90bde029ca4a8d92834309349c5816a833b11940da805281bb037405c400180020d22032c00100c9058e0008162831f00040dd40b9800202e200cc00100310626000833a81cf00040734187800210da0c1c00103f505d6000833482e70004196416b80020caa0b2c001064d050e0008324827f0004b78413d80020a6a09cc001030504de00082f6825f0004405402f800200ba094c001051d049e0008bb88243000416e411d80020ada08cc001056100a60008028822f00040db4113800218a2088c00104c1043e0008258821b000412b41058002089a081c001048d03f6000823a81eb000411440f180020862076c00114f103ae000821281b7000410240d7800227ba067c00116d5030e0008b78818300044ff40bd80022e1205bc001025102d600081208163000408e40ad80022e0204fc00114c5025e0008b5a812b00045d24093800228ca045c001174d02260008b86810f0004609406380022df201cc84b0072021c031801f22e60efc7b4804f01123f92031c039010e0efc031801f009e022c257808901f9022e01c84f307e20efc527923b0dba4acc031862d0f9e132434c4087ab66021a031c03907e20efc7b683b900c6007a043c3f1018100e682f906120a641942f984ef077e3cf4043905d084a007c31683b920b6022c7d795fd0072108408685c520a21edc99b92610365022e076884b2dd1021e83083bf1e7a414c83285f309de104c04382530866212c11b8e88810f41947d78a85263621c2041c62d1d9501b6000820a80af13dc95b87b080ab015400082ab055204da02ac0010585014e000853a807f015401f8053009d00fe000803f049a01b416a8aa300ad00fe02a803f008d01b602a803f000e011a02ac2d500aa042c311915722e601a41c7914e80d3000416a843305822a8c31e82bb00af11fc143832c80ab0b5462b801f009e3b2c0258007006a59b495186dd256601541de9161154649aa02ac88504c9013e027801f00ae015403485f900022a64000806902ae3b34405888480d34c943ed83b900c70f1c8b0405585aa517c00483f100aa3af41648ebf1ef61044761405580120fc402a834d072a018675f8f7b0822459202ac01f2b721b64004914b224a493c86282d300aa4034172911680af3db40049505151d013e00f8a4f0082013c01f8abd077213443168ca11ec608f4209915901864c14970966c80a70efc020c01f1ea63af401a862d008232848a240418742007c7a9862d1d7a00d401f84f50b66046487b83bb1ec24ca49a5823d0db21b7426384c9110a1cec9598ee30fea19cc92f844908f64374235813b097a111422a91430726078c02b837f019e088201fc40f086610a401f8d4f003e13d475e9147006a18b42ca85c90f7e1b8c05b403f885210cc207801f09ea0204112834d0de2451a00fc04122ea00fc764801f22da002444b8080808300fc7648081044a418c020917101ca3cec8a64041807e3b2400f916d02164554020838f2299010609581e4807f00fc8a683bf1ed6007c01f914d28be) (ReplayFast.packedGroup 6 0xae01589c7011a02e408689b909560c8c0eb80c4805702e4046802b0fca0f6c4e0402b9372004c4e68343005500feb7b878b004100a6014803f008e27b2014c03f0092273c027803f011a00a4009804113e501261858049007e273c24e89a70fee12444f54049802627cc01fc029007e0154009819b0cde2e2201fc0470052012402c849500ba00a401f866f161e06645324059805200fc02c803f0052076c15781f10cf619bc9b0809080bb0c2c24e830b005200fc24880598cde2c3c53287f716fd00fe0cf803f061612740d287f70922069a01fc15900b2069402e8869007d017602c8495034901660cc819e80ab00a40238049809219bc0cb40499706011e023804880830d0c3f28060807f058411c81a6805300a40448013008e02b2014c029013e031c02e8029013e039c18584910fee018a014c0d70052025c18396110e4a1b0405880bf017900a60148041015a0d0c01f849d061500fe06b80b100de02f41898d6900b20552014c029062e00fa024c055009101861ed89e680bb0104056405988ca030a024c0411711011e024824d008e2992024c24d009201644d3804900b2273c06b80f12aee15ac19e830313c612cc4f24059862615ac1268047013d0156020811d111227ca024c041033609340d2804789325b2c18540418082067c1788041808e02f40208029007e15ac333830303720cfc5b18b0f057a09b440187230281011e0238041092e22241858199139d011e15780f1062600a401f8d5f2c7207cc3c3833f01861b0438787c502c601e4ad880968083126c532809f055e22244d34029844a00fc02080470a5200a40cb80af011a07c418783db0d7a0632023c041007e14a403880af00a603ca020c029015a004c0448671007e02c403880af01ae0c3c1ed87fb019d00a601f80af005208cc05e4029815e00fc020830b008e12640144047861e5c02014c9a7007e02bc04089cf011a01c476280cb005206c2020c0410ad6011c01f830f0092013e0cc89a6809300fc18789ce808f00fc24d8047061e5b2c4f94047815e0104207803f25521ca4357849b003e07e405d8529015213842b281df00ae00bc45387d68083067c0cc81a509365b2c0cd403f808228e401f8abf00262b1455081cf01723c4c1ed8ab715720cfc3f24041839e07a405c803f157e004c562866d015e4e441ed9361157100fe05784ab111226ea01cc155000e0162018c02f0a422a8c1e08a8b07420102017c0e500fe008c09f401181263712003c02f0022001c087808f02fa005c0248254805f001c0088187021e05f400b93250012048412580e301be59b408a8147020600c4743806f021209dc1824007805e001c12880288063005c43582d708d500be0038195022a212c004820d04fe00bc0e282a1024e3712017c00905b209fc143938b06020922003c0290022005c095830305aa0c5c13f82871bae029c1df80072cda00bc0338623032a045416082f30a0e016c31e83bb029605c40188bbf01e203f409c811d02a205140d1403183221004145880f294d00be0148317005e2efc143800705f60b54008812b04aa148431e8031011a08c41e58e49011a0abc0604031807200fc023814904ce00c405b404780de0abc07680aa807f0254157813080730c0c0a881690d821b1439287cb00f604644cc92d2805f0a1c0038029062e004409580eb01e203f409c80d904aa1b1429087cb00f500a600880af00522efc029803902220434040802f07e205e40d79639067a0a0412681cc805f004401c802905aa0a1c00380550c7a04dc14c849b005d00a60088039022219dc0958013026e014c08b810d010209c401480731e3e0d2c0b740298022044405781170256043418f808100a6004c01c81d108ca00a412593890502032201cc2a9055e02e2008c011007e212c008803f07e2096c06e8038807f004402382d5003e00fc98f90651d6e00e424482cf0772414482d82090b2e0d8c2a1871b0a2240d2023c03f0022042c0348c668073004401c884b007e418201cc01120c200fc1f880392a0a452c030834c807300e48b98f3b229501060c7817b179219ec17a4011a64a0044023805d00820274027405da64a007c004931f007e020c442812f0131010602383bb264a007c0048087007e01048998ecb00ba0ab48b04041a64a002400f804707760104043d05720ca416c20e815f2b3d011e99280110012188c4538195022a0894468805b0e16011c4338aa3050e09343e140478022229c0008225022a01b41e19325003e00244de80470d42103c09a82650b2a18b42e487b70f7e1ee493086e325664bfc1088c9520b6411c1dd8287003500460048aa3010e0042041c01f2dda020c98f824101ab18b40ab401181aa12f4992801101b600fc084812718d60a1c13f93b128ca14642ec845703c1036e06a801300122a8c9928099025e067444284a71675026600493251d9a010463540118022002406a801f264a59b409f803f059e3a2482b90651e9e026206ac01f00124c940098623114e065408a8225041a1c2c1d680d510f2103c132862d01f60be415e82a104f633d413f83d681ab2a8c04340c591125b0cabb83030f760c440808343067a031425989be819b01c4039808c81930294b2b80dc805300a402a849d026d031e0cc80e6817701c407b409d83d601b2048c3db16d9)) (q (ReplayFast.packedGroup 6 0x19ec01f92e70052159c10e40018016000402980050005002e000800b0002014c00b4003800600c2002c08100030034032800d005e0004003800504a20b3c01580230022009c44c8042800b00341d681270a420014311800105b20acc0ca8dd70146003c6e2802d00b500360068001000e2354031400d8002001c08588d500c10016000800700890006000806505c20c5c000802f003603bc14385210c7a007416f82b3005a016c5c89473101a0014006401d808e00cc00f969711c2007200dcd810003000412a4005819610e2000c001050e0b0413f93c1077e0182000c00128c20a1c160827f27820144012400191aa005c17082872512017c00080590036019c024854d000a007642c84c900ad006e31e83170b0618b49c5808a802f005c46a8068802f2354020806a801b02ac006801b003a00dc2ca8859002d00b6144803a80030004016406b8002319a034c0010911019e000889e80c700041cd406180021c1202ec289021d00a69ed802880b72efc01440598002560a02ac0011645013e9e78028809b038c014404b81be00a2024c0012131011e0009056808b000482f40438002425a01ec00120a900d6000905280670004832403180023a62015c0011d2d009e00090688047000485c401d8002421a00dc001211d005e000908c801b00040064011800242da002cd2b000300040ef8004800300040294005800200aa001c0cd0055000601882250002009c18b8003069a103c008801f00324e2c02280231926001400b8dba8023000411283c90dc21cdc1a6840f0086009c00883950036008c00e838d245d007600382828037000c56a88ef02ce5aa491240018036004400180271df600d4112820f0dbe1e64000917d008a008c8fe801d009600f400391c1016641ca013c2250002000c00e82d5004e00cc023804b007a001c1a6840f1b763c42023c01d050e001c0018027062e00647624033803a009c0088003000e3bda013c01d05aa0004019803d0096009c1128011069a001c05940338022007414380e7000e009c1128317069a103c2ff82af0242043c0c4824b00260b6a013c225006a592436f8799003a0b540088001000e006c025803d077602cc013863923d60fec6504027800245e48e18d250ca5006e008801d050e001c16a8317237a18f400d8e4102d5007600082df0046011200dc63d0035000600083bf003a00040178003004e007416782fe804f0fc4015401d800200460178044800300041128038800300ac0238521056600c416782d1062e004400080e70cf600cc0c181870ac20412008c04700620424000c031062e00445df9473050e0b44167938b153a0844370877f0006000425b8013101a0d341dd8441003a009a023c04500550046008803980a600e2019d665006500460088317059e0b441598047008a148401d9696808f004418b822505a20acc0228521007600ca022c00304a900ee07880eb01fa19dc2b0401180060044018c00304a1009e1a691c323823e6cb8f401d84ce10e4430806f06890046013802a8017045c088400580063a0cb06801c8007002c01780110026001400181151096517c02d847f0242006e55181728017000c0038005022a016c09085ff000a000c08a8c730056004402d812107b6002c3128013000e094c0188007023d00460028011005e212c1818189002900460028003000e0454312805b024231cc00f806d000245247b3801b0ff243ea002c003000e31cc015811500be0014009800b271621e4008840f049e0d34042828704220efc36c924f0066507c01d82891e8500ee720811c80670d3400f914f0c7233d2008c003022a212c63980050016049c1d68195041a019c43c840f069a00ec0078011177e3712007c2a1098252a2002c003022a017c02d800718e600ac9c5887900da4f6c002824f050e0efc0248192800b4f6c207806b050e064c14f8cf28007003c639806708fe001400c83030666000a00cc0e7030e04140c1852510bd000e073800300320ba403b40198026002c0b9969701a9001646a804718e6001400c800b08860104019828901fe0112019c1850dc21cdc98394d700664a1c905838f2459011607a9620803301b49ed8041050e01141dd801900930a7cb104047841a0b04002938b06020104012800b0a0e011c235826f00fa016c25a8049177e4ffc05a81910af65a8cb2683368093056c007847f04fe1ebc16f4047800a003c020802507b6002c9c5830108fe1194220826f00fa12d405086d705bd0096237846d00da07fc1c0826f00da0834160815b004a038404d816c808337841434033ab1e31bc7a1400f90960016639802b049e0b84639802b049e00bc29082030012002c020804d00da4f6c014804700ca039c6ef8143021e0014019800e808f00242808113008a0a32020cc730056093c0aa403983be00ae01c84ab008200ac0298117008e075403a82810149011e25580390082045c0298285014900ae01584ab062607c405c80af1d4a582a020c4ab005619bc05c4039849a00e41818013005602e418c8041148615ac0e64041860602e402380132d962b84096804110de2b2c31e82d5024501060099690807300ac05c8039095601040e696f70f1e1cac41140418072010405c80478ad65b2c24c817e808300ac18984aa8073004c0158a432d962b84096887f0071) (q (ReplayFast.packedGroup 3 0x484014804d001200bc978805480130004084400780020014001831726e20062002c003062e000400f8303002a004c0b986330079000e14a8003000e0554000947d075a0012003c0450007000414a8003006a061c08280e70cf6001c0048521075a00140c18f870ac10016000805d0242013c0ec804b098209e2001c00101ce0a5c1578001052a14840018d09052e0024003802f01ce5a5c6ff8465000a00a410e83310f5a159c069851b13b1001600082950a42000c684802f0012001c07382972d2e37fc093801303ea51f433d9447004203443da86af05da1cac07c85af09c6029c2168ccd2b35000e000829701ce) (ReplayFast.packedGroup 0 0x1c80010006001402e8007049e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34765 : (runProg 6 (evenMask 217) (s34765,get4 s34765 0) p34765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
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
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h46 h76 h82 h83 h88 h90 h94 h96 h100 h102 h104 h110 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34765 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4032,(R Z7119 u94 94),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4989 u76 76) u124 124),Z7773,(R (R Z810 u76 76) u96 96)⟩,⟨Z2115,(R Z5862 u124 124),Z2115,Z2115⟩,⟨Z3124,Z6566,Z3124,Z3124⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4302 u22 22),(R (R Z7238 u82 82) u94 94),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5171,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R Z2342 u110 110),Z6080,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3293 127),(R Z6743 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4738 u76 76),(R Z7412 u94 94),(R u104 Z386 104)⟩,⟨(R Z1393 u83 83),(R Z5314 u22 22),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u113 Z2569 113),(R Z6200 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3553,Z6850,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z646 79),(R Z4881 u124 124),(R Z7634 u94 94),(R u79 Z646 79)⟩,⟨Z1808,Z5503,Z1808,Z1808⟩,⟨Z2859,(R Z6368 u88 88),Z2859,Z2859⟩,⟨Z3749,(R (R Z6987 u44 44) u94 94),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4100 u76 76),Z7151,(R u65 Z27 65)⟩,⟨Z940,(R (R Z5045 u76 76) u124 124),(R (R Z7835 u44 44) u118 118),Z940⟩,⟨(R u46 Z2155 46),Z5960,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z3177,Z6618,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z238 65),Z4456,(R (R Z7260 u44 44) u82 82),(R u65 Z238 65)⟩,⟨Z1188,(R Z5193 u22 22),Z1188,Z1188⟩,⟨(R u46 (R Z2370 u38 38) 46),(R Z6106 u83 83),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,⟨Z3375,(R Z6767 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z447 65),Z4763,(R Z7500 u88 88),(R u65 Z447 65)⟩,⟨Z1457,(R Z5360 u22 22),Z1457,Z1457⟩,⟨Z2647,(R Z6232 u82 82),Z2647,Z2647⟩,⟨Z3614,Z6882,Z3614,Z3614⟩⟩,⟨⟨(R u46 Z691 46),(R Z4903 u124 124),(R Z7662 u44 44),(R u46 Z691 46)⟩,⟨Z1871,(R Z5648 u124 124),Z1871,Z1871⟩,⟨(R u113 Z2943 113),Z6411,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3813,(R Z7028 u44 44),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R (R Z7185 u82 82) u83 83),(R u1 Z44 1)⟩,⟨Z984,Z5068,Z984,Z984⟩,⟨(R Z2187 u110 110),(R Z6011 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3233 63),(R Z6680 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4634,(R (R Z7308 u83 83) u88 88),(R u102 Z288 102)⟩,⟨(R u90 Z1265 90),Z5219,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2509 49),Z6135,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R Z6798 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u90 Z502 90),Z4783,(R (R Z7521 u88 88) u94 94),(R u90 Z502 90)⟩,⟨Z1510,(R (R Z5406 u22 22) u124 124),Z1510,Z1510⟩,⟨(R u49 Z2705 49),(R (R Z6274 u44 44) u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3647,(R (R Z6906 u82 82) u94 94),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z737 15),(R Z4929 u76 76),(R (R Z7695 u94 94) u118 118),(R u15 Z737 15)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5817,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2986,Z6472,Z2986,Z2986⟩,⟨Z3854,(R (R Z7051 u82 82) u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4262 u22 22),(R (R Z7212 u82 82) u88 88),(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),Z5094,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2240,(R Z6047 u88 88),Z2240,Z2240⟩,⟨(R u127 Z3258 127),(R Z6717 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4696,(R (R Z7357 u44 44) u83 83),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5294,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,(R Z6829 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z557 79),Z4807,(R Z7545 u88 88),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5451,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6332 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3684,(R Z6949 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4951 u22 22) u76 76),(R Z7739 u118 118),(R u79 Z755 79)⟩,⟨(R u104 Z2064 104),Z5836,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3024 63),(R Z6530 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3898 u76 76),(R Z7089 u88 88),(R Z3898 u76 76),(R Z3898 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4040,(R Z7125 u94 94),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5000 u76 76) u124 124),(R (R Z7789 u44 44) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2133,Z5867,Z2133,Z2133⟩,⟨(R u63 Z3128 63),Z6579,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4308 u22 22) u124 124),(R (R (R Z7243 u44 44) u82 82) u94 94),(R u1 Z200 1)⟩,⟨Z1129,(R Z5176 u124 124),Z1129,Z1129⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨Z3318,(R (R Z6750 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z400 u88 88),(R Z4745 u76 76),(R Z7434 u94 94),(R Z400 u88 88)⟩,⟨(R u32 Z1401 32),(R Z5321 u22 22),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2594,(R Z6210 u82 82),Z2594,Z2594⟩,⟨Z3560,(R Z6858 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z657 79),Z4886,(R Z7642 u94 94),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R Z5508 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2883 u40 40),(R (R Z6382 u44 44) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3761,(R Z6996 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4112 u76 76),(R Z7164 u44 44),(R u65 Z31 65)⟩,⟨Z972,(R Z5050 u76 76),(R Z7842 u118 118),Z972⟩,⟨Z2166,(R Z5966 u83 83),Z2166,Z2166⟩,⟨(R u46 Z3189 46),(R Z6624 u118 118),(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨Z258,Z4468,(R (R Z7267 u44 44) u82 82),Z258⟩,⟨(R u32 Z1199 32),(R Z5202 u22 22),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6112,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R Z6776 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z455,Z4767,(R Z7504 u88 88),Z455⟩,⟨(R Z1470 u31 31),(R Z5392 u22 22),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u36 Z2666 36),(R Z6244 u83 83),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3618,Z6889,Z3618,Z3618⟩⟩,⟨⟨(R Z718 u94 94),(R Z4908 u76 76),(R Z7676 u118 118),(R Z718 u94 94)⟩,⟨(R Z1893 u38 38),(R Z5652 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6430 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,Z7035,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4188,(R (R Z7191 u82 82) u94 94),(R u65 Z65 65)⟩,⟨Z988,Z5072,Z988,Z988⟩,⟨Z2204,Z6026,Z2204,Z2204⟩,⟨(R u63 Z3244 63),(R Z6686 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4648,(R (R Z7317 u83 83) u88 88),(R u102 Z292 102)⟩,⟨Z1277,(R Z5245 u124 124),Z1277,Z1277⟩,⟨(R u49 Z2518 49),Z6146,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3446,(R (R Z6804 u88 88) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R Z507 u76 76),(R Z4791 u22 22),(R (R Z7526 u44 44) u88 88),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5411 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z6286 u83 83) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3654,(R (R Z6915 u82 82) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z743 79),(R Z4934 u76 76),(R (R Z7707 u44 44) u94 94),(R u79 Z743 79)⟩,⟨(R Z1998 u40 40),Z5822,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2990 u26 26),Z6483,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3862,(R (R Z7057 u83 83) u94 94),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z146,(R Z4284 u22 22),(R (R Z7222 u44 44) u82 82),Z146⟩,⟨Z1052,Z5119,Z1052,Z1052⟩,⟨(R (R Z2291 u76 76) u124 124),Z6054,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u127 Z3263 127),Z6723,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z349,Z4708,(R (R Z7368 u83 83) u118 118),Z349⟩,⟨Z1355,Z5298,Z1355,Z1355⟩,⟨(R u113 Z2540 113),(R Z6176 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3501,(R (R Z6834 u44 44) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z588 u44 44),(R Z4811 u124 124),(R Z7556 u88 88),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5484,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),Z6348,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3699,(R Z6956 u88 88),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z760 15),(R Z4959 u76 76),(R Z7746 u118 118),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5843,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3057 127),Z6539,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3976 u76 76),(R Z7094 u88 88),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u76 76),Z7134,(R u65 Z19 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5031 u76 76),(R Z7796 u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨(R u46 Z2141 46),(R Z5871 u124 124),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3153 127),(R Z6595 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4356,(R Z7248 u82 82),(R u1 Z213 1)⟩,⟨(R Z1153 u31 31),(R Z5185 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u46 Z2354 46),(R Z6095 u118 118),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3323,(R Z6755 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4749 u76 76) u124 124),Z7478,(R u1 Z423 1)⟩,⟨(R u32 Z1412 32),(R Z5326 u22 22),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2598 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z6869 u44 44),Z3578,Z3578⟩⟩,⟨⟨Z669,(R Z4892 u124 124),(R Z7647 u44 44),Z669⟩,⟨(R u36 Z1822 36),(R Z5630 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6395 u88 88) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3765,(R Z7007 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4126 u22 22),Z7171,(R u1 Z36 1)⟩,⟨Z976,(R (R Z5054 u76 76) u124 124),(R Z7852 u118 118),Z976⟩,⟨Z2176,Z5983,Z2176,Z2176⟩,⟨(R u46 Z3196 46),(R Z6654 u44 44),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4500,(R (R Z7281 u82 82) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1205 u22 22),(R (R Z5206 u22 22) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6122,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,Z6783,Z3399,Z3399⟩⟩,⟨⟨Z481,Z4772,(R (R Z7510 u88 88) u118 118),Z481⟩,⟨Z1493,(R Z5397 u22 22),Z1493,Z1493⟩,⟨Z2686,(R Z6255 u83 83),Z2686,Z2686⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4917 u76 76),(R Z7681 u44 44),(R (R Z722 u94 94) u110 110)⟩,⟨(R u102 Z1900 102),Z5689,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2961,Z6448,Z2961,Z2961⟩,⟨Z3830,(R Z7041 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4206,(R (R Z7202 u82 82) u88 88),(R Z87 u82 82)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R Z5081 u22 22),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2217,Z6032,Z2217,Z2217⟩,⟨(R u127 Z3250 127),Z6707,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4664,(R Z7335 u83 83),(R u15 Z308 15)⟩,⟨(R u90 Z1318 90),Z5257,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2527 113),(R Z6151 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,Z6819,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z518 15),(R Z4795 u22 22),(R (R Z7534 u44 44) u88 88),(R u15 Z518 15)⟩,⟨(R u32 Z1621 32),(R (R Z5415 u22 22) u124 124),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2745 113),(R Z6291 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R Z6926 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4939 u22 22) u76 76),(R (R Z7724 u44 44) u94 94),(R u79 Z747 79)⟩,⟨(R u104 Z2006 104),Z5827,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z3001 90),(R Z6494 u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3868,Z7070,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4292 u22 22),(R Z7228 u82 82),(R u36 Z160 36)⟩,⟨Z1063,(R Z5125 u124 124),Z1063,Z1063⟩,⟨Z2295,Z6063,Z2295,Z2295⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6730,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z365,(R Z4722 u124 124),(R (R Z7397 u83 83) u118 118),Z365⟩,⟨(R Z1366 u31 31),Z5304,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2544 49),(R Z6184 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,Z6839,Z3519,Z3519⟩⟩,⟨⟨Z618,Z4835,(R (R Z7564 u88 88) u118 118),Z618⟩,⟨(R Z1737 u38 38),Z5490,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6356 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,Z6973,Z3706,Z3706⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4964 u76 76) u124 124),Z7758,(R u32 (R u15 Z764 15) 32)⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨(R Z3068 u124 124),Z6548,(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨(R Z3988 u22 22),Z7109,(R Z3988 u22 22),(R Z3988 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4076 u76 76),(R Z7143 u118 118),(R u65 Z23 65)⟩,⟨Z922,(R Z5035 u76 76),(R Z7811 u44 44),Z922⟩,⟨Z2145,Z5955,Z2145,Z2145⟩,⟨(R u127 Z3164 127),Z6607,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4368,(R Z7254 u82 82),(R u65 Z227 65)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5189,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u46 Z2361 46),Z6100,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3352,(R Z6761 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z437 65),Z4753,(R Z7495 u88 88),(R u65 Z437 65)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5349 u22 22),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2623 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3598,(R Z6875 u44 44),Z3598,Z3598⟩⟩,⟨⟨Z683,(R Z4899 u124 124),Z7652,Z683⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5637,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u49 Z2927 49),(R Z6400 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3774,Z7015,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4144,(R (R (R Z7177 u82 82) u83 83) u94 94),(R u1 Z40 1)⟩,⟨Z980,Z5058,Z980,Z980⟩,⟨(R Z2183 u110 110),Z5995,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6668 u118 118),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u102 Z282 102),Z4512,(R (R Z7286 u44 44) u82 82),(R u102 Z282 102)⟩,⟨(R Z1259 u26 26),Z5214,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6130,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3418,(R Z6794 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z485 u26 26),Z4779,(R (R Z7516 u88 88) u94 94),(R Z485 u26 26)⟩,⟨(R Z1497 u94 94),(R (R Z5401 u22 22) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6263 u83 83),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3641,Z6900,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4921 u22 22) u76 76),(R Z7689 u94 94),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5704,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2971,Z6456,Z2971,Z2971⟩,⟨Z3845,(R Z7045 u82 82),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4246 u124 124),(R (R Z7206 u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1021 u83 83) u88 88),(R Z5085 u22 22),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2224,(R Z6038 u83 83),Z2224,Z2224⟩,⟨(R u127 Z3254 127),Z6713,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4680,(R (R Z7350 u83 83) u94 94),(R u79 Z331 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5288,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u113 Z2531 113),(R Z6163 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z6824 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z550 79),Z4800,(R Z7540 u88 88),(R u79 Z550 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5439,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2775 u22 22),Z6310,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3668,Z6945,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4946 u22 22) u76 76),(R Z7731 u94 94),(R u79 Z751 79)⟩,⟨Z2029,Z5831,Z2029,Z2029⟩,⟨(R u90 Z3011 90),(R Z6522 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3883,(R (R Z7084 u88 88) u94 94),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z179,(R Z4298 u22 22),(R (R Z7233 u44 44) u82 82),Z179⟩,⟨Z1074,Z5135,Z1074,Z1074⟩,⟨Z2338,Z6070,Z2338,Z2338⟩,⟨(R u63 Z3272 63),(R Z6737 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4733 u76 76),(R Z7405 u88 88),(R Z377 u40 40)⟩,⟨(R Z1388 u83 83),Z5309,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u49 Z2548 49),(R Z6194 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z6845,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z630 15),Z4848,(R Z7578 u94 94),(R u15 Z630 15)⟩,⟨(R u36 Z1770 36),Z5496,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2849 127),(R Z6363 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3742,Z6979,Z3742,Z3742⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4985 u76 76),(R Z7766 u118 118),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2108,Z5853,Z2108,Z2108⟩,⟨(R Z3094 u44 44),Z6559,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z4020,Z7115,Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R Z7120 u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4990 u76 76),(R Z7782 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2121,Z5863,Z2121,Z2121⟩,⟨(R u63 Z3125 63),Z6567,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4303 u22 22),(R (R Z7239 u82 82) u94 94),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5173,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2343 u110 110),(R Z6082 u44 44),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3298 127),(R Z6746 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4739 u76 76),(R Z7423 u94 94),(R u104 Z392 104)⟩,⟨Z1394,(R Z5315 u22 22),Z1394,Z1394⟩,⟨(R u113 Z2570 113),(R Z6202 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3555,(R Z6851 u44 44),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z647 79),Z4882,(R (R Z7638 u44 44) u94 94),(R u79 Z647 79)⟩,⟨Z1809,(R Z5504 u124 124),Z1809,Z1809⟩,⟨Z2872,(R Z6370 u88 88),Z2872,Z2872⟩,⟨Z3756,(R Z6989 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4104 u76 76),(R Z7158 u44 44),(R u65 Z28 65)⟩,⟨Z941,(R Z5046 u76 76),(R Z7836 u44 44),Z941⟩,⟨Z2156,(R Z5962 u82 82),Z2156,Z2156⟩,⟨(R u46 Z3183 46),Z6619,(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨(R u65 Z239 65),Z4458,(R Z7262 u82 82),(R u65 Z239 65)⟩,⟨(R u32 Z1190 32),(R Z5195 u22 22),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u46 (R Z2372 u38 38) 46),(R Z6107 u83 83),(R u46 (R Z2372 u38 38) 46),(R u46 (R Z2372 u38 38) 46)⟩,⟨Z3376,(R (R Z6768 u83 83) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z449 65),Z4764,(R (R Z7501 u88 88) u94 94),(R u65 Z449 65)⟩,⟨Z1464,(R (R Z5361 u22 22) u124 124),Z1464,Z1464⟩,⟨(R u36 Z2655 36),(R Z6234 u83 83),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3615,(R Z6883 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z692,(R Z4904 u76 76),(R Z7665 u118 118),Z692⟩,⟨Z1885,Z5649,Z1885,Z1885⟩,⟨(R u113 Z2946 113),Z6412,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3814,(R (R Z7029 u44 44) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4176,(R (R (R Z7186 u82 82) u83 83) u118 118),(R u1 Z45 1)⟩,⟨Z985,Z5069,Z985,Z985⟩,⟨(R Z2188 u110 110),(R Z6012 u44 44),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3235 63),(R (R Z6682 u44 44) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4636,(R (R (R Z7309 u83 83) u88 88) u94 94),(R u102 Z289 102)⟩,⟨(R u90 Z1267 90),(R Z5220 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2510 49),Z6136,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3436,(R Z6800 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z503,(R Z4784 u22 22),(R Z7522 u88 88),Z503⟩,⟨(R u32 Z1516 32),(R Z5407 u22 22),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2706 49),(R (R Z6275 u44 44) u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z6908 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z739 15),(R Z4930 u76 76),(R Z7696 u94 94),(R u15 Z739 15)⟩,⟨Z1977,Z5818,Z1977,Z1977⟩,⟨(R Z2987 u26 26),(R Z6474 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3858,(R Z7052 u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4264 u22 22),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),Z5099,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2241,(R Z6048 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3259 127),Z6719,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4700,(R (R Z7360 u83 83) u118 118),(R u79 Z343 79)⟩,⟨Z1341,Z5295,Z1341,Z1341⟩,⟨(R u113 Z2536 113),(R (R Z6171 u82 82) u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R Z6830 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z562 u76 76),Z4808,(R (R Z7552 u44 44) u88 88),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5452 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6338,Z2806,Z2806⟩,⟨Z3686,(R Z6951 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z757 79),(R Z4953 u76 76),Z7740,(R u79 Z757 79)⟩,⟨(R u104 Z2065 104),(R Z5837 u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3025 63),Z6535,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3973 u76 76),(R (R Z7090 u44 44) u88 88),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u124 124),(R (R Z7126 u94 94) u118 118),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5001 u76 76),(R Z7790 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2134,(R Z5868 u124 124),Z2134,Z2134⟩,⟨(R u63 Z3140 63),(R Z6583 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4310 u22 22),(R (R Z7245 u82 82) u94 94),(R u1 Z201 1)⟩,⟨Z1130,Z5177,Z1130,Z1130⟩,⟨(R u46 Z2349 46),Z6091,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3320,(R Z6752 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z406,(R Z4746 u76 76),(R (R Z7439 u44 44) u94 94),Z406⟩,⟨Z1403,(R Z5323 u22 22),Z1403,Z1403⟩,⟨(R u49 Z2595 49),(R Z6212 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,Z6860,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z658 79),Z4888,Z7643,(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),Z5597,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2884 u40 40),(R (R Z6384 u44 44) u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3762,Z6998,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4114 u76 76) u124 124),(R (R Z7165 u44 44) u118 118),(R u65 Z32 65)⟩,⟨Z973,(R Z5051 u76 76),(R (R Z7846 u44 44) u118 118),Z973⟩,⟨Z2170,(R Z5967 u83 83),Z2170,Z2170⟩,⟨Z3192,Z6626,Z3192,Z3192⟩⟩,⟨⟨(R Z269 u38 38),Z4484,(R (R Z7270 u82 82) u118 118),(R Z269 u38 38)⟩,⟨(R u32 Z1200 32),(R Z5203 u22 22),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6114 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3394,(R (R Z6777 u83 83) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z459,(R Z4768 u22 22),(R Z7506 u88 88),Z459⟩,⟨(R Z1471 u31 31),(R Z5393 u22 22),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u36 Z2667 36),(R Z6246 u83 83),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3619,(R Z6890 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R Z719 u110 110),(R Z4909 u76 76),Z7677,(R Z719 u110 110)⟩,⟨(R Z1894 u38 38),Z5683,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6432 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3826,(R Z7036 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4190 u22 22),(R Z7192 u82 82),(R u65 Z66 65)⟩,⟨Z989,(R Z5073 u22 22),Z989,Z989⟩,⟨(R Z2211 u44 44),Z6027,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6687 u44 44),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4652,(R (R Z7321 u83 83) u94 94),(R u102 Z293 102)⟩,⟨Z1280,Z5254,Z1280,Z1280⟩,⟨(R u49 Z2524 49),Z6147,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z6805 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z512,(R Z4792 u22 22),(R Z7528 u88 88),Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5412 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z6287 u83 83) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3656,(R Z6916 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4935 u76 76) u124 124),(R Z7709 u94 94),(R u79 Z744 79)⟩,⟨(R Z2001 u40 40),Z5823,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2991 u26 26),(R Z6487 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3863,(R Z7060 u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z152,(R Z4286 u22 22),(R Z7224 u82 82),Z152⟩,⟨Z1053,Z5122,Z1053,Z1053⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6056,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3265 63),Z6725,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z353,Z4712,(R Z7387 u83 83),Z353⟩,⟨Z1356,Z5300,Z1356,Z1356⟩,⟨Z2541,(R (R Z6178 u82 82) u88 88),Z2541,Z2541⟩,⟨Z3503,(R Z6836 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R Z589 u44 44),Z4812,(R (R Z7558 u44 44) u88 88),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5485,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6350 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,(R (R Z6957 u88 88) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4961 u76 76),Z7747,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u104 Z2076 104),Z5844,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3061 127),Z6540,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3980,(R Z7096 u94 94),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4058 u22 22) u76 76),(R Z7135 u118 118),(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z5032 u76 76),(R Z7803 u44 44),(R Z887 u22 22)⟩,⟨(R u46 Z2142 46),(R Z5872 u124 124),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3154 127),(R Z6596 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4360,(R Z7249 u82 82),(R u65 Z221 65)⟩,⟨(R Z1154 u31 31),Z5186,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u46 Z2355 46),(R Z6096 u118 118),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3324,(R Z6756 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z426 1),(R Z4750 u76 76),(R Z7489 u88 88),(R u1 Z426 1)⟩,⟨(R u32 Z1413 32),(R Z5340 u22 22),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2610 49),(R Z6222 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,Z6871,Z3579,Z3579⟩⟩,⟨⟨Z671,Z4894,Z7649,Z671⟩,⟨(R u36 Z1828 36),Z5631,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2912,(R (R Z6396 u88 88) u118 118),Z2912,Z2912⟩,⟨Z3769,Z7008,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4128 u22 22),(R Z7172 u118 118),(R u1 Z37 1)⟩,⟨Z977,(R Z5055 u76 76),Z977,Z977⟩,⟨Z2177,(R Z5987 u94 94),Z2177,Z2177⟩,⟨(R u46 Z3197 46),(R Z6656 u44 44),(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4504,(R Z7282 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,(R Z5207 u22 22),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6126 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3403,Z6787,Z3403,Z3403⟩⟩,⟨⟨(R Z482 u26 26),Z4776,(R Z7511 u88 88),(R Z482 u26 26)⟩,⟨(R Z1494 u94 94),(R Z5398 u22 22),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6256 u83 83),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3635,Z6895,Z3635,Z3635⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4918 u76 76),(R Z7685 u118 118),(R (R Z723 u94 94) u110 110)⟩,⟨(R u102 Z1905 102),Z5690,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,(R Z6451 u94 94),Z2965,Z2965⟩,⟨Z3831,(R (R Z7042 u82 82) u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z88,Z4222,(R (R Z7203 u82 82) u88 88),Z88⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R Z5082 u22 22),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2218,(R Z6034 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3251 127),(R Z6710 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4668 u124 124),(R (R Z7338 u44 44) u83 83),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),Z5285,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2528 113),(R Z6152 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3464,Z6820,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z519 15),(R Z4796 u22 22),(R Z7536 u88 88),(R u15 Z519 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5416 u22 22),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2750 u118 118),(R Z6292 u83 83),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3663,(R (R Z6930 u83 83) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4940 u22 22) u76 76),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u79 Z748 79)⟩,⟨(R u104 Z2009 104),Z5828,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3008,(R Z6495 u94 94),Z3008,Z3008⟩,⟨Z3875,(R Z7071 u94 94),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4294 u22 22),(R Z7229 u82 82),(R u36 Z161 36)⟩,⟨Z1070,Z5130,Z1070,Z1070⟩,⟨(R u46 Z2300 46),Z6064,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3269 63),(R Z6731 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z367,(R Z4724 u124 124),(R Z7399 u88 88),Z367⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨(R u49 Z2545 49),(R Z6186 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3521,Z6840,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z619 15),(R Z4836 u124 124),(R Z7565 u88 88),(R u15 Z619 15)⟩,⟨(R u102 Z1755 102),Z5491,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2841 127),(R (R Z6358 u88 88) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,Z6974,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z765 15),(R Z4965 u76 76),(R Z7760 u44 44),(R u15 Z765 15)⟩,⟨Z2104,(R Z5850 u124 124),Z2104,Z2104⟩,⟨Z3086,(R Z6551 u44 44),Z3086,Z3086⟩,⟨Z3992,Z7110,Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4092 u76 76),Z7144,(R u65 Z24 65)⟩,⟨Z935,(R Z5039 u76 76),Z7816,Z935⟩,⟨Z2146,Z5956,Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R Z6610 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4440,(R (R Z7255 u82 82) u118 118),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5190 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u46 Z2364 46),(R Z6102 u82 82),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3355,(R (R Z6762 u82 82) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z440 65),Z4756,(R (R Z7496 u44 44) u88 88),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5350 u22 22) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2632 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3601,(R (R Z6876 u44 44) u118 118),Z3601,Z3601⟩⟩,⟨⟨Z688,Z4900,(R Z7655 u44 44),Z688⟩,⟨(R (R u36 Z1841 36) u40 40),Z5643,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u49 Z2930 49),Z6402,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3794,(R Z7022 u44 44),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4160,(R (R Z7178 u82 82) u83 83),(R u1 Z41 1)⟩,⟨Z981,Z5061,Z981,Z981⟩,⟨(R Z2184 u110 110),Z5999,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z6670,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u102 Z283 102),Z4624,(R (R Z7290 u82 82) u118 118),(R u102 Z283 102)⟩,⟨(R Z1260 u26 26),Z5215,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u104 Z2497 104),Z6131,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3420,(R (R Z6795 u88 88) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u90 Z491 90),Z4780,(R (R (R Z7517 u44 44) u88 88) u94 94),(R u90 Z491 90)⟩,⟨Z1499,(R Z5402 u22 22),Z1499,Z1499⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6270 u83 83),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3642,(R (R Z6901 u82 82) u83 83),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z731 15),(R Z4922 u76 76),(R Z7691 u94 94),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5705 u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2976,Z6458,Z2976,Z2976⟩,⟨Z3847,(R Z7047 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4250,(R (R Z7207 u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5086 u22 22) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2236,(R Z6039 u83 83),Z2236,Z2236⟩,⟨(R u127 Z3255 127),(R Z6714 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4684,(R (R (R Z7351 u83 83) u94 94) u118 118),(R u79 Z334 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5289,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2532 113),(R Z6164 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z6826,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z551 79),Z4801,(R (R Z7541 u44 44) u88 88),(R u79 Z551 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5440,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6311,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3670,(R Z6946 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4948 u22 22) u76 76),Z7733,(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5832,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z3012 u124 124),(R (R Z6526 u94 94) u118 118),(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨Z3884,(R Z7085 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4299 u22 22),(R Z7235 u82 82),(R Z188 u76 76)⟩,⟨Z1075,(R Z5136 u124 124),Z1075,Z1075⟩,⟨Z2339,Z6071,Z2339,Z2339⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6738,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4734 u76 76),(R (R Z7406 u44 44) u88 88),(R Z378 u40 40)⟩,⟨(R Z1389 u83 83),(R Z5310 u124 124),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u49 Z2549 49),(R Z6195 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3545,(R Z6846 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z634 15),Z4877,(R Z7592 u44 44),(R u15 Z634 15)⟩,⟨(R u36 Z1771 36),(R Z5497 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2850 127),(R Z6364 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3745,(R Z6980 u118 118),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z786 79),(R Z4986 u76 76),Z7767,(R u79 Z786 79)⟩,⟨Z2109,Z5856,Z2109,Z2109⟩,⟨(R Z3095 u44 44),(R Z6562 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z4024,(R Z7116 u118 118),Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,(R Z7122 u94 94),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4998 u76 76),Z7784,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2130,(R Z5864 u124 124),Z2130,Z2130⟩,⟨(R u63 Z3126 63),Z6568,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4304 u22 22),(R (R Z7240 u82 82) u94 94),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5174,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2344 u110 110),(R Z6083 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6747,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4743 u76 76),Z7424,(R u104 Z394 104)⟩,⟨(R u32 Z1399 32),(R Z5319 u22 22),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2575 113),(R Z6203 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3557,(R Z6854 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z648 79),Z4884,(R Z7640 u94 94),(R u79 Z648 79)⟩,⟨Z1811,(R Z5506 u124 124),Z1811,Z1811⟩,⟨Z2874,(R Z6378 u88 88),Z2874,Z2874⟩,⟨Z3758,(R (R Z6990 u94 94) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u76 76),(R Z7161 u118 118),(R u65 Z29 65)⟩,⟨Z970,(R Z5047 u76 76),(R Z7840 u118 118),Z970⟩,⟨Z2164,(R Z5963 u82 82),Z2164,Z2164⟩,⟨(R u46 Z3185 46),(R Z6622 u118 118),(R u46 Z3185 46),(R u46 Z3185 46)⟩⟩,⟨⟨Z244,Z4460,(R (R Z7263 u82 82) u118 118),Z244⟩,⟨(R u32 Z1191 32),(R Z5200 u22 22),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2401,(R Z6108 u83 83),Z2401,Z2401⟩,⟨Z3378,(R Z6769 u83 83),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z450 65),Z4765,(R Z7502 u88 88),(R u65 Z450 65)⟩,⟨Z1465,(R Z5362 u22 22),Z1465,Z1465⟩,⟨(R u36 Z2664 36),(R (R Z6238 u83 83) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3616,(R Z6884 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z702,(R (R Z4905 u22 22) u76 76),Z7666,Z702⟩,⟨Z1886,(R Z5650 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2947 113),Z6415,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3816,(R Z7030 u44 44),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u124 124),(R (R Z7187 u82 82) u83 83),(R u65 Z62 65)⟩,⟨Z986,Z5070,Z986,Z986⟩,⟨Z2189,Z6019,Z2189,Z2189⟩,⟨(R u63 Z3239 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z290,Z4640,(R (R Z7310 u83 83) u88 88),Z290⟩,⟨(R u90 Z1268 90),Z5221,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2511 49),Z6139,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,(R (R Z6801 u44 44) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u90 Z504 90),(R Z4786 u22 22),(R Z7523 u88 88),(R u90 Z504 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5408 u22 22),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2707 49),(R (R Z6276 u44 44) u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z6911 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4932 u76 76),(R (R Z7700 u44 44) u94 94),(R (R u15 Z741 15) u31 31)⟩,⟨Z1989,Z5819,Z1989,Z1989⟩,⟨(R Z2988 u26 26),(R Z6476 u44 44),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3860,(R (R Z7054 u83 83) u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4266 u22 22),(R (R Z7214 u82 82) u88 88),(R Z139 u83 83)⟩,⟨(R Z1048 u22 22),(R Z5100 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2269,Z6050,Z2269,Z2269⟩,⟨(R u127 Z3260 127),(R Z6720 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4701 u124 124),(R Z7361 u83 83),(R u79 Z344 79)⟩,⟨Z1343,(R Z5296 u124 124),Z1343,Z1343⟩,⟨(R u113 Z2537 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R Z6831 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z579,Z4809,(R Z7554 u88 88),Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5453,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2808 63),(R Z6342 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3688,(R Z6953 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z758,(R Z4954 u76 76),(R Z7743 u44 44),Z758⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5839,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z3037 63),Z6536,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z3974 u76 76),(R Z7092 u88 88),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4044 u124 124),Z7131,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5029 u76 76),(R Z7794 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,(R Z5869 u124 124),Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R Z6584 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4344,(R (R (R Z7246 u82 82) u94 94) u118 118),(R u1 Z211 1)⟩,⟨Z1141,Z5183,Z1141,Z1141⟩,⟨(R u46 Z2351 46),Z6092,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3321,(R (R Z6753 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z414 1),(R Z4747 u76 76),(R Z7451 u118 118),(R u1 Z414 1)⟩,⟨Z1404,(R Z5324 u22 22),Z1404,Z1404⟩,⟨(R u49 Z2596 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,(R Z6861 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z659 79),Z4890,Z7644,(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),Z5625,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 Z2891 104),(R Z6390 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3763,(R Z6999 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4116 u76 76) u124 124),(R Z7166 u44 44),(R u65 Z34 65)⟩,⟨Z974,(R (R Z5052 u76 76) u124 124),(R Z7847 u44 44),Z974⟩,⟨Z2171,(R Z5974 u88 88),Z2171,Z2171⟩,⟨(R u46 Z3194 46),Z6627,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4488,(R Z7271 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1201,(R Z5204 u22 22),Z1201,Z1201⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6116 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z6778 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z472,Z4769,(R (R Z7507 u44 44) u88 88),Z472⟩,⟨Z1490,(R Z5394 u22 22),Z1490,Z1490⟩,⟨Z2669,(R (R Z6250 u83 83) u94 94),Z2669,Z2669⟩,⟨Z3620,Z6891,Z3620,Z3620⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4913 u76 76),(R Z7679 u44 44),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1896 u38 38),Z5686,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),Z6439,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3828,(R (R Z7037 u82 82) u83 83),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R (R Z7197 u44 44) u82 82),(R u65 Z68 65)⟩,⟨Z990,(R Z5075 u22 22),Z990,Z990⟩,⟨(R Z2212 u44 44),Z6030,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6688 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z294,Z4656,(R (R Z7332 u83 83) u94 94),Z294⟩,⟨Z1287,Z5255,Z1287,Z1287⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R Z6813 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z513 15),(R Z4793 u22 22),(R (R Z7529 u88 88) u118 118),(R u15 Z513 15)⟩,⟨(R u32 Z1617 32),(R (R Z5413 u22 22) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2743 113),(R (R Z6288 u83 83) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3658,(R Z6920 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z745 79),(R Z4936 u76 76),(R (R Z7710 u94 94) u118 118),(R u79 Z745 79)⟩,⟨(R Z2002 u40 40),Z5824,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2997,Z6490,Z2997,Z2997⟩,⟨Z3864,(R (R Z7066 u83 83) u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4288 u22 22),(R (R Z7225 u82 82) u118 118),(R u36 Z156 36)⟩,⟨Z1057,Z5123,Z1057,Z1057⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6058 u94 94),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3266 63),(R Z6726 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z356,(R Z4716 u124 124),(R (R Z7389 u44 44) u83 83),Z356⟩,⟨Z1357,Z5302,Z1357,Z1357⟩,⟨(R u49 Z2542 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R (R Z6837 u94 94) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z590 u44 44),Z4831,(R (R (R Z7559 u44 44) u88 88) u118 118),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5486 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),(R Z6352 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R Z6958 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z762 15),(R Z4962 u76 76),(R Z7754 u44 44),(R u15 Z762 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5846,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3062 127),Z6546,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3982,(R Z7107 u94 94),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4060 u22 22) u76 76),Z7136,(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R Z5033 u76 76),(R Z7809 u44 44),(R Z888 u26 26)⟩,⟨(R u46 Z2143 46),Z5915,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3162 127),Z6599,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4362 u124 124),(R Z7251 u82 82),(R u65 Z225 65)⟩,⟨Z1171,Z5187,Z1171,Z1171⟩,⟨(R u46 Z2358 46),Z6098,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3325,(R Z6758 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z429,Z4751,(R (R Z7490 u88 88) u94 94),Z429⟩,⟨Z1414,(R Z5345 u22 22),Z1414,Z1414⟩,⟨(R u113 Z2621 113),(R Z6223 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,(R Z6872 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z677,Z4897,(R Z7650 u118 118),Z677⟩,⟨(R u36 Z1834 36),Z5635,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2920 49),(R Z6398 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3771,Z7010,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R (R (R Z7174 u82 82) u83 83) u88 88),(R u1 Z38 1)⟩,⟨Z978,(R (R Z5056 u76 76) u124 124),Z978,Z978⟩,⟨Z2178,Z5990,Z2178,Z2178⟩,⟨(R (R Z3224 u110 110) u118 118),Z6663,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z275,(R Z4508 u124 124),(R (R Z7284 u44 44) u82 82),Z275⟩,⟨(R Z1256 u26 26),Z5209,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6127 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z6788 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R Z483 u26 26),Z4777,(R (R Z7512 u88 88) u94 94),(R Z483 u26 26)⟩,⟨(R Z1495 u94 94),(R Z5399 u22 22),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2695 u124 124),(R Z6259 u83 83),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3637,(R Z6896 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4919 u76 76) u124 124),(R Z7687 u118 118),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),(R Z5691 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2966,Z6454,Z2966,Z2966⟩,⟨Z3832,(R Z7043 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4230,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R Z5083 u22 22),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2219,(R Z6035 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3252 127),(R Z6711 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4672,(R Z7340 u83 83),(R u15 Z320 15)⟩,⟨(R u90 Z1330 90),Z5286,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2529 113),Z6159,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z6821,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4797 u22 22) u124 124),(R (R Z7537 u88 88) u118 118),(R u15 Z525 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z5417 u22 22) u124 124),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2755,(R Z6294 u88 88),Z2755,Z2755⟩,⟨Z3665,(R Z6931 u83 83),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4944 u22 22) u76 76),(R (R Z7726 u44 44) u94 94),(R u79 Z749 79)⟩,⟨(R u104 Z2010 104),Z5829,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u90 Z3009 90),(R Z6512 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3880,Z7081,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z162,(R Z4296 u22 22),(R Z7230 u82 82),Z162⟩,⟨Z1071,Z5131,Z1071,Z1071⟩,⟨(R u46 Z2303 46),Z6067,(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u63 Z3270 63),(R Z6734 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4728,(R (R Z7400 u88 88) u94 94),(R Z375 u40 40)⟩,⟨Z1371,Z5307,Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z6188 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3524,Z6842,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z621 15),Z4837,(R (R Z7566 u88 88) u118 118),(R u15 Z621 15)⟩,⟨(R Z1762 u100 100),(R Z5492 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z6359 u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,Z6976,Z3719,Z3719⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4983 u76 76),(R (R Z7761 u44 44) u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2105,Z5851,Z2105,Z2105⟩,⟨(R Z3092 u44 44),(R Z6552 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3998,Z7112,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4096 u76 76),(R Z7147 u44 44),(R u65 Z25 65)⟩,⟨Z938,(R (R Z5040 u76 76) u124 124),(R Z7817 u118 118),Z938⟩,⟨(R u46 Z2153 46),Z5958,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u127 Z3166 127),(R Z6611 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4444,(R Z7256 u82 82),(R u65 Z233 65)⟩,⟨(R (R Z1180 u83 83) u88 88),Z5191,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u46 Z2367 46),(R Z6103 u82 82),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3357,(R Z6763 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z441 65),Z4760,(R Z7498 u88 88),(R u65 Z441 65)⟩,⟨Z1452,(R Z5351 u22 22),Z1452,Z1452⟩,⟨(R u113 Z2634 113),(R Z6230 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3602,(R Z6877 u44 44),Z3602,Z3602⟩⟩,⟨⟨(R u46 Z689 46),(R Z4901 u124 124),Z7657,(R u46 Z689 46)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5645 u124 124),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u49 Z2932 49),Z6404,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3797,(R Z7025 u118 118),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4164,(R (R Z7179 u82 82) u83 83),(R u1 Z42 1)⟩,⟨Z982,Z5065,Z982,Z982⟩,⟨(R Z2185 u110 110),Z6006,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),Z6671,(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z284,Z4628,(R Z7291 u82 82),Z284⟩,⟨(R u90 Z1262 90),Z5216,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u104 Z2498 104),Z6132,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3432,(R Z6796 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z492,Z4781,(R (R Z7519 u88 88) u94 94),Z492⟩,⟨(R u32 Z1503 32),(R Z5404 u22 22),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6271 u83 83),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3644,(R (R Z6903 u82 82) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z732 15),(R Z4924 u76 76),(R (R Z7692 u44 44) u94 94),(R u15 Z732 15)⟩,⟨(R u102 Z1957 102),Z5706,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2977,Z6459,Z2977,Z2977⟩,⟨Z3848,(R (R Z7048 u44 44) u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4254 u22 22),(R (R Z7209 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z1023,(R Z5087 u22 22),Z1023,Z1023⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨(R u127 Z3256 127),(R Z6715 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4688 u124 124),(R Z7353 u83 83),(R u79 Z335 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5290 u124 124),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2533 113),Z6166,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,(R Z6827 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z555 79),Z4805,(R Z7543 u88 88),(R u79 Z555 79)⟩,⟨Z1659,(R Z5441 u124 124),Z1659,Z1659⟩,⟨(R (R Z2777 u22 22) u38 38),Z6312,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3680,(R Z6947 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4949 u22 22) u76 76),(R Z7736 u44 44),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5833 u124 124),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3018,(R (R Z6527 u94 94) u118 118),Z3018,Z3018⟩,⟨Z3885,(R Z7086 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4300 u22 22),(R (R Z7236 u82 82) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5166,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2340,Z6078,Z2340,Z2340⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6740,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4735 u22 22) u76 76),(R Z7408 u88 88),(R Z379 u40 40)⟩,⟨Z1390,Z5311,Z1390,Z1390⟩,⟨(R u49 Z2550 49),(R Z6196 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3546,Z6847,Z3546,Z3546⟩⟩,⟨⟨Z643,Z4878,(R Z7595 u118 118),Z643⟩,⟨(R u36 Z1772 36),Z5500,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2852 127),(R Z6366 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3746,Z6981,Z3746,Z3746⟩⟩,⟨⟨(R u79 Z788 79),(R Z4987 u76 76),(R Z7768 u118 118),(R u79 Z788 79)⟩,⟨Z2110,(R Z5860 u124 124),Z2110,Z2110⟩,⟨(R Z3096 u44 44),(R Z6563 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z4026,Z7117,Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4038,(R (R Z7123 u44 44) u94 94),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4999 u76 76),(R Z7788 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2131,Z5865,Z2131,Z2131⟩,⟨(R u63 Z3127 63),Z6571,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z194,(R (R Z4306 u22 22) u124 124),(R (R Z7242 u82 82) u94 94),Z194⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),Z5175,(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R Z2345 u110 110),(R Z6084 u44 44),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3317,(R (R Z6748 u82 82) u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u104 Z397 104),(R Z4744 u76 76),(R Z7429 u44 44),(R u104 Z397 104)⟩,⟨(R u32 Z1400 32),(R Z5320 u22 22),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6204 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3559,Z6857,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z656 79),Z4885,(R (R Z7641 u94 94) u118 118),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),Z5507,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2880 u40 40),(R Z6380 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3760,Z6992,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4110 u76 76),Z7162,(R u65 Z30 65)⟩,⟨Z971,(R (R Z5049 u76 76) u124 124),Z7841,Z971⟩,⟨Z2165,(R Z5964 u82 82),Z2165,Z2165⟩,⟨Z3186,(R Z6623 u118 118),Z3186,Z3186⟩⟩,⟨⟨Z247,(R Z4464 u124 124),(R Z7264 u82 82),Z247⟩,⟨Z1192,(R Z5201 u22 22),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6110,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R (R Z6774 u44 44) u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z452 65),(R Z4766 u124 124),(R Z7503 u88 88),(R u65 Z452 65)⟩,⟨(R Z1468 u31 31),(R Z5390 u22 22),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2665,(R Z6242 u83 83),Z2665,Z2665⟩,⟨Z3617,(R Z6887 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z708,(R Z4906 u76 76),(R Z7673 u44 44),Z708⟩,⟨(R Z1892 u38 38),Z5651,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3817,(R Z7034 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4186,(R (R Z7188 u82 82) u88 88),(R u65 Z63 65)⟩,⟨Z987,(R Z5071 u124 124),Z987,Z987⟩,⟨Z2203,(R Z6023 u118 118),Z2203,Z2203⟩,⟨(R u63 Z3241 63),(R (R Z6684 u44 44) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4644 u124 124),(R (R (R Z7315 u44 44) u83 83) u88 88),(R u102 Z291 102)⟩,⟨Z1274,Z5241,Z1274,Z1274⟩,⟨(R u49 Z2514 49),Z6140,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3439,(R Z6803 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u90 Z505 90),(R Z4787 u22 22),(R Z7525 u88 88),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5409 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6283 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3652,(R (R Z6912 u44 44) u82 82),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z742 79),(R Z4933 u76 76),(R Z7702 u94 94),(R u79 Z742 79)⟩,⟨Z1990,Z5820,Z1990,Z1990⟩,⟨(R Z2989 u26 26),Z6482,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3861,(R Z7056 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R Z4282 u22 22),(R (R Z7216 u82 82) u94 94),Z141⟩,⟨Z1051,Z5115,Z1051,Z1051⟩,⟨(R (R Z2290 u76 76) u100 100),Z6052,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3261 127),Z6721,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4704 u124 124),(R (R Z7365 u44 44) u83 83),(R u79 Z346 79)⟩,⟨Z1349,Z5297,Z1349,Z1349⟩,⟨(R u113 Z2538 113),(R Z6174 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,(R Z6833 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R Z587 u44 44),Z4810,(R (R Z7555 u88 88) u118 118),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5481,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),Z6347,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,(R (R Z6954 u44 44) u88 88),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z759 15),(R Z4958 u76 76),Z7745,(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5840,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3056 127),Z6538,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3975 u76 76),(R (R Z7093 u88 88) u118 118),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4048,(R Z7132 u44 44),(R u1 Z18 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5030 u76 76),Z7795,(R (R Z885 u22 22) u26 26)⟩,⟨Z2136,Z5870,Z2136,Z2136⟩,⟨(R u127 Z3152 127),Z6591,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4354,(R (R Z7247 u82 82) u94 94),(R u1 Z212 1)⟩,⟨Z1142,Z5184,Z1142,Z1142⟩,⟨(R u46 Z2352 46),(R Z6094 u118 118),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3322,(R Z6754 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z415 1),(R Z4748 u76 76),Z7467,(R u1 Z415 1)⟩,⟨(R u32 Z1411 32),(R (R Z5325 u22 22) u124 124),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2597 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,Z6862,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z660 79),Z4891,Z7646,(R u79 Z660 79)⟩,⟨(R u36 Z1821 36),Z5628,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u104 Z2902 104),(R (R Z6394 u88 88) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3764,(R Z7004 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,(R Z4120 u76 76),(R Z7170 u118 118),Z35⟩,⟨Z975,(R Z5053 u76 76),(R (R Z7848 u44 44) u118 118),Z975⟩,⟨Z2172,Z5982,Z2172,Z2172⟩,⟨Z3195,Z6628,Z3195,Z3195⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4496,(R (R Z7278 u44 44) u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u32 Z1202 32),(R Z5205 u22 22),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6118,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,(R Z6779 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z480 u26 26),Z4771,(R Z7509 u88 88),(R Z480 u26 26)⟩,⟨Z1491,(R (R Z5395 u22 22) u124 124),Z1491,Z1491⟩,⟨Z2680,(R Z6254 u83 83),Z2680,Z2680⟩,⟨Z3632,Z6892,Z3632,Z3632⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4916 u76 76),(R (R Z7680 u44 44) u118 118),(R (R Z721 u94 94) u110 110)⟩,⟨(R u102 Z1899 102),Z5688,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2958 113),(R Z6444 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,(R (R Z7039 u82 82) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R (R Z7200 u82 82) u118 118),(R u65 Z70 65)⟩,⟨Z1016,(R Z5080 u22 22),Z1016,Z1016⟩,⟨(R Z2214 u44 44),Z6031,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6703 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z300,Z4660,(R Z7333 u83 83),Z300⟩,⟨(R u90 Z1317 90),(R Z5256 u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2526 113),(R Z6150 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,(R Z6818 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z517 15),(R Z4794 u22 22),(R Z7530 u88 88),(R u15 Z517 15)⟩,⟨(R u32 Z1620 32),(R Z5414 u22 22),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u113 Z2744 113),(R Z6290 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3660,(R Z6922 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4937 u22 22) u76 76),(R Z7720 u94 94),(R u79 Z746 79)⟩,⟨(R u104 Z2004 104),Z5825,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u90 Z2998 90),Z6492,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3866,(R Z7067 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4290 u22 22),(R (R Z7227 u82 82) u94 94),(R u36 Z159 36)⟩,⟨Z1058,Z5124,Z1058,Z1058⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6062,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3267 63),(R Z6729 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z359,Z4720,(R (R Z7395 u83 83) u118 118),Z359⟩,⟨(R Z1364 u31 31),Z5303,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2543 49),(R Z6182 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R Z6838 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R Z591 u44 44),Z4832,(R (R Z7560 u44 44) u88 88),(R Z591 u44 44)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R u127 Z2837 127),(R Z6354 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,Z6972,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z763 15),(R Z4963 u76 76),(R Z7757 u118 118),(R u15 Z763 15)⟩,⟨Z2083,Z5847,Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6547,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3986 u22 22),Z7108,(R Z3986 u22 22),(R Z3986 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u76 76),(R Z7140 u44 44),(R u65 Z22 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5034 u76 76) u124 124),(R (R Z7810 u44 44) u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨Z2144,Z5954,Z2144,Z2144⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4364 u124 124),(R (R Z7252 u44 44) u82 82),(R u65 Z226 65)⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z5188 u124 124),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u46 Z2360 46),Z6099,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3326,(R (R Z6759 u44 44) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z434 65),(R Z4752 u22 22),(R Z7491 u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1422 90),(R Z5348 u22 22),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2622 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,Z6873,Z3591,Z3591⟩⟩,⟨⟨(R u46 Z680 46),Z4898,Z7651,(R u46 Z680 46)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z5636 u124 124),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u49 Z2921 49),(R Z6399 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3773,(R Z7014 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4142,(R (R Z7176 u82 82) u83 83),(R u1 Z39 1)⟩,⟨Z979,(R Z5057 u22 22),Z979,Z979⟩,⟨Z2182,Z5991,Z2182,Z2182⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6667 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z281,Z4510,(R (R (R Z7285 u44 44) u82 82) u118 118),Z281⟩,⟨(R Z1257 u26 26),Z5210,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2454,(R Z6128 u94 94),Z2454,Z2454⟩,⟨Z3417,(R Z6793 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z484 u26 26),Z4778,(R (R Z7514 u88 88) u94 94),(R Z484 u26 26)⟩,⟨(R Z1496 u94 94),(R Z5400 u22 22),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2696 u100 100),(R Z6262 u83 83),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3639,(R Z6899 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z728 15),(R Z4920 u76 76),(R Z7688 u94 94),(R u15 Z728 15)⟩,⟨Z1923,Z5692,Z1923,Z1923⟩,⟨Z2968,Z6455,Z2968,Z2968⟩,⟨Z3842,(R Z7044 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4242,(R (R Z7205 u82 82) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1020 u82 82) u83 83),(R Z5084 u22 22),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨Z2223,(R Z6036 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3253 127),(R Z6712 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4676,(R (R (R Z7348 u44 44) u83 83) u94 94),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5287,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u113 Z2530 113),(R Z6162 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z6823,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z531 15),(R Z4798 u22 22),(R Z7538 u88 88),(R u15 Z531 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5436,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2764,(R Z6306 u94 94),Z2764,Z2764⟩,⟨Z3666,Z6940,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4945 u22 22) u76 76),(R (R Z7730 u94 94) u118 118),(R u79 Z750 79)⟩,⟨Z2015,(R Z5830 u124 124),Z2015,Z2015⟩,⟨(R u90 Z3010 90),(R (R Z6514 u44 44) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3881,(R Z7083 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z173,(R Z4297 u22 22),(R Z7232 u82 82),Z173⟩,⟨Z1072,Z5134,Z1072,Z1072⟩,⟨(R u46 Z2304 46),Z6068,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6736,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4732 u124 124),(R Z7401 u88 88),(R Z376 u40 40)⟩,⟨Z1383,(R Z5308 u124 124),Z1383,Z1383⟩,⟨(R u49 Z2547 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R Z6843 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z622 15),Z4846,(R Z7573 u44 44),(R u15 Z622 15)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z6362 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3722,(R Z6977 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z767 15),(R Z4984 u76 76),(R Z7762 u44 44),(R u15 Z767 15)⟩,⟨Z2107,(R Z5852 u124 124),Z2107,Z2107⟩,⟨Z3093,Z6558,Z3093,Z3093⟩,⟨Z4004,(R Z7113 u44 44),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4098 u76 76),(R Z7150 u118 118),(R u65 Z26 65)⟩,⟨Z939,(R Z5044 u76 76),(R Z7834 u44 44),Z939⟩,⟨(R u46 Z2154 46),Z5959,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3175,(R Z6612 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z237 65),Z4452,(R Z7257 u82 82),(R u65 Z237 65)⟩,⟨(R u32 Z1187 32),(R Z5192 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u46 (R Z2369 u38 38) 46),(R Z6104 u82 82),(R u46 (R Z2369 u38 38) 46),(R u46 (R Z2369 u38 38) 46)⟩,⟨Z3372,(R (R Z6765 u83 83) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z446 65),Z4761,(R (R Z7499 u88 88) u118 118),(R u65 Z446 65)⟩,⟨Z1454,(R Z5359 u22 22),Z1454,Z1454⟩,⟨(R Z2645 u83 83),(R Z6231 u82 82),(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3613,(R Z6881 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u46 Z690 46),Z4902,(R Z7658 u118 118),(R u46 Z690 46)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5647,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2940 113),Z6410,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3810,Z7026,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,(R (R (R Z7183 u44 44) u82 82) u83 83),(R u1 Z43 1)⟩,⟨Z983,Z5067,Z983,Z983⟩,⟨Z2186,Z6007,Z2186,Z2186⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6679 u44 44),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z287,Z4632,(R (R Z7292 u82 82) u118 118),Z287⟩,⟨(R u90 Z1264 90),Z5218,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2503 u110 110),Z6134,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3433,(R Z6797 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u90 Z495 90),(R Z4782 u124 124),(R (R (R Z7520 u88 88) u94 94) u118 118),(R u90 Z495 90)⟩,⟨(R u32 Z1504 32),(R Z5405 u22 22),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2700,(R Z6272 u83 83),Z2700,Z2700⟩,⟨Z3645,(R Z6905 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z735 15),(R Z4925 u76 76),(R Z7694 u94 94),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5707 u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2979,Z6470,Z2979,Z2979⟩,⟨Z3849,(R Z7050 u82 82),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4256 u22 22),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),Z5090,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2238,(R Z6046 u88 88),Z2238,Z2238⟩,⟨(R u127 Z3257 127),Z6716,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4692,(R Z7354 u83 83),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5291,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2534 113),Z6168,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,Z6828,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z556 79),Z4806,(R (R Z7544 u88 88) u118 118),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5446,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6330 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3683,(R (R Z6948 u88 88) u94 94),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4950 u22 22) u76 76) u124 124),Z7738,(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5834,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3019 63),(R (R Z6528 u94 94) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3886,(R Z7087 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4301 u22 22),(R Z7237 u82 82),(R Z190 u100 100)⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),Z5168,(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,⟨Z2341,Z6079,Z2341,Z2341⟩,⟨(R u127 Z3292 127),Z6742,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4736 u76 76),(R Z7410 u88 88),(R u104 Z383 104)⟩,⟨(R Z1392 u83 83),(R Z5312 u124 124),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u49 Z2551 49),(R Z6199 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,Z6848,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z645 79),Z4879,(R Z7633 u94 94),(R u79 Z645 79)⟩,⟨Z1791,(R Z5501 u124 124),Z1791,Z1791⟩,⟨Z2855,(R Z6367 u88 88),Z2855,Z2855⟩,⟨Z3747,(R Z6984 u94 94),Z3747,Z3747⟩⟩,⟨⟨(R u79 Z793 79),(R Z4988 u76 76),(R Z7771 u44 44),(R u79 Z793 79)⟩,⟨Z2112,Z5861,Z2112,Z2112⟩,⟨(R Z3097 u44 44),(R Z6564 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z4028,(R Z7118 u94 94),Z4028,Z4028⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34765 ok34765)
